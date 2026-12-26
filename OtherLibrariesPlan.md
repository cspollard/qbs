# The other libraries, and how `qbs` should use them

Date: 2026-12-24, read against `agda-logic` 9b4f95f, `agda-reals` b91b5f7, `agda-nn` 2bc663e and `agda-MLIR` 766cafa.
Fetched again on 2026-12-26: `agda-logic` 9b4f95f and `agda-MLIR` 766cafa are unchanged, `agda-reals` is at 89ab261 and `agda-nn` at 364072a; there are no open
pull requests in any of them.  The tables below are up to date with that.
"Tested" means that Agda (or the command in question) was run; everything else was read from the sources.

**Status**

| Split | State | Left to do |
|---|---|---|
| `agda-logic` out of `agda-reals` | **done**: published, CI passes, and `agda-reals` uses it as the submodule `lib/agda-logic` | nothing |
| `agda-nn` out of `agda-MLIR` | **done**: published, and `agda-MLIR` uses it as the submodule `lib/agda-nn` | nothing: CI passed on 2ee0592 |

`qbs` has nothing to do for either.  Its next item is in [TODO.md](TODO.md).

**These notes age quickly.**  All of these libraries are being worked on, and may have changed substantially since the
commits above.  Do [Refreshing the dependencies](#refreshing-the-dependencies) before relying on a statement here.

| Question | Section |
|---|---|
| What depends on what? | [The chain](#the-chain) |
| What could go wrong with it? | [Points to watch](#points-to-watch) |
| Which code moves, and when? | [What moves where](#what-moves-where), [Order](#order) |
| Should `qbs` use `agda-reals`? | [What `qbs` could use](#what-qbs-could-use) |
| What is in `agda-reals` today? | [What `agda-reals` offers](#what-agda-reals-offers) |
| How do I bring this up to date? | [Refreshing the dependencies](#refreshing-the-dependencies) |
| How was `agda-nn` split off, and how is its pin moved? | [Splitting off agda-nn](#splitting-off-agda-nn) |

## The chain

Each library may import only those to its left:

> `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`

| Library | Holds | Where it is |
|---|---|---|
| `agda-logic` | the internal logic of a category: forcing, formulas, proof language | its own repository (38 modules, 7.6k lines) |
| `agda-reals` | real numbers objects in a category; Bishop's reals; analysis over an abstract ordered field | its own repository (266 modules, 57k lines) |
| `qbs` | quasi-Borel spaces, measures, probability, statistics | this repository |
| `agda-nn` | networks as functions over an ordered field: universal approximation, embedders | its own repository (106 modules, and 20 in `stats/`, on 2026-12-26) |
| `agda-mlir` | the language, its emitter, AD, and the network programs `NN.*` | `agda-MLIR` |

**The chain is a sound choice.**  No import in the five repositories points against it.  Two of its links should stay confined
to a few modules:

- `agda-reals` < `qbs`, used since 2026-12-25 by the library `reals/` only (items 66 (b) and 81 of [plan 07](plans/ExpFam.md));
- `qbs` < `agda-nn`, used since 2026-12-25 by its library `stats/` only (the PAIRS theorem), with `qbs` as the submodule `lib/qbs`.

## Points to watch

Most important first.

1. **Only the statistical part of `agda-nn` should depend on `qbs`.**
   - The approximation theorems need only `agda-reals` and are constructive.  `qbs` assumes excluded middle and is slow to
     check from cold (29 minutes in November, with fewer modules than now).
   - So keep what needs both (the PAIRS theorem; later, losses as likelihoods) in one folder, and let a layout check forbid
     `qbs` elsewhere.
   - Give that folder its own library file, say `agda-nn-stats.agda-lib`.  *Tested:* Agda refuses to load a library if any
     name on its `depend` line is not registered, even if it is never imported.  With `qbs` in `agda-nn.agda-lib`, everyone
     who checks `agda-mlir` would have to install `qbs`.
   - The alternative, `qbs` and `agda-nn` as siblings joined in `agda-mlir`, would put a theorem about abstract networks in
     a compiler repository.
2. **`agda-reals` < `qbs` is a cost to every user of `qbs`.**  Once `qbs.agda-lib` names `agda-reals`, they all have to
   install it, `agda-hep` included.  So it does not: the modules that need `agda-reals` are in `reals/`, with their own
   `qbs-reals.agda-lib`, which takes `agda-reals` from the submodule `lib/agda-reals` (pinned at 89ab261) by include path.  Nobody has
   to register anything new.  The submodule inside it, `agda-logic`, is not needed: *tested* in `agda-reals`, `Data.Real.Abstract` checks with the submodule `lib/agda-logic` empty.
3. **One version of each library.**  Two copies of a library in one project fail with "Ambiguous module name".
   - `agda-reals` puts `lib/agda-logic/src` on its own include path, so nobody has to register `agda-logic`.  A project that
     also uses `agda-logic` directly must take the copy inside `agda-reals`.
   - `agda-nn` and `agda-MLIR` each hold `agda-reals` as a submodule: `agda-nn` at 712c155 since 2026-12-25, `agda-MLIR` still at 8ef11fb.  Register it once, and keep the two
     pins equal (`make pins` in the [notes on `agda-nn`](#splitting-off-agda-nn)).  That commit is from before the logic was split off, so moving it is a separate step.
   - `agda-logic`, `agda-reals` and `qbs` now all use `agda-categories` v0.3.0 (`02be9337`).
4. **`NN.*` stays in `agda-mlir`.**  It imports the language and AD.  So does `UAT.Link.*`, which relates those programs
   to the abstract networks.  `agda-nn` should therefore keep a top-level name other than `NN`.
5. **`qbs` and `agda-nn` do not need `agda-logic` itself.**  They need only `Data.Real.*`, which imports neither the logic
   nor `agda-categories`.  If installing the rest becomes a burden, split off the abstract layer as well (M28 in the plan
   of `agda-reals`).
6. **`agda-logic` and `agda-reals` now change in two commits.**  `agda-logic` was split off once before and merged back
   (2026-12-22), because it had to be registered by hand.  The submodule removes that reason.  What remains is that a
   change to both needs a commit and a push in `agda-logic` first, then a new pin in `agda-reals`.  If that becomes
   frequent, the split came too early (`LogiSplit.md` in `agda-reals`).

## What moves where

A lemma goes to the lowest library that can state it.

| From | To | What | State |
|---|---|---|---|
| `agda-reals` | `agda-logic` | `Categories.Internal.*`, with its documents | done |
| `agda-MLIR` | `agda-nn` | `UAT.*` except `UAT.Link.*`; the staged lemmas `Upstream.*` with their ledger | done |
| `agda-nn` | `agda-reals` | `Upstream.*`; then `UAT.Base` (box continuity), `UAT.PL.*`, `UAT.Poly.*`, and `UAT.Series` and `UAT.Family`, which they import | Bernstein's theorem and what it needs: done in `agda-reals` (712c155); `agda-nn` uses them from there |
| new | `agda-reals` | Cauchy's functional equation on a box (item 63) | done |
| new | `agda-reals` | cosh²(x) ≤ e^{x²} for a natural exponential (item 86): `Data.Real.Abstract.Exp.Cosh` | done (5d4290e) |
| new | `agda-nn` | the pair condition makes the embedder affine (item 64); then the PAIRS theorem, with item 65 of `qbs` | done |
| – | `qbs` | nothing moves in; it gains the statistics of plan 07, and item 81 | done |

## Order

1. ~~Split off `agda-logic`.~~  *Done.*
2. ~~Split off `agda-nn`, and make `agda-MLIR` use it.~~  *Done.*
3. Offer the staged `Upstream.*` lemmas to `agda-reals`; then update the pins of `agda-nn` and `agda-MLIR`.  *Done for 63 of them, and `agda-nn` has
   moved its pin to 712c155; 34 are staged on 2026-12-26, most of them new since then.  `agda-MLIR` is next: it has to move both pins and import those
   lemmas from `Data.Real.Abstract.*` instead of `Upstream.*` (`UPSTREAM.md` in `agda-nn` lists them).*
4. ~~Bernstein's theorem to `agda-reals`.~~  *Done* (712c155, from [plans/request-agda-reals.md](plans/request-agda-reals.md)): `Approximation.Bernstein`, its
   coefficients, `Continuity.Box`, and Cauchy's equation in `Continuity.Additive`.
5. ~~Item 81 in `qbs`.~~  *Done, in `reals/`.*
6. ~~The PAIRS theorem in `agda-nn`.~~  *Done*, in the library `stats/` (`agda-nn-stats.agda-lib`), the only part of `agda-nn` that sees `qbs`.  It covers deep networks with continuous activations, ReLU included, and shows that large networks are nearly sufficient.
   Since 2026-12-26 also pooling in any commutative monoid and which training sizes are enough (`UAT.Exchange`, in `src/`), and from one training size to sufficiency at every size (`Stats.Join`).

The staged lemmas went along to `agda-nn` because `agda-nn` uses all 11 of those modules and `agda-MLIR` only a few.  The split
then needed no change to `agda-reals` and renamed no module.  From step 2 to step 3, a few modules of
`agda-MLIR` import a lemma from `agda-nn`.

## What `qbs` could use

`qbs` needs nothing from `agda-reals` for its measure theory, which computes with lower cuts in [0, ∞] and not in a field.
What it could gain is analysis over its signed values `Sg`.

| Need of `qbs` | Where it is now | Would `agda-reals` help? |
|---|---|---|
| values of measures in [0, ∞] | `Analysis/LowerReals*`, `OmegaSemiring` | no: it has fields, not ω-continuous semirings |
| exp and log on those values | `Exp`, `NegExp`, `Continuous/Log*`, `ExpWeight` | no: proved here on cuts |
| derivatives, integrals and the theorem linking them | `Analysis/Deriv*`, `FTCDyadic`, `ChangeOfVariables` | no: it has no integral |
| signed values as an ordered field | `Sg`: proved (`Continuous/SignedField`), as lemmas | done: `reals/QBS/Reals/SignedInstance` |
| Bernstein's theorem for uniformly continuous functions | `reals/QBS/Reals/Weierstrass`, from `agda-reals` | done |
| dropping excluded middle | `docs/Classical.md` | in part: the fan theorem, the Borel case splits and resizing remain |

### Item 81: `Sg` as an ordered field

`Data.Real.Abstract` works at any universe level and mentions no ℚ.  So `Sg` can be made an instance directly, with no map to
Bishop's reals and no conversion between ℚ and ℚᵘ.

Done on 2026-12-25.  The lemmas are in `Continuous/SignedOrderTotal`, `SignedLattice` and `SignedField`, in `src/`; the records are filled in
`reals/QBS/Reals/SignedInstance`.  Cauchy completeness is proved in `agda-nn` (`Stats.Complete`) and is to move here; Bernstein's theorem does not need it.

### From Bernstein's theorem to the density theorem

Done on 2026-12-25.  `Continuous/ExpFamilyDense` proves the density theorem of item 66 (b) from `PolyApprox f`, and
`reals/QBS/Reals/ExpFamilyDensity` proves `PolyApprox f` for uniformly continuous f, from `polynomial-approximation` of `agda-reals`.  In between:
the points of [0, 1] as signed values (`Continuous/UnitPoint`), uniform continuity (`Continuous/UniformTest`), and the tolerances
½ᵐ in place of 1/(n+1) (`reals/QBS/Reals/DyadicWeierstrass`).

### Options considered

| Option | Verdict |
|---|---|
| no dependency | right until 2026-12-25 |
| `Sg` as an instance, outside `src/` | **chosen**, in the library `reals/` |
| a map between `Sg` and Bishop's reals | not needed, and it would bring in the change of rationals |
| `agda-reals` as the real line of the continuous model | no: it rewrites the most stable layer, and excluded middle stays |
| constructive probability | a separate research project (`docs/ConstructiveLit.md`) |

## What `agda-reals` offers

It has two separate hierarchies, connected by `Reals.Instance.Setoids.*`:

- `Data.Real.*` is about ordinary setoids: `Data.Real.Abstract` for any ordered Heyting field, `Data.Real.Bishop` for one
  model.  This is the part `qbs` and `agda-nn` would use.
- `Categories.Object.Reals.*` is about real numbers objects in a category.

Changes from the first audit (2026-12-12) to 16bace1; the three commits since then only split off the logic.

| Topic | December 12 | Now |
|---|---|---|
| roots, logarithm, real powers | absent, or without a model | done; Bishop's reals are a model |
| derivatives | in progress | done, with monotonicity from the sign; the mean-value inequality is staged in `agda-nn` |
| trigonometry, π, erf | power series only | done, except the limit of erf (no Gaussian integral) |
| Dedekind reals | a specification with no model | Bishop's reals are a model; the construction from power objects has none |
| uniqueness of the reals | initial and terminal among fields | also as universal properties, with converses |
| proof language | forcing and covers by hand | `do`-notation and named variables, so far in a few files |
| layers | recently separated | enforced by `make layout` |

Weak points, from its own audit (2026-12-22):

- Bishop's reals have two exponentials not proved equal, and only the categorical one has a logarithm.
- No test shows that a real number can be computed.
- There is no integration theory.

## Refreshing the dependencies

To do before the next piece of work that touches another library.

1. **Fetch each repository and compare** with the commits at the top of this file: `git fetch`, then `git log <commit>..origin/main`
   and the open pull requests.  Look for:
   - lemmas upstreamed from `agda-nn` or `agda-MLIR`, into `agda-reals` or into `qbs`.  The first 63 reached `agda-reals` in 712c155,
     with Bernstein's theorem; 34 are staged since (`UPSTREAM.md` in `agda-nn`);
   - renamed modules, and changes to `Data.Real.Abstract`, on which item 81 is built.
2. **If lemmas came into `qbs`**, check them for overlap with what is here: signed order (`Analysis/SignedOrder`), finite sums
   (`Analysis/SgLinAlg`), dyadic tolerances (`ExpFamilyDense.tol`), e^{−a} e^{a} = 1 (private in `ExpFamilyDense`, and again in
   `ExpFamilyGauss`).
3. **Pins.**  `agda-MLIR` pins `agda-reals` at 8ef11fb; `agda-nn` moved to 712c155 on 2026-12-25.  Moving that pin is their
   work, not `qbs`'s.
4. **Agda and the public libraries.**  `qbs` uses Agda 2.7.0.1, the standard library v2.3 and `agda-categories` v0.3.0.  On
   2026-12-24 the latest releases were Agda 2.9.0, standard library v2.4.1 and `agda-categories` v0.3.0.  Nobody has tried `qbs` with the newer ones.
   Upgrade all the libraries together or none, since one project cannot mix two versions; make it a separate task, on a
   branch, with a full cold check.
   The versions are named in `README.md`, `Makefile` and both files of `.github/workflows/`.
5. **Update this file**: the commits at the top, the states in the tables, and the order.

## Splitting off agda-nn

Done on 2026-12-24.  Notes on what was done and on working with the pin; nothing in this section is work for `qbs`.

### The library `agda-nn`

[`agda-nn`](https://github.com/cspollard/agda-nn) was published at f4442f0, where its CI passed; b7cb3f3 only
updates a document.

- **In it**: 66 modules `UAT.*`, 11 modules `Upstream.*`, `AgdaNN.Everything`, their documents, and their history from
  `agda-MLIR`.  No module was renamed and no proof changed.
- **Stays in `agda-MLIR`**: the 9 modules `UAT.Link.*`.  Two libraries may share the prefix `UAT` if no full name occurs
  twice.
- **Depends on** the standard library and `agda-reals` (submodule at 712c155).  `agda-categories` must be registered though
  nothing imports it, since `agda-reals.agda-lib` names it.
- **Rule for imports**: only the standard library, `Data.Real.*` and itself, enforced by `make layout`.
- *Tested*, according to its commit message: `make check` from cold (9 min, at most 2.0 GB), `make docs-check` and
  `make test-harness`.

### Its use in `agda-MLIR`

One commit, 2ee0592.  The 77 modules and their documents are deleted there, and `agda-nn` is the submodule `lib/agda-nn` at
b7cb3f3.

- `make pins`, part of `docs-check`, replaces `make upstream`: the submodules are at their pins, and both repositories pin
  the same `agda-reals`.  Submodules are never initialised recursively, in CI either.
- Links to `UAT.md` and `UPSTREAM.md` are GitHub URLs, since GitHub does not follow a path into a submodule.
- *Tested*: the checklist of its `docs/STYLE.md`, with a from-scratch check of three processes at once in place of
  `make profile` (slowest module 52 s, at most 3.2 GB).  The generator's 40 outputs are byte-identical before and after.
- *Not tested* when committed: the changed CI workflows and the Docker image.

### Working with the pin

- To take a new version: check it out in `lib/agda-nn`, run `make pins check`, and commit the pin on its own, saying what it
  brings.
- To change both: edit `agda-nn` on a branch (the submodule is a normal checkout), and push it before committing the pin, or
  CI cannot fetch the commit.
- To move `agda-reals`: first in `agda-nn`, then both pins of `agda-MLIR` in one commit.
- New lemmas for `agda-reals` are staged in `agda-nn`, also those that `agda-MLIR` needs.
