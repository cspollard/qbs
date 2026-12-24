# The other libraries, and how `qbs` should use them

Date: 2026-12-24, read against `agda-logic` 9b4f95f, `agda-reals` b91b5f7, `agda-nn` f4442f0 and `agda-MLIR` e855eca.
"Tested" means that Agda (or the command in question) was run; everything else was read from the sources.

**Status**

| Split | State | Left to do |
|---|---|---|
| `agda-logic` out of `agda-reals` | **done**: published, CI passes, and `agda-reals` uses it as the submodule `lib/agda-logic` | nothing |
| `agda-nn` out of `agda-MLIR` | **made, but only on this machine** (`~/Math/agda-nn`, one commit after the extracted history); the GitHub repository exists and is empty | push it; then make `agda-MLIR` use it ([steps](#splitting-off-agda-nn)) |

`qbs` has nothing to do for either.  Its next item is in [TODO.md](TODO.md).

| Question | Section |
|---|---|
| What depends on what? | [The chain](#the-chain) |
| What could go wrong with it? | [Points to watch](#points-to-watch) |
| Which code moves, and when? | [What moves where](#what-moves-where), [Order](#order) |
| Should `qbs` use `agda-reals`? | [What `qbs` could use](#what-qbs-could-use) |
| What is in `agda-reals` today? | [What `agda-reals` offers](#what-agda-reals-offers) |
| What is left of the `agda-nn` split? | [Splitting off agda-nn](#splitting-off-agda-nn) |

## The chain

Each library may import only those to its left:

> `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`

| Library | Holds | Where it is |
|---|---|---|
| `agda-logic` | the internal logic of a category: forcing, formulas, proof language | its own repository (38 modules, 7.6k lines) |
| `agda-reals` | real numbers objects in a category; Bishop's reals; analysis over an abstract ordered field | its own repository (266 modules, 57k lines) |
| `qbs` | quasi-Borel spaces, measures, probability, statistics | this repository |
| `agda-nn` | networks as functions over an ordered field: universal approximation, embedders | `~/Math/agda-nn` (78 modules, 16.8k lines), not pushed; `agda-MLIR` still has its own copy |
| `agda-mlir` | the language, its emitter, AD, and the network programs `NN.*` | `agda-MLIR` |

**The chain is a sound choice.**  No import in the five repositories points against it.  Two of its links are used by no
code yet, and should stay confined to a few modules:

- `agda-reals` < `qbs`, wanted for item 81 of [plan 07](plans/ExpFam.md);
- `qbs` < `agda-nn`, wanted for the PAIRS theorem.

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
   install it, `agda-hep` included.  Add it only with item 81, and keep `src/QBS.agda` free of it.  They would not need
   `agda-logic`: *tested* in `agda-reals`, `Data.Real.Abstract` checks with the submodule `lib/agda-logic` empty.
3. **One version of each library.**  Two copies of a library in one project fail with "Ambiguous module name".
   - `agda-reals` puts `lib/agda-logic/src` on its own include path, so nobody has to register `agda-logic`.  A project that
     also uses `agda-logic` directly must take the copy inside `agda-reals`.
   - `agda-nn` and `agda-MLIR` each hold `agda-reals` as a submodule, both at 8ef11fb.  Register it once, and keep the two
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
| `agda-MLIR` | `agda-nn` | `UAT.*` except `UAT.Link.*`; the staged lemmas `Upstream.*` with their ledger | copied; not yet deleted in `agda-MLIR` |
| `agda-nn` | `agda-reals` | `Upstream.*`; then `UAT.Base` (box continuity), `UAT.PL.*`, `UAT.Poly.*`, and `UAT.Series` and `UAT.Family`, which they import | later |
| new | `agda-reals` | Cauchy's functional equation on a ball (item 63) | open |
| new | `agda-nn` | the pair condition makes the embedder affine (item 64); then the PAIRS theorem, with item 65 of `qbs` | open |
| – | `qbs` | nothing moves in; it gains the statistics of plan 07, and item 81 | in progress |

## Order

1. ~~Split off `agda-logic`.~~  *Done.*
2. Finish splitting off `agda-nn`: push it, then make `agda-MLIR` use it.  *Next.*
3. Offer the staged `Upstream.*` lemmas to `agda-reals`; then update the pins of `agda-nn` and `agda-MLIR`.
4. Move `UAT.Base`, `UAT.PL.*`, `UAT.Poly.*` to `agda-reals`.  This brings Bernstein's theorem below `qbs`, which the
   density theorem of item 66 (b) needs.  Two things to do first: define `relu` lower down, since `UAT.PL.Interval` takes it
   from `UAT.Net.Shallow`; and show that box continuity agrees with that of `agda-reals` in dimension 1.
5. Item 81 in `qbs`, when 66 (b) or the PAIRS theorem needs it.  This adds the link `agda-reals` < `qbs`.
6. The PAIRS theorem in `agda-nn`.  This adds the link `qbs` < `agda-nn`, for the statistical part only.

The staged lemmas went along to `agda-nn` because `agda-nn` uses all 11 of those modules and `agda-MLIR` only a few.  The split
then needed no change to `agda-reals` and renamed no module.  From step 2 to step 3, a few modules of
`agda-MLIR` will import a lemma from `agda-nn`.

## What `qbs` could use

`qbs` needs nothing from `agda-reals` for its measure theory, which computes with lower cuts in [0, ∞] and not in a field.
What it could gain is analysis over its signed values `Sg`.

| Need of `qbs` | Where it is now | Would `agda-reals` help? |
|---|---|---|
| values of measures in [0, ∞] | `Analysis/LowerReals*`, `OmegaSemiring` | no: it has fields, not ω-continuous semirings |
| exp and log on those values | `Exp`, `NegExp`, `Continuous/Log*`, `ExpWeight` | no: proved here on cuts |
| derivatives, integrals and the theorem linking them | `Analysis/Deriv*`, `FTCDyadic`, `ChangeOfVariables` | no: it has no integral |
| signed values as an ordered field | `Sg`: a commutative ring with a partial order | **yes**, through item 81 |
| uniform continuity, polynomials, Bernstein's theorem | absent | **yes**, through item 81 and step 4 above |
| dropping excluded middle | `docs/Classical.md` | in part: the fan theorem, the Borel case splits and resizing remain |

### Item 81: `Sg` as an ordered field

`Data.Real.Abstract` works at any universe level and mentions no ℚ.  So `Sg` can be made an instance directly, with no map to
Bishop's reals and no conversion between ℚ and ℚᵘ.

- *Tested:* with `IsOrderedHeytingField`, `IsPseudoOrderedLattice` and `IsArchimedean` for `Sg` taken as hypotheses,
  `UAT.Poly.Bernstein.bernstein` typechecks at `Sg` (21 s).  This shows that the libraries fit together, not that the
  hypotheses hold.
- *Proved:* the commutative ring (`Signed.isCommutativeRing`).
- *To prove, from `lem₁`:* the strict order; inverses (from `LogRecip.recC-mul`); the lattice and comparison (from
  `MonusAlg.cut-total`); the Archimedean property.  Bernstein does not need Cauchy completeness.

### Options considered

| Option | Verdict |
|---|---|
| no dependency | right until something needs item 81 |
| `Sg` as an instance, in a module outside `src/QBS.agda` | **recommended** once 66 (b) or the PAIRS theorem needs it |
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

## Splitting off agda-nn

Working notes for the session doing the split; nothing in this section is work for `qbs`.

### Done: the library `agda-nn`

`~/Math/agda-nn` at f4442f0 is complete, but its `main` has not been pushed to `git@github.com:cspollard/agda-nn.git`.

- **In it**: 66 modules `UAT.*`, 11 modules `Upstream.*`, `AgdaNN.Everything`, their documents, and their history from
  `agda-MLIR`.  No module was renamed and no proof changed.
- **Stays in `agda-MLIR`**: the 9 modules `UAT.Link.*`.  Two libraries may share the prefix `UAT` if no full name occurs
  twice.
- **Depends on** the standard library and `agda-reals` (submodule at 8ef11fb).  `agda-categories` must be registered though
  nothing imports it, since `agda-reals.agda-lib` names it.
- **Rule for imports**: only the standard library, `Data.Real.*` and itself, enforced by `make layout`.
- *Tested*, according to its commit message: `make check` from cold (9 min, at most 2.0 GB), `make docs-check` and
  `make test-harness`.  Its CI has not run yet.

### To do: push, then use it in `agda-MLIR`

First push `agda-nn`, and see that its CI passes.  The rest is one commit in `agda-MLIR`, not begun (only three documents there
mention the plan, uncommitted).

*Tested* on scratch copies: `AgdaMLIR.Everything`, `AgdaMLIR.Models` and `Driver.Main` check with the 77 modules deleted and
`agda-nn` as a library; Agda rechecked only `Everything` itself.  *Not tested*: the build of the generator, the emitted
programs, CI.

1. `git submodule add https://github.com/cspollard/agda-nn.git lib/agda-nn`, at the commit just pushed.  (HTTPS as for
   `agda-reals`, so that CI can clone it without a key.)  Delete what moved.
2. Library and build:
   - `agda-mlir.agda-lib`: `agda-nn` on the `depend` line;
   - `Makefile`: a second line in `build/libraries`, and a rule that initialises the submodule (not recursively);
   - `scripts/check-each.py`: `lib/agda-nn` in `PROJECTS`;
   - `test/docs_check.py`: `lib/agda-nn` in `modules`;
   - `AgdaMLIR.Everything`: remove the 77 imports.
3. A target `make pins`, part of `docs-check`: the commit recorded in `git -C lib/agda-nn ls-tree HEAD lib/agda-reals` is
   the one of `lib/agda-reals`.  It replaces `make upstream`.
4. CI:
   - both workflows: `submodules: recursive` becomes `true`;
   - `check.yml`: `lib/agda-nn/_build` joins the cached paths and both `hashFiles`; call `make pins` here, since the image
     used by `test.yml` has no `.git`;
   - `test.yml`: remove `make upstream` from the `docker run`.
5. Documents: the links to `UAT.md` and `UPSTREAM.md` in `README.md`, `CLAUDE.md`, `PLAN.md`, `Factorization.md`,
   `docs/STYLE.md` and `docs/TRUST.md` become GitHub URLs, since GitHub does not follow a path into a submodule.  In
   `STYLE.md`, the staging rule goes (it is in `agda-nn` now), and a rule for moving the pin (below) comes in.
6. The checklist of `docs/STYLE.md`.  The emitted programs must not change: compare the generator's output before and after.

### Working with the pin

- To take a new version: check it out in `lib/agda-nn`, run `make pins check`, and commit the pin on its own, saying what it
  brings.
- To change both: edit `agda-nn` on a branch (the submodule is a normal checkout), and push it before committing the pin, or
  CI cannot fetch the commit.
- To move `agda-reals`: first in `agda-nn`, then both pins of `agda-MLIR` in one commit.
- New lemmas for `agda-reals` are staged in `agda-nn`, also those that `agda-MLIR` needs.
