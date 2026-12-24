# The other libraries, and how `qbs` should use them

Date: 2026-12-24, read against `agda-reals` 16bace1 and `agda-MLIR` e855eca.  "Tested" means that Agda (or the command
in question) was run; everything else was read from the sources.

**Status.**  Two splits are in progress, each in its own repository and not in `qbs`: `agda-logic` out of `agda-reals`,
and `agda-nn` out of `agda-MLIR`.  `qbs` has nothing to do for them now.  Its next item is in [TODO.md](TODO.md).

| Question | Section |
|---|---|
| What depends on what? | [The chain](#the-chain) |
| What could go wrong with it? | [Points to watch](#points-to-watch) |
| Which code moves, and when? | [What moves where](#what-moves-where), [Order](#order) |
| Should `qbs` use `agda-reals`? | [What `qbs` could use](#what-qbs-could-use) |
| What is in `agda-reals` today? | [What `agda-reals` offers](#what-agda-reals-offers) |
| How is `agda-nn` split off? | [Splitting off agda-nn](#splitting-off-agda-nn) |

## The chain

Each library may import only those to its left:

> `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`

| Library | Holds | Where it is today |
|---|---|---|
| `agda-logic` | the internal logic of a category: forcing, formulas, proof language | `agda-internal-logic/` in `agda-reals` |
| `agda-reals` | real numbers objects in a category; Bishop's reals; analysis over an abstract ordered field | its own repository |
| `qbs` | quasi-Borel spaces, measures, probability, statistics | this repository |
| `agda-nn` | networks as functions over an ordered field: universal approximation, embedders | `UAT.*` in `agda-MLIR`, except `UAT.Link.*` |
| `agda-mlir` | the language, its emitter, AD, and the network programs `NN.*` | `agda-MLIR` |

**The chain is a sound choice.**  No import in the four repositories points against it.  Two of its links are used by no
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
   install it and `agda-logic`, `agda-hep` included.  Add it only with item 81, and keep `src/QBS.agda` free of it.
3. **One version of each library.**  `agda-MLIR` holds `agda-reals` as a submodule, and nested submodules can bring in two
   copies.  Register each library once, and let the last consumer list one commit for each.  The pins of `agda-categories`
   already differ: `c2e7c13` in the CI of `agda-reals`, `02be9337` (v0.3.0) in `qbs`.
4. **`NN.*` stays in `agda-mlir`.**  It imports the language and AD.  So does `UAT.Link.*`, which relates those programs
   to the abstract networks.  `agda-nn` should therefore keep a top-level name other than `NN`.
5. **`qbs` and `agda-nn` do not need `agda-logic` itself.**  They need only `Data.Real.*`, which imports neither the logic
   nor `agda-categories`.  If installing the rest becomes a burden, split off the abstract layer as well (M28 in the plan
   of `agda-reals`).
6. **`agda-logic` was split off once before and merged back** (2026-12-22), because it had to be registered by hand and
   nothing else used it.  The new split should make registration easy.

## What moves where

A lemma goes to the lowest library that can state it.

| From | To | What |
|---|---|---|
| `agda-reals` | `agda-logic` | `agda-internal-logic/`, with its documents |
| `agda-MLIR` | `agda-nn` | `UAT.*` except `UAT.Link.*`; the staged lemmas `Upstream.*` with their ledger |
| `agda-nn` | `agda-reals` | later: `Upstream.*`; then `UAT.Base` (box continuity), `UAT.PL.*`, `UAT.Poly.*`, and `UAT.Series` and `UAT.Family`, which they import |
| new | `agda-reals` | Cauchy's functional equation on a ball (item 63) |
| new | `agda-nn` | the pair condition makes the embedder affine (item 64); then the PAIRS theorem, with item 65 of `qbs` |
| – | `qbs` | nothing moves in; it gains the statistics of plan 07, and item 81 |

## Order

1. Split off `agda-nn` together with its staged lemmas, depending on `agda-reals` only.  *In progress.*
2. Split off `agda-logic`.  *In progress*, independent of 1.
3. Offer the staged `Upstream.*` lemmas to `agda-reals`; then update the pins of `agda-nn` and `agda-MLIR`.
4. Move `UAT.Base`, `UAT.PL.*`, `UAT.Poly.*` to `agda-reals`.  This brings Bernstein's theorem below `qbs`, which the
   density theorem of item 66 (b) needs.  Two things to do first: define `relu` lower down, since `UAT.PL.Interval` takes it
   from `UAT.Net.Shallow`; and show that box continuity agrees with that of `agda-reals` in dimension 1.
5. Item 81 in `qbs`, when 66 (b) or the PAIRS theorem needs it.  This adds the link `agda-reals` < `qbs`.
6. The PAIRS theorem in `agda-nn`.  This adds the link `qbs` < `agda-nn`, for the statistical part only.

The staged lemmas go along in step 1 because `agda-nn` uses all 11 of those modules and `agda-MLIR` only a few.  The split
then needs no change to `agda-reals` and renames no module.  Until step 3, a few modules of `agda-MLIR` import a lemma from
`agda-nn`.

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

Changes since the first audit (2026-12-12, 66 commits earlier):

| Topic | December 12 | Now |
|---|---|---|
| roots, logarithm, real powers | absent, or without a model | done; Bishop's reals are a model |
| derivatives | in progress | done, with monotonicity from the sign; the mean-value inequality is staged in `agda-MLIR` |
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

Working notes for the session doing the split in `agda-MLIR`; nothing in this section is work for `qbs`.

- **What moves**: 66 modules `UAT.*` (15.0k lines, all but `UAT.Link.*`), 11 modules `Upstream.*` (1.7k lines), `UAT.md`,
  `UPSTREAM.md`, `test/upstream.py`.
- **What stays**: the 9 modules `UAT.Link.*` (2.1k lines).
- **Who imports it**: outside `UAT`, nothing in `agda-MLIR` but `AgdaMLIR.Everything` imports the moved `UAT.*`.
- **Names**: all module names stay as they are.  Two libraries may share the prefix `UAT` if no full name occurs twice.

*Tested* on scratch copies, 2026-12-24:

- The 77 modules check on their own, with only `agda-reals` and the standard library imported, both at the present pin
  8ef11fb (9 min from cold, one process at a time, 1.8 GB) and at 16bace1.  So the pin can move later without repairs here.
- `AgdaMLIR.Everything`, `AgdaMLIR.Models` and `Driver.Main` check with the 77 modules deleted and `agda-nn` as a library.
  Agda reused the interfaces of all the modules that stay, `UAT.Link.*` included, and rechecked only `Everything` itself.
- Not tested: the build of the generator, the emitted programs, CI.

**Decisions.**  The repository is `git@github.com:cspollard/agda-nn.git` (created 2026-12-24).  Defaults, to confirm: the
history of the moved files is kept; the first version pins `agda-reals` at 8ef11fb, as `agda-MLIR` does now, so that the
split changes no version.  Pushing to it needs the owner's go-ahead.

### A. Make `agda-nn`

1. Extract the history, in a fresh clone and never in a working copy (`git filter-repo` rewrites it):

   ```
   git clone --no-local <agda-MLIR> agda-nn && cd agda-nn
   git filter-repo --path src/UAT --path src/Upstream --path UAT.md --path UPSTREAM.md --path test/upstream.py --path LICENSE
   git filter-repo --force --invert-paths --path src/UAT/Link
   ```

   *Tested:* this leaves 17 commits.
2. Add `agda-nn.agda-lib` (`depend: standard-library-2.3 agda-reals`), the submodule `lib/agda-reals` at 8ef11fb, and
   `src/AgdaNN/Everything.agda`, which imports all 77 modules (a plain `Everything` clashes with that of `agda-reals`).
   `agda-categories` is not imported, but must be registered, since `agda-reals.agda-lib` names it.
3. Copy from `agda-MLIR` and cut down: `scripts/check-each.py`, `test/docs_check.py` and its test, the hook, `docs/STYLE.md`
   (Agda rules, resource limits, staging), `CLAUDE.md`, and a `Makefile` with `check`, `profile`, `upstream`, `docs-check`.
4. Add a layout check: `UAT.*` and `Upstream.*` import only the standard library, `Data.Real.*` and each other.  Until now
   this was a grep described in `UAT.md` §2.
5. Write a `README.md`; in `UAT.md`, say that `UAT.Link.*` is in `agda-mlir` and mend the links to files that did not move.
6. CI: the Agda half of `agda-MLIR`'s `check.yml`, with its cache.
7. `make check`, `make upstream`, `make docs-check`; commit; `git remote add origin git@github.com:cspollard/agda-nn.git`; push.

### B. Use it in `agda-MLIR`, in one commit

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
   `STYLE.md`, the staging rule moves to `agda-nn`, and a rule for moving the pin (below) comes in.
6. The checklist of `docs/STYLE.md`.  The emitted programs must not change: compare the generator's output before and after.

### Working with the pin

- To take a new version: check it out in `lib/agda-nn`, run `make pins check`, and commit the pin on its own, saying what it
  brings.
- To change both: edit `agda-nn` on a branch (the submodule is a normal checkout), and push it before committing the pin, or
  CI cannot fetch the commit.
- To move `agda-reals`: first in `agda-nn`, then both pins of `agda-MLIR` in one commit.
- New lemmas for `agda-reals` are staged in `agda-nn`, also those that `agda-MLIR` needs.
