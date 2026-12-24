# The other libraries, and how `qbs` should use them

Date: 2026-12-24.  This replaces `RealsAudit.md` (2026-12-11 and 12), which asked whether `qbs` should depend on
`agda-reals`.  Read against `agda-reals` 16bace1 and `agda-MLIR` e855eca.  "Tested" means that Agda was run on it;
everything else was read from the sources and documents.

## Summary

- Two libraries will be split off: **`agda-logic`** from `agda-reals`, and **`agda-nn`** from `agda-MLIR`.  The
  dependencies will eventually be the chain

  > `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`

- **The chain is a sound choice.**  No import in the four repositories points against it.  Two of its links are not used
  by any code today, `agda-reals` < `qbs` and `qbs` < `agda-nn`, so they should be confined to a few modules (below).
- **`qbs` needs nothing from `agda-reals` for its measure theory**, which computes with lower cuts in [0, ∞] and not in
  a field.
- **If `qbs` wants the analysis there, it should make its signed values an instance** of the abstract ordered field
  (item 81 of [plan 07](plans/ExpFam.md)).  No map to Bishop's reals is needed, contrary to what the old audit assumed.

## What each library holds

| Library | Holds | Today | State |
|---|---|---|---|
| `agda-logic` | the internal logic of a category: forcing, formulas, proof language, theories | `agda-internal-logic/` in `agda-reals` (`Categories.Internal.*`, 7.6k lines) | separable: imports only `agda-categories` and stdlib, which `make layout` enforces |
| `agda-reals` | real numbers objects in a category; Bishop's reals; analysis over an abstract ordered field | its own repository (266 modules, 57k lines without the logic) | active |
| `qbs` | quasi-Borel spaces, measures, probability, statistics | this repository | active |
| `agda-nn` | networks as functions over an ordered field, and theorems about them: universal approximation, embedders | `UAT.*` except `UAT.Link.*` in `agda-MLIR` (15.0k lines) | separable once its staged lemmas have a home (below) |
| `agda-mlir` | the language, its emitter, AD, and the network programs `NN.*` | `agda-MLIR` | active |

The names `agda-logic` and `agda-nn` are the planned ones.  The free cartesian category and the AD library, which
`agda-MLIR`'s `Factorization.md` also proposes to split off, are outside this chain.

## Is the chain a good choice?

**Yes, as a rule about who may import whom.**  Points to watch, in order of importance:

1. **`qbs` < `agda-nn` should cover only the statistical part.**  The approximation theorems need only `agda-reals` and
   are constructive.  `qbs` takes excluded middle as a parameter and is slow to check from cold (29 minutes for 322
   modules in November; 402 now).  What needs both is the PAIRS theorem and, later, losses as likelihoods.  Keep those in
   one folder of `agda-nn`, and let a layout check forbid `qbs` in the rest, as `agda-reals` does for its layers.  Agda
   checks only what is imported, so the approximation theorems then cost no more than now.
   The alternative is to make `qbs` and `agda-nn` siblings and to join them in `agda-mlir`.  It avoids this link, but puts
   a theorem about abstract networks in a compiler repository.  The chain is better.
2. **`agda-reals` < `qbs` makes every user of `qbs` install `agda-reals` and `agda-logic`**, `agda-hep` included, as soon
   as `qbs.agda-lib` names it.  Add it only with item 81, and keep `src/QBS.agda` free of it.
3. **The network programs do not move.**  `NN.*` in `agda-MLIR` imports `Signature`, `Syntax`, `Linear` and `AD`, so it
   stays in `agda-mlir`, with `UAT.Link.*`, which relates it to the abstract networks.  Two libraries will then have
   `NN` in their names; `agda-nn` should keep a different top-level namespace (`UAT`, or a new one).
4. **One version of each library.**  `agda-MLIR` holds `agda-reals` as a submodule, pinned at 8ef11fb (2026-12-13).  With
   nested submodules a chain of five can bring in two copies of `agda-reals`.  Register each library once, and let the
   consumer at the end list one commit for each.  The pins of `agda-categories` already differ: `agda-reals`' CI uses
   `c2e7c13`, `qbs` uses `02be9337` (v0.3.0).
5. **`agda-logic` is for the categorical half of `agda-reals`.**  `Data.Real.*` imports neither the logic nor
   `agda-categories`, and it is all that `qbs` and `agda-nn` need.  If installing the rest becomes a burden, split off
   the abstract layer too (M28 in `agda-reals`' plan).  This is not needed now.
6. **`agda-logic` was split off once and merged back** (2026-12-22): it had to be registered by hand and nothing else
   used it.  Split it again when a second library wants it.

## What `agda-reals` offers now

The old audit is 66 commits behind.  What changed since:

| Topic | December 12 | Now |
|---|---|---|
| Roots, logarithm, real powers | absent, or stated without a model | done; Bishop's reals are a model |
| Derivatives | in progress | done: rules, monotonicity from the sign, exp, log, roots, trigonometry; no mean-value inequality (staged in `agda-MLIR`) |
| Trigonometry, π, erf | power series only | done; no Gaussian integral, so the limit of erf is open |
| Dedekind reals | a specification with no model | Bishop's reals are a model; the construction from power objects still has none |
| Uniqueness of the reals | initial and terminal among fields | also as universal-property definitions, with converses |
| Proof language | forcing and covers by hand | `do`-notation, and proofs with named variables (`Categories.Internal.Proof.Named`), so far in a few files; easier to read, not shorter |
| Layers | recently separated | `Data.Real` imports no categories and `Data.Real.Abstract` imports only stdlib; enforced by `make layout` |

The two hierarchies are now distinct.  `Categories.Object.Reals.*` is about real numbers objects in a category.
`Data.Real.*` is about ordinary setoids: `Data.Real.Abstract` for any ordered Heyting field, `Data.Real.Bishop` for one
model.  `Reals.Instance.Setoids.*` connects them.

Weak points for a user, from its own audit (2026-12-22): two developments of series and exp, giving Bishop's reals two
exponentials not proved equal, with the logarithm only for the categorical one; and no test that a real number can be
computed.  There is no integration theory.

## What `qbs` could use

| Need of `qbs` | Where it is now | Would `agda-reals` help? |
|---|---|---|
| values of measures in [0, ∞] | `Analysis/LowerReals*`, `OmegaSemiring` | no: it has fields, not ω-continuous semirings |
| exp, log on those values | `Exp`, `NegExp`, `Continuous/Log*`, `ExpWeight` | no: proved here on cuts |
| derivatives, FTC, integrals | `Analysis/Deriv*`, `FTCDyadic`, `ChangeOfVariables` | no: tied to the integral here, and it has none |
| signed values as an ordered field | `Sg`: a commutative ring with a partial order | **yes**, through item 81 |
| uniform continuity, polynomials, Bernstein's theorem | absent | **yes**, through item 81 (Bernstein once `agda-reals` has it) |
| dropping excluded middle | `docs/Classical.md` | only in part: located reals help, but the fan theorem, the Borel case splits and resizing remain |

**Item 81.**  `Data.Real.Abstract` works at any universe level and mentions no ℚ, so `Sg` can be an instance with no
conversion between ℚ and ℚᵘ.

- *Tested:* a scratch module takes `IsOrderedHeytingField`, `IsPseudoOrderedLattice` and `IsArchimedean` for `Sg` as
  hypotheses and applies `UAT.Poly.Bernstein.bernstein` at `Sg`.  It typechecks in 21 s with `qbs` built.  This shows that
  the libraries fit together, not that the hypotheses hold.
- *Proved:* the commutative ring (`Signed.isCommutativeRing`).
- *To prove, from `lem₁`:* the strict order, inverses (from `LogRecip.recC-mul`), the lattice and comparison (from
  `MonusAlg.cut-total`), the Archimedean property.  Cauchy completeness is separate; Bernstein does not need it.

**Options considered**

| Option | Verdict |
|---|---|
| No dependency | right until something needs item 81 |
| `Sg` as an instance, in a module outside `src/QBS.agda` | **recommended** when 66 or the PAIRS theorem needs it |
| A map between `Sg` and Bishop's reals | not needed; it would also bring in the change of rationals |
| `agda-reals` as the real line of the continuous model | no: a rewrite of the most stable layer, and `lem` stays |
| Constructive probability | a separate research project (`docs/ConstructiveLit.md`) |

## What moves where

A lemma goes to the lowest library that can state it.

| From | To | What |
|---|---|---|
| `agda-reals` | `agda-logic` | `agda-internal-logic/`, with `Logic.md`, `Tutorial.md`, `LogicDSL.md` |
| `agda-MLIR` | `agda-reals` | the staged `Upstream.*` lemmas; box continuity (`UAT.Base`); `UAT.PL.*`, `UAT.Poly.*` |
| `agda-MLIR` | `agda-nn` | the rest of `UAT.*` except `UAT.Link.*` |
| new | `agda-reals` | Cauchy's functional equation on a ball (item 63 of plan 07) |
| new | `agda-nn` | the pair condition makes the embedder affine (64); then the PAIRS theorem, with `qbs`'s item 65 |
| – | `qbs` | nothing moves in; it gains the statistics of plan 07 and item 81 |

## Suggested order

1. Offer the staged `Upstream.*` lemmas to `agda-reals`, and update the pin in `agda-MLIR`.  `agda-nn` cannot leave
   before this, or it would have to take the staging folder with it.
2. Move `UAT.Base`, `UAT.PL.*`, `UAT.Poly.*` to `agda-reals`.
3. Split off `agda-nn`, depending on `agda-reals` only.
4. Item 81 in `qbs`, when it is needed.  This adds `agda-reals` < `qbs`.
5. The PAIRS theorem in `agda-nn`.  This adds `qbs` < `agda-nn`.
6. `agda-logic`, when a second library wants it.

Nothing here blocks the next item of `qbs` itself (61, see `TODO.md`).  The documents of the other repositories
(`Factorization.md` and `UAT.md` in `agda-MLIR`, `LogiSplit.md` and `PLAN.md` in `agda-reals`) do not mention this chain yet.
