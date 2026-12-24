# Plan 08: Poisson processes and what `agda-hep` needs

Goal: fill the requests that [`agda-hep`](https://github.com/cspollard/agda-hep) made against `qbs` at `1c89633`
(2026-12-23).  They want the likelihood of a parameter θ as a density between two Poisson processes, and proofs of
what weighted simulated samples estimate.  Item numbers continue plan 07 (last: 66).  Branch: `dev/for-hep`.

**Status:** done 2026-12-23: items 67–78 (requests 1–5) and the close (order of work, step 4); 2026-12-24: one import and
easier interfaces (log, "Outcome, use from outside"), merged into `main`
(cspollard/qbs#1), and selection of points with some small lemmas (cspollard/qbs#2, `Continuous/PoissonSelect`).  The reply to `agda-hep` is
drafted in [08-reply.md](08-reply.md) and not sent.  Request 6 stays deferred (below).

## Tracker

| Request | In short | Items | Needs | Size | State |
|---|---|---|---|---|---|
| 1. Poisson process | `ListQ`, `ExpM μ = Σₙ μⁿ/n!`, `PPP`, `PPP-likelihood` | 67–69 | – | M | done |
| 2. Kernels | `ExpM`, `PPP` as kernels in θ; `L : Θ × ListQ X ⇒ WQ` | 70–71 | 67–69 | M | done |
| 3. Superposition, restriction | independent parts; Poisson counts | 72–75 | 67–69 | L | done |
| 4. Campbell's formulas | mean and covariance of `Σᵢ f(xᵢ)` | 76–77 | 67–69 | L | done |
| 5. Rationals in `Sg` | ordered ring embedding of ℚ | 78 | – | S–M | done |
| 6. Later | uniqueness, CLT, finite model | – | – | – | deferred (below) |

Requests 2, 3, 4 are independent of each other once 1 is in; 5 is independent of everything.

## What exists

- **The prototype**, `docs/qbs/PoissonProcess.agda` in the `agda-hep` working tree (200 lines, not committed there on
  2026-12-23).  Rechecked against `1c89633`: exit 0, no output, 6.5 s with dependencies built.  It proves every
  statement of request 1.  To fit our rules it needs splitting, reasoning chains instead of nested `trans`, 8 lines
  brought under 130 columns, and one declaration (`ExpM-density`) under 1000 characters.
- **Already in `qbs`, repeated in the prototype:** `powH` is `IID.fⁿ`, `pow-map` is `IID.mapM-prodⁿ` (other
  direction), `mass` is `SFiniteNorm.massP`.
- **Kernels:** `SFiniteSum.{sumK, ∫ᴹ-sumK}`, `CondIID.{kpow, kpow-iid, ψH, jointM, ∫-joint}`,
  `HalfLineNegExp.negExpH : WQ ⇒ WQ`, `SFiniteIncl.scoreH : WQ ⇒ T 1`, `Product.{intL, intR}`.
- **Not in `qbs`:** a kernel scaled by a weight that depends on θ; a map out of `C × ΣQ P` by cases; a sum of two
  measures (only countable `sumPre`); a scalar covariance (only `RandomVectorDefs.covM`); an order on `Sg` (only
  `_≤∞_` on `Sg∞`).
- **Tested in a scratch module (exit 0):** the first two gaps close in a few lines, and the case map computes by `refl`.

  ```
  copairΣ₂ : (∀ i → C × P i ⇒ Y) → C × ΣQ P ⇒ Y      -- evalQ ∘ ⟨ copairΣ (curryQ (fᵢ ∘ swap)) ∘ snd , fst ⟩
  consH    : X × ListQ X ⇒ ListQ X                   -- copairΣ₂ (λ n → inj (suc n))
  scaleK   : (Θ ⇒ WQ) → (Θ ⇒ T X) → (Θ ⇒ T X)        -- T snd ∘ ψH ∘ ⟨ scoreH ∘ w , K ⟩
  ```

  So sequences need no change to `Complete`, and `_++_`, `consH`, sums over a sequence and `L` all come from `copairΣ₂`.

## Decisions (proposed)

- **Adopt the prototype, restructured.**  Statements and names stay as `agda-hep` wrote them, so their code ports by
  changing imports.  Three modules instead of one: the space, the measure, the process.
- **Request 3: prove splitting first, derive the rest.**  For measures μ on X and ν on Y, let μ ⊕ ν be the measure on
  X + Y and `part : ListQ (X + Y) ⇒ ListQ X × ListQ Y` separate a sequence by side.  Then

  ```
  part⁎ (ExpM (μ ⊕ ν)) ≈ᴹ ExpM μ ⊗ ExpM ν
  ```

  This holds for *every* test, with no symmetry, so independence is an equality of measures (`Independence` uses the
  same strong form).  Restriction is the case where X is tagged by the decidable part A.  Superposition for symmetric
  `f` follows by forgetting the tags, and is the only place symmetry is used.
- **One induction for 3 and 4.**  Both go by "take off the first point", through `consH` and `Product.∫-prod′`.
  With a(i, j) = ∫∫ F dμⁱ dνʲ / (i! j!), splitting is (n+1) S(n+1) = Σ (i+1) a(i+1, j) + (j+1) a(i, j+1).  This is the
  recurrence that already proves `exp-add` (`Analysis/Exp`, `module Add`), so no binomial coefficients are needed.
- **Nonnegative first, signed last.**  Campbell's formulas are proved for `[0,∞]`-valued tests, where nothing needs to
  be integrable, then carried to `SgT` by parts.
- **Finite mass is a hypothesis only where it is needed.**  `ExpM` and its laws hold for any s-finite μ.  At mass ∞,
  `PPP μ` is the zero measure (e^{−∞} = 0); `PPP-prob`, the independence statements and Campbell assume bounded mass.
- **Embed ℚ by clipping.**  `LogRat.rc p` is already the cut of max(p, 0) for every rational p, so
  `ratS p = rc p − rc (−p)` needs no case split in its definition.

## Items

**A. The process (request 1)**

- **67. `Continuous/ListQ`** [done] – `Pow`, `ListQ`, `inj`, `copairΣ₂`, `nilH`, `consH`, `_++_`, `mapL`, `prodL`, and
  `prodL` of a cons and of an append.  `copairΣ₂` holds over any random source, so it goes in its own module beside
  `Complete` (not into it: `Complete` is widely imported and editing it rebuilds much of the library).
- **68. `Continuous/ExpMeasure`** [done] – `ExpM`, `∫-ExpM`, `ExpM-cong`, `ExpM-density`, `ExpM-map`, on `IID.fⁿ`/`mapM-prodⁿ`.
- **69. `Continuous/PoissonProcess`** [done] – `PPP`, `PPP-prob`, `L`, `PPP-likelihood`, `PPP-map`, and `PPPᵖ`, the process as a
  `C.Pre` (by `normPre` with n = 1).  `Var`, `Indep` and `Moments` take a `C.Pre`, so item 77 needs it.

**B. Kernels (request 2)**

- **70. `Continuous/PoissonKernel`** [done] – `scaleK` with its integral, `ExpK`, `PPPK : (Θ ⇒ T X) → (Θ ⇒ T (ListQ X))`, and
  at each θ `ExpK K θ ≈ᴹ ExpM (K θ)`, `PPPK K θ ≈ᴹ PPP (K θ)` (from `kpow-iid` and `∫ᴹ-sumK`).
- **71. `Inference/PoissonLikelihood`** [done] – `LK g ρ : Θ × ListQ X ⇒ WQ` for `g : Θ × X ⇒ WQ`, equal at θ to `L (g θ) ρ`, so
  `PPP-likelihood` holds at each θ; then `jointM π (PPPK (g ⊙ ρ)) ≈ᴹ LK ⊙ (π ⊗ ExpM ρ)`, and `CoinPosterior.{posterior,
  bayes}` applied to `LK` at fixed data.  This last step is the use they describe, so it is the test of the interface.

**C. Splitting (request 3)**

- **72. `Analysis/ExpSplit`** [done] – the recurrence of `Exp.Add` for any array a(i, j), over an abstract ω-semiring.  `Exp`
  is left alone (refactoring it onto this is optional, and rebuilds a lot).
- **73. `Continuous/PoissonSplit`** [done] – `_⊕ᴹ_`, `part`, `ExpM-split`, `PPP-split`.
- **74. `Continuous/{PoissonRestrict, PoissonPartition, PoissonSuper}`** [done] – for `A : X ⇒ BoolQ`, the points in A and
  outside A are independent Poisson processes; the same for a finite partition `X ⇒ FinQ k`; `SymT` and superposition
  (`ExpM-super`, `PPP-super`) for symmetric tests.
- **75. `Inference/PoissonDist`** [done] – the law of the number of points: P(N = n) ≈ e^{−l} lⁿ/n!; counts in the cells of a
  finite partition are independent (the binned likelihood); mean and variance l, as item 77 at f = g = 1.

**D. Campbell's formulas (request 4)**

- **76. `Continuous/PoissonSum`** [done] – `sumL f : ListQ X ⇒ WQ`, and for `[0,∞]`-valued tests, with m = μ(X) bounded:
  E Σf ≈ ∫ f dμ and E (Σf · Σg) ≈ ∫ f g dμ + ∫ f dμ · ∫ g dμ.
- **77. `Continuous/Campbell`** [done] – `sumT` on `ListQ` for signed tests, integrability, `Cov` for a `C.Pre`, `campbell₁`,
  `campbell₂ : Cov (Σf) (Σg) ≃ ∫ f g dμ`; the compound Poisson corollary at `X = RQ × Y`, `f (w , y) = w · h(y)`, with
  negative weights.

**E. Rationals (request 5)**

- **78. `Continuous/RationalSigned`** [done] – `ratS : ℚᵘ → Sg` with `ratS-cong`, `-0`, `-1`, `-+`, `-neg`, `-*`; an order `_≤S_` on `Sg`
  (cross-added, finite witness, as `_≤∞_`); `ratS` preserves and reflects it, hence is injective.  Then the same for
  stdlib's normalised `ℚ` through `toℚᵘ`, since `agda-hep` computes in `ℚ`.

## Order of work

Each round is skeletons, a check that the statements are true and general, then fills.  A round ends with `Interface.md`,
`Modules.md` and the tracker updated, and `make doccheck` and `make longcheck` clean.

1. **Items 67–69.**  Unblocks everything, and lets `agda-hep` drop its copy.  Worth a merge on its own.
2. **Items 70–71 and 78.**  Independent, so they can go in parallel.  After this the likelihood is a function of θ.
3. **Items 76–77**, then **72–74**, then **75** (needs both).  Campbell comes before splitting although it is request 4:
   it is the simpler use of the first-point induction, so it settles the pattern.
4. **Close** [done].  A worked example in `Example/` (binned and unbinned likelihood of one model), a `Guide.md` entry,
   README headline, and a reply to `agda-hep` listing the names that differ from what they asked.

## Checked before planning

Exact rational arithmetic on small finite measures, up to 5 points: splitting holds for order-dependent tests;
superposition fails for an order-dependent test and held on the symmetric one tried; both nonnegative moment identities hold; `p ↦ (p⁺, p⁻)`
is additive and multiplicative in the cross-added form.  This tests finite values only: each statement still needs its check at ∞ and 0 · ∞.

## Risks

- **`ListQ` lives over `Lift ℕ`** (`ΣQ` needs its index in `Set₁`).  Keep `lift`/`lower` inside item 67.
- **Implicit arguments.**  The prototype has to pass almost all of them; expect the same in 73 and 77.
- **Splitting over the concrete cuts could be slow.**  Hence item 72 over an abstract semiring.

## Deferred (request 6)

- **Agreement on every ∏ g implies agreement on symmetric tests.**  Do not promise this for every X.  It needs uniqueness of
  measures from rectangles, which `qbs` lacks (`Independence` header, TODO), and it is unclear that it is true for a
  general quasi-Borel X, whose product can have more tests than the rectangles generate.  Plausible for X = RQ.
- **Central limit theorem**, or a Gaussian bound.  Already open in `TODO.md`; a project of its own.
- **Finitely supported measures over any commutative ring.**  A third model, not an instance of `Model.*`, whose sums
  range over arbitrary index sets.  It would let `agda-hep` drop classical logic in the finite case; plan separately.

## Questions for `agda-hep`

Answered in their `docs/qbs-requests.md` (seen 2026-12-23): stdlib `ℚ`; a map to a finite set is convenient
(`X → Maybe (Fin n)`, the case `k = n + 1`); both of 3 and 4 are done.  The new questions are in the draft reply.

1. Is stdlib `ℚ` the right source for item 78, or do they want `ℚᵘ`?
2. Is a partition given as `X ⇒ Fin k` convenient for their binnings, or do they have a list of decidable parts?
3. Which of requests 3 and 4 do they need first?  They are independent, so the order above can change.

## Log

- 2026-12-23: requests received, prototype rechecked, plan written.
- 2026-12-23: **Outcome, round 1** (items 67–69).  All four modules check, with no holes and no change to any statement
  of the prototype.  What differs from the route:
  - `copairΣ₂` is in `QBS/CoproductParam`, with `copairΣ₂-pt` (by `refl`).
  - `inj` is the coproduct injection of `Complete.indexedCoproduct`.  `_++_` recurses on the length (`appⁿ`).
  - `ListQ` also has `prodL-mapL`, `prodL-1` and the pointwise laws of append and `mapL`.
  - `powH`/`pow-map` of the prototype are `IID.fⁿ`/`mapM-prodⁿ`; `mass` is `SFiniteNorm.massP`.  Importing `IID` rather
    than `FinProd` alone costs about 3 s and 440 MB of loading (4.7 s / 0.67 GB against 7.6 s / 1.11 GB for a module
    that only imports them).  Moving `fⁿ` and `mapM-prodⁿ` to a lighter module would recover it.
  - New names: `PPP-∫`, `massP-map`, `∫-ExpM-1`, `layer-cong`, `PPPᵖ`, `∫-PPPᵖ`.
  - Each module checked alone, dependencies built (`+RTS -M3G`, time / peak memory footprint): `CoproductParam`
    3.1 s / 0.44 GB; `ListQ` 8.2 s / 1.17 GB; `ExpMeasure` 9.1 s / 1.14 GB; `PoissonProcess` 8.8 s / 1.15 GB.
- 2026-12-23: **Outcome, round 2** (items 70, 71, 78).  Five modules check, with no holes.  What differs from the route:
  - `scaleK` is not Poisson-specific, so it is in `Continuous/KernelScale`, together with `_⊙_`, the kernel with a density
    (`g ⊙ ρ`, the join of θ-scaled point masses against δ_θ ⊗ ρ).  `ExpK`, `PPPK` are in `Continuous/PoissonKernel`.
  - `LK` and `LK-at` are `abstract`: checking `PPP-likelihoodK` against the unfolded `LK` did not finish (stopped after
    100 s); with `LK` abstract and `ProdReweight.reweight-cong` the module takes 9 s.  Users go through `LK-at`.
  - `jointM` is that of `CondIID`; the joint law is `PPP-joint`, with `reweightPre (LK g ρ)` for `LK ⊙`.  Bayes at fixed
    data is `likAt`, `posteriorPPP`, `bayesPPP`: the prior is a `C.Pre Θ`, and the user supplies the normaliser n with
    `(∫ likAt dp) · n ≈ 1`.
  - The order `_≤S_` is in `Analysis/SignedOrder`, over any ω-semiring.  `RationalSigned` is in `Continuous/`, not
    `Analysis/` as planned, because it uses `Continuous.LogRat.rc` (no `Analysis` module imports from `Continuous`).
  - New names: `scaleK`, `∫ᴹ-scaleK`, `_⊙_`, `⊙-at`, `massK`, `ExpK`, `ExpK-at`, `PPPK`, `PPPK-at`, `PPP-cong`, `LK`,
    `LK-at`, `PPP-likelihoodK`, `PPPK-likelihood`, `PPP-joint`, `likAt`, `likAt-at`, `posteriorPPP`, `bayesPPP`, `_≤S_`
    and its laws, `rc-⊕`, `rc-⊗`, `ratS`, `ratℚ` and their laws.
  - Each module checked alone, dependencies built (`GHCRTS=-M3G`, time / peak memory footprint): `KernelScale`
    5.2 s / 0.72 GB; `PoissonKernel` 8.5 s / 1.19 GB; `PoissonLikelihood` 9.0 s / 1.34 GB; `SignedOrder`
    2.4 s / 0.35 GB; `RationalSigned` 5.5 s / 0.86 GB.
- 2026-12-23: **Outcome, round 3, items 76–77.**  Six modules check, with no holes.  What differs from the route:
  - Both moment identities for `ExpM` hold for every s-finite μ, also at m = ∞ (e^∞ = ∞, and a nonzero right-hand side
    makes some layer infinite), so `ExpM-sum₁`/`ExpM-sum₂` have no hypothesis.  Only the `PPP` forms need bounded mass.
  - The first-point step is `Continuous/ExpFirst`: `consInt` and `layer-cons`,
    (n+1) ∫ F d(layer μ (n+1)) ≈ ∫ (∫ F(x ∷ xs) d(layer μ n)) dμ(x), for every test F.  **Item 73 can reuse it**: it
    is the step behind (n+1) S(n+1) = Σ …  No Mecke formula was needed or proved.
  - The recurrences in n are solved and summed over an abstract ω-semiring in `Analysis/ExpMoments` (`First`,
    `Second`); they cancel n+1 with its reciprocal, so there is no subtraction and no case split at ∞.
  - `Cov` is in `Continuous/SignedCov`, with `Cov-Var` and `covM-Cov` (by `≃-refl`).  It takes `Int₂` proofs and gets
    the product from `RandomVectorAlg.Int-mul`.
  - `campbell₂` assumes only that f² and g² are μ-integrable: with bounded mass f ≤ f² + 1 gives f (`Int-of-sq`).
  - The compound Poisson corollary (`compound-mean`, `compound-cov`) is in `Campbell`, for `wT h = (idT ∘ fst) · (h ∘
    snd)`; `compound-cov` assumes w² h² and w² k² integrable.  Semiring identities are in `Continuous/CampbellAlg`.
  - `campbell₂` took 107 s while the signed bookkeeping was inferred from the unfolded `Cov`; stating it on abstract
    signed values (`CampbellAlg.cov-sg`) and passing them explicitly brought it under 1 s.
  - New names: `sumⁿ`, `sumL` and its values, `sumL-cong`, `ExpM-sum₁`, `ExpM-sum₂`, `PPP-sum₁`, `PPP-sum₂`, `consInt`,
    `consInt-pt`, `layer-cons`, `Cov`, `Cov-irr`, `Cov-Var`, `covM-Cov`, `Int-fg`, `sumT`, `P`, `sumT-Int`,
    `Int-of-sq`, `sumT-Int₂`, `Int-prod`, `campbell₁`, `campbell₂`, `campbell-var`, `Int-μfg`, `wT`, `sqW`, `wT-Int`,
    `sqW-Int`, `compound-mean`, `compound-cov`.
  - Each module checked alone, dependencies built (`GHCRTS=-M4G`, time / peak memory footprint): `ExpMoments`
    2.9 s / 0.40 GB; `ExpFirst` 8.0 s / 1.17 GB; `PoissonSum` 12.3 s / 1.27 GB; `SignedCov` 7.6 s / 1.09 GB;
    `CampbellAlg` 2.5 s / 0.35 GB; `Campbell` 13.3 s / 1.19 GB.
- 2026-12-23: **Outcome, round 3, items 72–75.**  Eleven modules check, with no holes.  What differs from the route:
  - `ExpSplit` quantifies the recurrence over all tests, since the test changes at each step (F becomes F(x ∷ ·)).
  - Item 73 did not reuse `ExpFirst.layer-cons`: it needs the first point taken off under a product
    (`ExpFirstProd.layer-cons-⊗`).  Also new: `SumMeasure` (`⊕ᴹ`), `ListSplit` (`part`), `CoproductParamBin`
    (`casesP`), and `NegExpAdd` (e^{−(x+y)} = e^{−x} e^{−y} at every x, y, so `PPP-split` has no mass hypothesis).
  - Item 74 is three modules.  `PoissonRestrict`: the product law holds at any mass; the law of one side needs only the
    other side of bounded mass (and some bound is needed: at infinite mass outside A, `PPP μ` is zero).
    `PoissonPartition`: stated for a family of decidable sets that is disjoint and covers μ-almost everything, with a map
    `X ⇒ FinQ k` as the special case (`FinQ`, the coproduct of k points, is new).  `PoissonSuper`: `SymT` is invariance
    under swaps of adjacent entries; `ExpM-super`, `PPP-super` hold at any mass.
  - `PoissonDist`: `ℕQ` (the coproduct of countably many points) is new.  The count law and the joint law of the counts
    hold at any mass; `Poisson`, independence, mean and variance assume bounded mass.
  - No truth check was run for these items apart from the one in "Checked before planning": the statements are proved.
  - New names: see `docs/Interface.md`.
  - Each module checked alone, dependencies built (`GHCRTS=-M4G`, time / peak memory footprint): `ExpSplit`
    2.9 s / 0.40 GB; `NegExpAdd` 3.9 s / 0.52 GB; `CoproductParamBin` 3.2 s / 0.43 GB; `ListSplit` 8.8 s / 1.21 GB;
    `SumMeasure` 6.0 s / 0.79 GB; `ExpFirstProd` 12.9 s / 1.64 GB; `PoissonSplit` 15.0 s / 1.48 GB; `PoissonRestrict`
    10.3 s / 1.29 GB; `PoissonPartition` 12.1 s / 1.45 GB; `PoissonSuper` 10.6 s / 1.23 GB; `PoissonDist`
    12.3 s / 1.31 GB.
- 2026-12-23: **Outcome, close.**
  - `Example/PoissonModel`: intensity m(θ) s(x) + b(x); the unbinned likelihood written out, as a density, and in
    Bayes' rule; the binned one; and `binned-unbinned`: for an intensity constant on each bin, the probability of the
    counts of the data is the unbinned likelihood times ∏ᵢ ρ(bin i)^nᵢ / nᵢ!.  It needs no further hypothesis: it
    holds at 0 and ∞ (checked numerically over {0, ½, 1, 2, ∞}, up to three bins and counts up to 2, before proving).
  - Helpers, new: `Continuous/PoissonBins` and `Analysis/FinProducts`.  No existing statement changed.
  - Port check (a scratch module, not committed): every public name of the prototype, at its own type, follows from
    the library.  The differences are the table in [08-reply.md](08-reply.md).
  - Checked alone, dependencies built (`GHCRTS=-M4G`, time / peak memory footprint): `FinProducts` 2.8 s / 0.41 GB;
    `PoissonBins` 8.8 s / 1.28 GB; `PoissonModel` 12.0 s / 1.70 GB.
  - Follow-ups, the awkward spots of this first use from outside:
    1. A user of `PoissonLikelihood` must import internal modules to write its types (`SFiniteStrong.fixH` for
       g(θ , ·), `SFiniteReweight.{reweightPre, mulH}`, `SFiniteIncl.ιPre`, `SFiniteNorm.massP`); the example has some
       thirty import lines.  A module that re-exports the user-facing names would help.
    2. `LK` is abstract, and its only value lemma goes through `L` and `fixH`.  There is no public
       `massP (reweightPre g ρ) ≈ ∫ g dρ` (`ν-mass` is private there).
    3. No way to make a sequence from its entries, or to take its length (`ListQ`); `PoissonBins` has `tupleL`, and the
       counts are read off as `lower (proj₁ …)`.
    4. `PoissonDist.cellMass` takes the whole partition and its two proofs, and `counts-joint` has no form for a map
       `c : X ⇒ FinQ k`: `cell-disjoint c` and `cell-covers c μ` are passed by hand.
    5. The case split on a point of `BoolQ` is private in `PoissonPartition`, and the values of `PoissonDist.atQ` are
       not public (so the example does not state that the data lie in the event of their own counts).
    6. `∏ⁿ` has no public lemmas (they are now in `FinProducts`, with a bridge).
    7. Nothing relates `ListQ` of a discrete space to the discrete space on lists, which `agda-hep` would need.
    8. Implicit `{X}`, `{Θ}` have to be passed almost everywhere.
- 2026-12-24: **Outcome, use from outside** (the follow-ups above).  CI passed on `8742b46`, the first cold check, and
  the pull request into `main` is cspollard/qbs#1.  The work below came after
  that run: all 402 modules check together with dependencies built, but there has been no cold check of it.
  - 1: `QBS.Poisson`, one import for the public names.  The example now has one `QBS` import.  Arithmetic stays in the
    submodules `Values` and `Signed`, since `refl`, `_+_`, … clash with the standard library.
  - 2: `massP-reweight` and `LK-value` in `PoissonLikelihood`.
  - 3: `Continuous/ListEntries`: `tupleL` (moved from `PoissonBins`), `fromList`, `lengthL`, `entryL`, their laws.
  - 4: `Inference/PoissonBinned`: `binMean`, `counts-law-bins`, `counts-joint-bins`, `counts-Indep-bins` for
    `c : X ⇒ FinQ k`, with no side conditions.
  - 5, in part: `atQ-same`, `atQ-other`, and `countEvent-own` (the data lie in the event of their own counts).  The case
    split on `BoolQ` is still private.
  - Left: 6 (the bridge `∏ⁿ≈∏ᵛ` is re-exported), 7 (waits for `agda-hep`'s answer) and 8.
  - Checked alone, dependencies built: `ListEntries` 8 s, `PoissonBinned` 12 s, `Poisson` 10 s, `PoissonModel` 13 s.
