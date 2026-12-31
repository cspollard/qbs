# TODO: qbs

Open work for the library (see `README.md` for what exists). Library layout: `qbs.agda-lib`, sources in `src/QBS/`, `Makefile`.
Plans and per-module outcomes are in `plans/`; the current ones are `plans/08-for-hep.md`, `plans/ExpFam.md` (plan 07) and `plans/06-future-directions.md`.

Open items come first, easiest first. Finished items are at the end, one or two lines each, with a pointer to the module or plan for detail. Skeleton modules (with holes) live at their final paths: `make progress` accepts them and `make check` does not.

Build targets in brief: `make check` (strict, every module), `make progress` (skeletons allowed), `make doccheck`, `make longcheck` (long declarations), `make html` (HTML docs, formerly `make htmlbuild`), `make htmlserve`, `make profile-tree` and `make profile-QBS.<Module>` (timing).

## Next (chosen 2026-12-26)

**Next: a grid of parameter points for Lipschitz log densities, item 87** (`plans/ExpFam.md`, "How large must the embedding be?"): an explicit embedding size k, from the smoothness in the parameters.
Then a deep set with k outputs, item 88, in `agda-nn`.
With it, on the same grid: histograms of independent data, items 96–98 (`plans/ExpFam.md`, "Histograms"; the worst-case bound of 96 is done, `histogram-posterior-sq`): KL ≤ N² L² k^{−2/d} for k bins, N L² k^{−2/d} on average, and how fast that is next to Barron–Sheu bases and learned (PAIRS) embeddings.
Proposed to come first: the PAIRS theorem in more generality, items 90–95, in `agda-nn` (`plans/ExpFam.md`, "What is left of the paper"), in this order: no continuity (90, done), embeddings of larger dimension than the data (92, done), a nuisance integrated out (91, done), a nuisance profiled out (93, done), both for pools in any commutative monoid (94, done), and which monoids can occur (95).
After that, or in between: an unknown function as the nuisance, `Inference/HeadsFunction` (`plans/ExpFam.md`, "How much of the quasi-Borel category is used").
What an embedding is sufficient for, by what its head learns: done (`Inference/Heads*`). Which training sizes are enough: done in `agda-nn` (`UAT.Exchange.Size*`) and the two halves are joined there (`Stats.Join`).
How large the embedding must be for a given tolerance: items 83–87 are done (`Inference/EmbeddingSize`, `Inference/Grid`, `reals/QBS/Reals/EmbeddingSize`, `reals/QBS/Reals/Grid`), but for the rates of smoother log densities.
PAIRS for pooling in any commutative monoid: done in `agda-nn` (`UAT.Exchange`) for a posterior that respects adding data; with a nuisance, `Stats.NuisanceHead` there.
Large networks are nearly sufficient: done there for every continuous activation that is no polynomial (`Stats.Pairs.Universal`). In `qbs`, a small step: move the Cauchy completeness of the signed values from `agda-nn` (`Stats.Complete`) to `reals/`.

**First, refresh the upstream dependencies**: they may have changed substantially since these plans were written. What to look at is in `OtherLibrariesPlan.md`, "Refreshing the dependencies".

For plan 08: `plans/08-reply.md` can go to `agda-hep`, since CI has passed on everything it describes. Nothing in plan 07 waits for their answer.

## Open

- [ ] Poisson processes for `agda-hep` (plan 08, `plans/08-for-hep.md`): items 67–78 and the close are done. Merged into `main` on 2026-12-24 (cspollard/qbs#1), and the interfaces have one import, `QBS.Poisson` (log, "Outcome, use from outside"). Points can be selected and relabelled since cspollard/qbs#2 (`Continuous/PoissonSelect`). Left, in order: send the reply drafted in `plans/08-reply.md`; `ListQ` of a discrete space against lists, if `agda-hep` wants it; implicit arguments that have to be passed by hand. Deferred there: symmetric tests determined by products `∏ g`, a central limit theorem, finitely supported measures over any commutative ring. Optional: move `IID.fⁿ` and `mapM-prodⁿ` to a lighter module (about 3 s and 440 MB per importer).
- [ ] Small gaps noted in earlier items: `restrictM` (`Analysis/Restrict`) as a morphism of the continuous monad, like `scoreH`; Riesz for sub-probability measures (needs `μ-⊤ ≤ 1` in `BorelMeasure` and `mass` in place of `μ-⊤ ≈ 1` in `Daniell.Simple.∫-sconst`, `Ind`, `L-one`); disintegration along a continuous observation.
- [ ] Exponential families and PAIRS (plan 07, `plans/ExpFam.md`): everything that belongs in `qbs` is done, items 56–62, 65, 66 and 79–82; the plan lists the modules. The density theorem of 66 (b) holds for every uniformly continuous log-density (`reals/QBS/Reals/ExpFamilyDensity`, which uses `agda-reals`). Item 64 and the whole PAIRS theorem are done in `agda-nn`; for networks too, with continuous activations, and large networks are nearly sufficient; from one training size to every size, too (`Stats.Join`). One training size M ≥ 2 (Corollary 3), one fixed prior, and the affine form for networks are done too (`Stats.Pairs.Corollaries`). Left there: from nearly sufficient on pairs to every size; `plans/ExpFam.md`, "What is left of the paper", has the full list.  How large an embedding must be: items 83–86 are done (k points that ε-cover the parameters are enough for KL ≤ (Nε)²; `Inference/EmbeddingSize`, with the constants in `reals/`); a grid gives an explicit k for Lipschitz log densities (87, `Inference/Grid`); next are networks (88). `OtherLibrariesPlan.md` has the chain `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`, what moves where, and in which order.
- [ ] The library `reals/`: `make clean` does not delete its interfaces (`reals/_build`, `lib/agda-reals/_build`); its modules are not in `docs/Modules.md` or the HTML; `make longcheck` and `make doccheck` read `src/` only.
- [ ] Future directions (`plans/06-future-directions.md`, possibilities, not commitments): bias–variance decomposition and consistency; a higher-order showcase; a computable fragment; correctness of inference algorithms.
- [ ] Cleanup left from the 2026-11 audit (`audit/SUMMARY.md`, "Overall implementation status", column "Remains", and the per-domain reports): duplicate proof routes (legacy `ExpRate*` packs, the uniform moments, the location–scale law), generic constructions (`withDensity`, double strength, abstract Bayes), `*Alg`/`*Aux` merges, renames (`CoinIntegral`, `Coin*`, `StatisticalLemmas`), splitting `Inference/`, and headers that still cite "plan N item M". The renames wait on the maintainer's questions listed there.
- [ ] Simplification left from `plans/Simplify.md`: A.8; the rest of B.1 (commutativity is not generic, and the continuous model keeps its own `TM` and strength).
- [ ] Information quantities, follow-ups (plan 03, "Information quantities", out of scope): `log-mul` without positivity and finiteness hypotheses (the `0 · ∞` cases); KL between Gaussians of different variances (equal variance 1 is done: `ExpFamilyGaussKL.KL-gauss`, and `KL(N(μ,1) ‖ N(0,1)) = μ²/2` is `GaussExpFamily.KL-normal`); Fisher information (needs derivatives beyond the `½ⁿ` difference quotients of `SignedLimits.deriv-Ex`); data-processing inequality and chain rules (need disintegration).
- [ ] Inference beyond the first layer (plan 03, "Staging", steps 5–6): Gaussian estimation theorems and Gaussian–Gaussian conjugacy (the pieces exist: `GaussShift`, `GaussVar`, `SignedVar`; no assembled statement yet); confidence intervals, tests, maximum likelihood, Cramér–Rao.
- [ ] Probability beyond plan 05 (its "Out of scope"): conditional independence and disintegration (conditional expectation is done for statistics valued in a retract of Cantor space, `Continuous/CondExp`, `plans/09-bh-weight.md`; uniqueness of it up to null sets, and general targets, are open); the strong law and the central limit theorem; the hard half of de Finetti; uniqueness of products from rectangles; densities and Jacobians in several dimensions, rotation invariance of N(0, I), the density of N(μ, Σ).
- [ ] Compile time (see "Compile time" below): the 2026-10-25 baseline (117 modules, about 17 min) predates the signed layer; a cold `make check` on 2026-11-05 took 29 min (322 modules, 0 failures, 1.9 GB peak), with no per-module times. Re-measure per module with `make profile-tree` and `make profile-QBS.<Module>`; the success criterion is every module under 120 s, no definition above about 10 s. Do not run full cold checks casually.
- [ ] (future) Constructive foundations: `lem` is a module parameter, so no theorem is an axiom, but it is used in the lower reals (`near-sup`: `complement`, `cancel`), the fan theorem (`Clopen.Fan`), Borel-membership case splits, resizing and UIP at `Set₁` (`CutSum`), and the signed layer's finiteness decisions. `docs/Classical.md` lists every use and which are inherent; `docs/ConstructiveLit.md` has the literature and routes (valuations on the Cantor locale first). Removing `lem` needs located reals (Cauchy/Dedekind) and a `Fun` without the `complF` constructor, which touches `Fun-scale`, `Mask` and the Riesz pipeline.
- [ ] (future) Dedekind reals from ℚ (about 1.5–3k lines), if values below zero are needed in measures. Signed values on `[0,∞]` are done (see below); measures keep `[0,∞]` values.

## Library ergonomics (proposed, from a 2026-12 audit)

- [ ] A small shared prelude for the import/open preamble repeated in `Inference/` and `Continuous/` (time its effect on check cost first).
- [ ] Unused imports: on fresh HTML (2026-12-25) `make import-check` lists 32 in 16 modules, mostly the `Poisson*`, `List*` and `ExpFamily*` modules of `Continuous/`. With an `html/` from before those modules it passes and only notes the missing files, so regenerate it first.
- [ ] Share `hp≤1`: near-identical copies in `Analysis/{GeometricNorm, TailFTC, Unbounded}` and `Continuous/{LebesgueInterval, UniformMomentN}`.
- [ ] Importable entry points: `src/QBS.agda` exports nothing (qualified imports only) and reaches 369 of the 449 modules. For Poisson processes there is one: `QBS.Poisson`.

## The `simple` branch (future work, not the current focus)

A raw but promising redesign of the abstract layer, 36 commits ahead of `main`: `IsQBSLike` over a commutative measure monad with additive kernels, with the weights taken to be the scalars `M ⊤` (`plans/08-canonical-weights.md` on that branch, which calls the design it replaces "plan 07"; not the plan 07 of `main`). State: 46 modules in `src/`, the concrete models parked in `reference/`, outside the build; one open hole (`Presents.isAlgebraic` in `Categories/Monad/Algebraic.agda`), and the rest typechecks with it removed; no concrete model of the new interface yet; `make doccheck` fails there.

Before merging: fill or drop the hole, port the discrete model, then the s-finite one, and verify that `M ⊤` is [0,∞]. `main` remains the trunk.

## Finished

Newest first within each group.

### Poisson processes (plan 08, 2026-12-23)

- [x] Lemmas from `agda-hep` (2026-12-24): DONE. Keeping and relabelling the points (`Continuous/PoissonSelect`), `natE≈nat` for signed values, `rc-⊕-sub` and `rc-⊗ˡ`, and `uncurryDisc` for a morphism out of a discrete space with a parameter.

- [x] Use from outside (2026-12-24): DONE. One import (`QBS.Poisson`), sequences from their entries (`Continuous/ListEntries`), counts for a binning map (`Inference/PoissonBinned`), and the likelihood written out (`PoissonLikelihood.LK-value`).

- [x] Close: DONE. A counting experiment unbinned and binned (`Example/PoissonModel`, with `Continuous/PoissonBins`, `Analysis/FinProducts`), the Guide section, and the draft reply (`plans/08-reply.md`).

- [x] Items 67–78: DONE. The process and its likelihood, kernels in a parameter and Bayes' rule, Campbell's formulas, splitting, restriction, superposition and Poisson counts (`Continuous/{ListQ, ExpMeasure, Poisson*, Campbell}`, `Inference/{PoissonLikelihood, PoissonDist}`), and the rationals as an ordered ring in `Sg` (`Continuous/RationalSigned`).

### Library ergonomics (2026-12-23)

- [x] `lemOf` moved from `Analysis/CoinIntegral` to `QBS.Classical`, with no alias or re-export; 19 modules still import `CoinIntegral`, for `Daniell` or `DaniellB`.

### Documentation site (2026-12-23)

- [x] CI for `qbs`: DONE 2026-12-23. `.github/workflows/qbs.yml` runs `make doccheck` then the strict `make check`, green at `83e0a02` (369 files, 0 holes, 0 failures); the Pages build and deploy succeeded too.
- [x] Landing page for the GitHub Pages site: DONE (`src/QBS/Index.lagda.md`, rendered by `make html` with pandoc and `scripts/index.css` to `html/index.html`; its code blocks make Agda check the imports). Agda runs with `--html-highlight=auto`, since `code` would strip the page wrapper from ordinary modules.

### Independence, iid families and multidimensional probability (plan 05, 2026-11-05)

- [x] DONE: finite products (`Continuous/{FinProd, FinProdProb}`), independence, iid and exchangeable families (`Continuous/{Independence, IID, Exchangeable}`, `Inference/CondIID*`), estimator theorems and the weak law (`Inference/{IIDLaw, WeakLaw}`), random vectors, mean vectors and covariance matrices (`Continuous/RandomVector*`), Gaussian vectors N(0, Iₙ) and N(μ, AAᵀ) by construction (`Inference/{GaussVector, GaussVectorLaw, MultiSample}`). Plan 05.

### Signed layer, Gaussians and information (plan 03, 2026-11-03 to 2026-11-05)

- [x] Information quantities: DONE 2026-11-05 (`Continuous/{SignedVar, Entropy, KLDiv, InfoProduct}` with helpers `SignedSq`, `SignedVarAlg`, `SignedVarRing`, `XLog`, `InfoProductAux`; `Inference/GaussVar*`). Variance, entropy, KL divergence with Gibbs' inequality (`KL-nonneg`), additivity over products, N(μ, s²) with variance s². `SignedVarAlg` check cost 82 s → 9.6 s by solving ring identities over an abstract semiring (plan 03, "Information quantities"). See `docs/Interface.md`.
- [x] Signed layer: DONE 2026-11-04 (`Continuous/{SignedTest, SignedExpect, SignedInf, SignedTransport, SignedLimits, SignedFubini, SignedLog}` and helpers `InfAlg`, `Log*`). Signed tests `f⁺ − f⁻`, expectations `Ex`, values in `(−∞, ∞]` (`Sg∞`), transport along maps, limits, signed Fubini, logarithm as a signed value. Plan 03, "Signed layer".
- [x] Signed dominated convergence: DONE 2026-11-03 (`Continuous/{ConvEps, IntegrableFinite, MonusAlg, DominatedSigned}`). Plan 03, "Signed dominated convergence".
- [x] Dominated convergence and Fatou (both ways, tests on any space): DONE 2026-11-03 (`Analysis/LowerRealsInf`, `Continuous/{SupTest, Fatou, Dominated}`). Plan 03, "Dominated convergence".
- [x] Translation, products and the Gaussian N(μ, s²): DONE 2026-11-03 (`Continuous/{RealShift, Product, LebPlane}`, `Inference/GaussShift`; product measures with Fubini, Lebesgue measure on the plane). Plan 03, "Translation and products".
- [x] Tests from function properties and the real line: DONE 2026-11-03 (`Continuous/{MonoTest, LipTest, RealScale, UniquenessRQ, ChangeOfVariablesFn}`, `Inference/GaussScale`; monotone and Lipschitz functions are tests; N(0, s²)). Plan 03, "Tests from function properties".
- [x] Change of variables: DONE 2026-11-03 (`Continuous/{ChangeOfVariables, FTCDyadic}`, `Inference/ScaleDensity`; monotone change of variables with a derivative certificate, via uniqueness on dyadic intervals). Plan 03, "Change of variables".
- [x] Uniqueness of measures on the half-line: DONE 2026-11-03 (`Continuous/{DigitCode, UniquenessCantor, UniquenessWQ, LebesgueDyadic, LebesgueInterval, LebesgueScale, LebesgueShift}`, `Borel/Cells`). Route in `docs/UniquenessLit.md`.
- [x] Gaussian without π: DONE (`Analysis/Gauss*`, `Continuous/Gauss*`, `Inference/{HalfNormal, GaussReal, GaussAffine}`): moments through the Lipschitz tail FTC and the certificate calculus (`Analysis/Deriv*`), the standard Gaussian on `RQ = WQ +Q WQ`, mean 0 and variance 1.
- [x] Statistical models and estimators: DONE (`Inference/{Sampler, UniformSampler, Frequentist, UniformExperiment, Bayesian, CoinBias, BernoulliCompare}`, `Analysis/Estimator`): bias, variance, mean squared error, unbiased sample mean and variance, Bayesian updating, Bernoulli models; coin examples with a uniform prior (`Inference/Coin*`). Plan 03.
- [x] Negative reals as a signed layer on `[0,∞]`: DONE (`Analysis/{Signed, SignedOmega, SignedIntegral, Variance, BoundedRing}`, then the unbounded layer above). Dedekind reals are not done (see Open).

### Earlier items

- [x] s-finite measure monad for the continuous model: DONE 2026-10-30 (`Continuous/{SFinite*, SFiniteDecomp, SFiniteNorm, SFiniteStat}`; `continuousStat` fills the whole `StatisticalInterface`). A measure is `[α, m, w]` (probe, probability measure, `Meas` density). Hardest item of the first phase; the work log, hole map and literature notes are in the git history of this file (before 2026-11-05) and in `plans/`.
- [x] Unbounded integration: DONE (`Analysis/{Unbounded, Min, LowerRealsMin, UnboundedLowerReals}`; `FunInf h` says every dyadic truncation is a `Fun`).
- [x] Uniform CDF: DONE (`Continuous/UniformCDF`: `cdf : ∫ uniformSub (cdfTest t) ≈ t`), by first-bit decomposition of the fair coin (`Continuous/FirstBit`) and `Analysis/SelfSimilar`.
- [x] Riesz (probability case): DONE (`Analysis/Riesz`: `setFun`, `functional-setFun`, `setFun-functional`). Sub-probability measures: open, see "Small gaps".
- [x] Bayes' rule, discrete: DONE (`Example/Bayes`: `posterior`, `bayes`, normalised by an inverse of the evidence; generic in a `NormalizableSemiring`).
- [x] `Example/Probability`: DONE (`both-true`, `both-mass`; generic in a complete semiring with `half + half ≈ 1`, instantiated by `Additive lem₁`).
- [x] Hard conditioning: DONE, continuous at measure level (`Analysis/Restrict`: `restrictM`, `restrict-split`) and discrete (`Example/HardConditioning`: `condition`, `condition-split`).
- [x] Sub-probability monad for the continuous model: DONE (`Continuous/SubProb`: `ContinuousSub`, `scoreH`, `failPre`; `Continuous/SubModel`: `softUniform`).
- [x] Fair-coin measure on Cantor space: DONE (`Continuous/FairCoin`; evens/odds independence `Continuous/CoinIndep`; uniform distribution `Continuous/Uniform`, mean ½ in `UniformMean`). Pipeline in the README section "The fair-coin measure".
- [x] Additive real-valued normalisable semiring for the discrete model: DONE (`Analysis/CutSum`, `Model/AdditiveSemiring`, `Model/Instances`).
- [x] `bind` linear in the kernel argument: DONE (`sumK`, `sumK-point`, `bind-sumK` in `StatisticalInterface`; proved in `Model/StatInstance`).

## Compile time

The pathologies that once made single modules take 10 to 70 minutes are fixed, and the lessons are the durable part of this section. The numbers are from 2026-10-25 to 2026-10-30 (117 modules); the library now has 449.

**Library-wide flag.** `qbs.agda-lib` has `flags: --lossy-unification` (sound; unification of `f a₁…aₙ =?= f b₁…bₙ` tries the arguments first). It took `SFiniteStrong` from 193 s to 5 s, `JSum` 140 s → 4 s, and made `SFiniteStat` check. One fallout: `SFiniteStrong.strength-assoc` needed an explicit implicit argument.  The library now depends on it:
on 2026-11-06, a cold check without the flag stopped at the third module, `QBS.Limits`, with unsolved constraints
(metas that only the arguments-first rule solves); with it, the 68 modules under `SFiniteStat` and `JSum` check
cold in 55 s.

**Lessons** (each cost minutes to hours once):
- *Mixed spellings of one argument.* Records such as `OmegaSemiring`, `Measure`, `QBS` are huge. Comparing two spellings of one term (`DaniellB.lem lem₁ B` vs `lemOf lem₁`, `QBSCat (discreteSource ℓ)` vs a module alias `S`, `Functor.F₀ TF X` vs `TQ X`) makes Agda unfold both (70 min → 4 s in `Riesz`). Use one canonical name per argument, `INLINE` aliases, and `abstract` for witnesses and expensive definitions (`SFinite.TQ` randomness fields, `J`, `mapM`, `joinPre`).
- *`with` on large goals* (`CoinIntegral` once took over 10 minutes; `LowerInverse` 24 s → 3.5 s). Pass the `Σ` to a helper lemma that pattern-matches, or use `proj₁`/`proj₂`.
- *Implicit arguments left to unification* for rationals and signed values: give them explicitly. Fields written as `lemma _ f` unify metas against the unfolded field type (GBs of memory): write one bridge lemma per field at the unfolded form (`SFiniteStat`: 404 s → 126 s).
- *Local names for large terms* (`wmOf p`, `g (wmOf p)` in `SFinite.∫ᴹ-join`) took over five minutes; give each local a type signature or split into named lemmas. `scripts/longdecls.baseline` lists 38 known long declarations; `make longcheck` fails on any new one.
- *Ring identities over concrete cut semirings* are slow; solve them over an abstract semiring and relate by `refl` lemmas (`SignedVarAlg`: 82 s → 9.6 s).
- Wall time under load misleads: use user time and `+RTS -M2G`. Method for a slow module: truncate the file and time each prefix, replace a body by `?`, then compare the same statement at an opaque object vs the real one.

**Baseline (2026-10-25, cold `_build`, `make profile-tree`).** 117 modules, 998 s summed. The ten slowest were `SFiniteCommute` (never finished, now 16 s), `SFiniteMonad`, `SFiniteStrong`, `JParam`, `JSum`, `Continuous.ProbInstance`, `Model.StatInstance`, `Lebesgue`, `Tonelli`, `Model.ProbInstance`; everything else was under 25 s. Raw output is not committed; `profile/summary.md` has the table.

**Ideas not yet tried**, by expected payoff:
1. `Model.ProbInstance.discreteProb` (~22 s) and `StatInstance.discreteStat` (~30 s): the `commutativeMonad` field conversion. Find which two terms are compared (`-v tc.conv`, or normalise both types and diff), then INLINE the remaining private aliases, make `cartesianClosed S` opaque via `abstract`, or give the interface a `CC`-indexed `braided` argument.
2. `Analysis/Lebesgue` (`J-add` 17.5 s, `J-scale` 11.9 s): likely `Fun`/`FunInf` structure conversions, same cause.
3. The s-finite stack (`JParam`, `JSum`, `Tonelli`, `SFinite*`): one definition per module dominated in every module examined; split into named steps.
4. Tooling: user CPU time and the minimum of two runs in `scripts/profile-tree.py`; an `AGDA_RTS` variable in the `Makefile` for `-A`/`-M`; cache `_build` in CI; a CI step failing when a slow module exceeds a recorded budget.

**Measurement plan.** `make profile-tree` checks every module leaves-first with a 120 s limit (`profile/tree.tsv`, resumable; raise `LIMIT` to see dependents of a slow module). Work lowest-depth slow modules first with `make profile-QBS.<Module>` (one of `modules`, `definitions`, `internal` per run); confirm a cause per definition, apply one change at a time, and keep it only if the module gets 20 % faster and the full build does not regress.

## Literature for the s-finite monad (kept from the 2026-10-29 audit)

Vákár–Ong, *On S-Finite Measures and Kernels* (arXiv 1810.01837); Hirata–Minamide–Sato (ITP 2023) and Affeldt–Cohen–Saito (CPP 2023) are cited by title only and were not checked against our statements; Staton (ESOP 2017) for commutativity.
- Decomposition into scaled probabilities (`SFiniteDecomp.scaledLawsPre`): Vákár–Ong Thms 5(1) and 6(2); ours sums pieces of weight at most `n+1` over the level sets of the weight.
- Randomised representation `[α, m, w]`: Vákár–Ong §10–11; our `≈ᴹ` is the integral-level form of their Thm 20.
- Commutativity and Fubini: Vákár–Ong Thms 1 and 4 cite Staton; `SFiniteCommute` uses Tonelli termwise and `bind-sumK` is the series version.
- Normalisation (`SFiniteNorm`): no source treats it as a theorem; `normProb`, `normZero`, `normScale` follow by classical case analysis (`invDec`).
- Disintegration for quasi-Borel spaces is an open problem in the literature; nothing here needs it.
