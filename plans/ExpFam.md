# Plan 07: exponential families, information geometry, and PAIRS

Exponential families in the continuous model, the KL divergence inside them, and the statistical half of the PAIRS
theorem of Wehenkel, Kagan, Heinrich and Pollard (2026).  The half about embedders belongs in `agda-nn`, the library
split off from `agda-MLIR` on 2026-12-24.  [OtherLibrariesPlan.md](../OtherLibrariesPlan.md)
has the planned chain of libraries, `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`, and what moves where.

**Status (2026-12-25):** everything of this plan that belongs in `qbs` is done: items 56–62, 65, 66 and 79–82.  The density theorem of 66 (b)
no longer assumes polynomial approximation: `agda-reals` 712c155 has Bernstein's theorem ([request](request-agda-reals.md), implemented there), and the library `reals/` applies it.
Item 63 is done in `agda-reals`.  Item 64 and the PAIRS theorem are done in `agda-nn`.  Item numbers are fixed, since headers and other plans cite them.
Numbers 67–78 are plan 08's, so new items here start at 79.

| Item | What | Where | Needs | State |
|---|---|---|---|---|
| 56–60 | the families, conjugate updating, sufficiency | `qbs` | – | done |
| 61 | KL inside a family; A is convex | `qbs`, `Continuous/ExpFamilyKL` | 59 | done |
| 62 | the moment-matching member is the closest | `qbs`, `Continuous/ExpFamilyProj` | 61 | done |
| 63 | additive and continuous on a ball ⇒ linear (Cauchy's equation) | `agda-reals`, `Continuity/Additive` | – | done there (712c155), on a box |
| 64 | the pair condition makes the embedder affine | `agda-nn`, `UAT/Pairs/{Affine, Embedder}` | 63 | done (2026-12-25) |
| 65 | affine embedder ⇒ sufficient at every N | `qbs`, `Inference/PairsTheorem` | 60 | done |
| 66 (a) | KL from a sup-norm error | `qbs`, `Continuous/ExpSieve` | 61 | done |
| 66 (b), families | polynomial families on [0, 1], and 62 for them | `qbs`, `Continuous/ExpFamilyPoly` | 62, 66 (a) | done |
| 66 (b), density 1 | KL limits of members, assuming uniform polynomial approximation | `qbs`, `Continuous/ExpFamilyDense` | 66 (a) | done |
| 66 (b), density 2 | Bernstein: `PolyApprox f` for uniformly continuous f (Barron–Sheu without the rate) | `qbs`, `reals/QBS/Reals/ExpFamilyDensity` | 81 | done |
| 79 | the Gaussian family at every η | `qbs`, `Continuous/ExpFamilyGauss` | 59 | done |
| 80 | Exp(λ) at every real rate | `qbs`, `Continuous/ExpFamilyRate` | 59 | done |
| 81 | the signed values are an ordered Heyting field of `agda-reals` | `qbs`, `Continuous/SignedField` and others | – | done; the instance is `reals/QBS/Reals/SignedInstance` |
| 82 | when two samples have the same posterior under every prior | `qbs`, `Inference/PosteriorContrast` | 60 | done (2026-12-25) |

## The whole PAIRS theorem, in `agda-nn`

Done on 2026-12-25: `pairs-theorem` in `Stats.Pairs.Theorem`, in the library `stats/` of `agda-nn`.  *Sufficient at N* means that two data
sets of size N with equal sums of embeddings have the same normalised posterior under every prior (any s-finite measure on Θ).  If the
embeddings fill a box and t* is uniformly continuous in them, then sufficient at 2 gives sufficient at every N.
- Item 82, `Inference/PosteriorContrast` here, passes between posteriors and sums of t*: two samples have the same posterior under
  every prior exactly when ⟨η(θ₀) − η(θ₁), Σ t*⟩ agrees for all θ₀, θ₁, and the priors δ_θ₀ + δ_θ₁ already decide it.
- Item 64 is applied to ⟨η(θ₀) − η(θ₁), t*⟩ for one pair of parameters at a time.  So the family need not be minimal.  If it is, t* itself is affine
  in the embedding (`statistic-affine`), and item 65 applies as it stands.

**Embeddings that only contain a box: done on 2026-12-25** (`UAT.Pairs.Connected`, and `joined-pairs-theorem`, `connected-pairs-theorem`,
`box-data-pairs-theorem` in `Stats.Pairs.Theorem`).  The image needs only to contain a box, and t* to be continuous there, if any two data are
joined by chains of small steps in the embedding.  That holds if the data are a box of inputs on which the embedder is uniformly continuous.
`Stats.Pairs.Shear` is an example whose image is no box.

**Networks with general activations: done on 2026-12-25** (`UAT.Pairs.{Strict, Newton, Jacobian, Layers, Bias, Network}`, `Stats.Pairs.Network`,
`Stats.Pairs.Logistic`).  Nothing is specific to ReLU, and the network may have any widths and depth.  If the Jacobian at one interior input has a right
inverse, Newton's iteration shows that the image contains a box (`jacobian-pairs`).  Two conditions on the weights are enough for that:
- every weight matrix has a right inverse and the derivative of the activation vanishes nowhere, as for the logistic function; any biases
  (`regular-pairs`, `logistic-pairs`);
- the product of the weights has a right inverse and the activation is differentiable and not a polynomial; suitable biases (`nonpoly-pairs`).

Some condition on the weights is needed: with weights 0 a network is constant, whatever its activation.  It also forces every layer to be at least as wide as the
embedding.  That generic or trained weights satisfy it is not shown.

**Activations that are only continuous, such as ReLU: done on 2026-12-25** (`UAT.Pairs.Onto`, `continuous-pairs` in `Stats.Pairs.Network`, `Stats.Pairs.ReLU`).
The activation is uniformly continuous on every interval and not constant, every weight matrix has a right inverse, and the theorem chooses the biases.
It maps small intervals onto intervals, by an exact intermediate value theorem from excluded middle, and that replaces the slope, one layer at a time.

### What is left of the paper

The paper's own statements were read partly through a summary (its formal assumptions and Appendix A), so check them against the text before formalising more.

| Part of the paper | State |
|---|---|
| Theorem 1: sufficient at 2 ⇒ t* affine in the embedding ⇒ sufficient at every N | done, for exponential families; *sufficient* means equal posteriors under every prior |
| (A3), the image has interior | done for networks, under conditions on the weights |
| connected data (step 3(d)) | a hypothesis; holds if the data are a box of inputs |
| (A1), the embedders include every continuous map | no class of finite networks has this; replaced by approximation, (a) below |
| one fixed prior with full support | open: the contrasts then agree up to a null set |
| (A2), (A4): a global optimum of the loss gives the true posterior | open; needs the equality case of Gibbs' inequality and a model of the loss |
| Corollary 3: sizes 1 and M in place of 1 and 2 | open, short: fix M − 2 elements |
| Corollary 2, "only if" (Koopman–Pitman–Darmois) | out of reach, see below |
| Remark 4, approximate sufficiency | open, (b) below |
| nuisance parameters integrated out, or profiled | done for two data sets in `qbs`, "Nuisance parameters" below; the form for pooled embedders is next |

**(a) Large networks are nearly sufficient: done in `agda-nn` (d8bff17), 2026-12-25.**  For every activation that is uniformly continuous on every interval and no
polynomial, every hidden depth ≥ 1 and every ε, one network with as many outputs as t* has coordinates has its pooled sum within N ε of that of t*, for every N.
If η is bounded by H in ℓ¹, its posterior is within KL 2 N H ε of the true one, both ways (`Stats.Pairs.Universal`; `ExpSieve`, 66 (a), has the step to KL).
Exact sufficiency cannot be had this way: it would make t* affine in the embedding, so for ReLU piecewise linear, and x² is not.

**Pooling in any commutative monoid: done in `agda-nn` (`UAT.Exchange`), 2026-12-26.**  Sufficiency on pairs gives every N if sets with equal pools are linked by exchanges of
two elements.  That holds if the embeddings form a submonoid, for every maximum, for products of such pools, and for sums if the embeddings cover a box and the data are
joined to it.  Next there: the character theorem (for independent data the likelihood ratios are characters of the monoid), and that a mean pool cannot learn a maximum.

**Nuisance parameters: done in `qbs`**, 2026-12-26, next section.

**After that: (b) nearly sufficient at 2 ⇒ nearly sufficient at N.**  Needs a stability version of Cauchy's equation on a box (Hyers–Ulam), for `agda-reals`.

**To move here:** `Stats.Complete` in `agda-nn` proves that the signed values are Cauchy complete (`signed-complete`), from suprema of increasing cuts.  It is about
`qbs` only and belongs in `reals/QBS/Reals/`, beside `SignedInstance`.

Not planned: that a member with prescribed moments exists, which `kl-dense-moments` leaves as a hypothesis ;
and the Barron–Sheu rate (below).

## Nuisance parameters: marginal posteriors and profile likelihood ratios

Two data sets have likelihoods ℓ(θ, ψ) and ℓ′(θ, ψ), with ψ a nuisance.  The PAIRS theorems hold for any parameter space, so also for pairs (θ, ψ); this section is about θ alone.
Done on 2026-12-26: the statements are types in `Inference/NuisanceStatements`, the proofs are in `Inference/Nuisance`, `NuisanceProfile` (with `NuisanceProfileAlg`),
`NuisanceExpFamily` (an exponential family on Θ × Ψ, samples with equal sums) and `NuisanceExample`.

| Statement | Content |
|---|---|
| `JointMarginal`, `JointMarginalLik` | ℓ = c ℓ′ gives the same marginal posterior of θ under every joint prior, and proportional marginal likelihoods |
| `MarginalDensity` | the marginal posterior under π ⋉ ρ is ∫ℓ(θ, ψ) dρ(θ)(ψ) · π |
| `ProfileExists`, `JointProfile`, `ProfileNormalised` | sup_ψ ℓ(θ, ψ) exists; ℓ = c ℓ′ gives the same profile likelihood ratios, also after dividing by the supremum over θ |
| `PosteriorRatio` | equal marginal posteriors under two-point priors on θ give equal marginal likelihood ratios |
| `MarginalProfile` | equal marginal likelihood ratios for the data repeated m times, for infinitely many m and one nuisance prior, give equal profile likelihood ratios |
| `ApproxMarginal`, `ApproxProfile` | likelihoods within a factor K give ratios within K², marginal and profile |

**`MarginalProfile`** needs no limit of integrals.  If ℓ(θ, ·) > q on a set of positive mass u, then u qᵐ ≤ ∫ℓᵐ dρ ≤ mass · (sup ℓ)ᵐ, and a strict inequality between
the products of profiles would grow geometrically in m.  Hypotheses: the nuisance prior is finite, and every value of ℓ(θ, ·) is nearly reached on a set of
positive mass (`Charged`), as for a prior of full support and a likelihood continuous in ψ (proved only for priors with atoms, `atom-charged`, `dominated-charged`).
The likelihoods may be unbounded.  The converse fails (`converse-fails`).

**Next, in `agda-nn`** (needs a new pin of `qbs`): for a pool in any commutative monoid, sufficiency for the marginal posterior at every N gives sufficiency for the profile
likelihood ratio at every N, since equal pools stay equal when both data sets are repeated; and large networks give nearly the right profile likelihood ratio (log within 2 N H ε).

## The other items

- **81 The signed values as a field of `agda-reals`.**  `Data.Real.Abstract` there is about ordinary setoids at any
  universe level, imports only the standard library, and mentions no ℚ.  So `Sg` can be made an instance directly, with
  no map to Bishop's reals and no conversion between ℚ and ℚᵘ.
  Done on 2026-12-25: every field of the structures, from `lem₁` and with no other library, in `Continuous/SignedOrderTotal`,
  `SignedLattice` and `SignedField`; the records are filled in `reals/QBS/Reals/SignedInstance`, outside `src/`, so that `qbs`
  itself does not depend on `agda-reals`.  `IsCauchyComplete` is separate: it is proved in `agda-nn` (`Stats.Complete`), and is to move to `reals/`.

## PAIRS: what goes where

The paper shows that an embedder trained on sets of size 1 and 2 gives a sufficient mean pool at every size.  In its
proof, sufficiency at N = 1 gives t* = g ∘ t_ω; sufficiency at N = 2 gives the **pair condition**, that
g(y₁) + g(y₂) depends only on y₁ + y₂; Cauchy's functional equation then makes g affine.

**The rule.**  A lemma goes to the lowest library that can state it: real analysis to `agda-reals`, networks and
embedders to `agda-nn`, probability and statistics to `qbs`.  `agda-nn` will be able to use `qbs`, so the whole theorem
can be stated there; `qbs` never uses `agda-nn`.

| Step of PAIRS | Mathematics | Home | Item |
|---|---|---|---|
| sufficient at N = 1 ⇒ t* = g ∘ t_ω | conditional laws | `qbs` | not needed: it follows from N = 2 |
| sufficient at N = 2 ⇒ the pair condition, for each η(θ₀) − η(θ₁) | posteriors under every prior | `qbs` | 82 |
| additive and continuous on a ball ⇒ linear | real analysis | `agda-reals` | 63 |
| the pair condition ⇒ t* = A t_ω + b on a box | embedders | `agda-nn` | 64 |
| the same for the compiled networks | network programs | `agda-MLIR`, as `UAT.Link.Set` | after 64 |
| t* = A t_ω + b ⇒ equal posteriors at every N | statistics | `qbs` | 65 |
| exponential families, KL, moment matching, Barron–Sheu | statistics | `qbs` | 56–62, 66, 79, 80 |
| the whole theorem, 64 with 65 | both | `agda-nn`, in the library `stats/` | done |

Item 63 is in `agda-reals`; 64 is in `agda-nn`.  They fit there because uniform continuity
on boxes with a modulus (`UAT.Base`), Archimedean fields and the networks (`UAT.Net.Deep`, `UAT.Net.Set`) exist there,
and `qbs` has no notion of a continuous function on its signed values.

- The statement to prove.  Let 𝒳 be a box, t_ω uniformly continuous on it, and t* = g ∘ t_ω with g uniformly continuous
  on the image.  Suppose the image contains a ball, and the pair condition holds.  Then t* = A t_ω + b on 𝒳.
- The route.  On the ball, g(c + ·) − g(c) is additive, so it is linear over ℚ, and linear by continuity.  If y, y′ in
  the image are closer than the radius, then y − y′ = c₂ − c₁ for points of the ball, and the pair condition gives
  g(y) − g(y′) = A(y − y′).  So t* − A t_ω is constant along a chain of small steps in 𝒳, as in `bounded` of
  `UAT.Poly.Bernstein`.
- Sets of size 1 and M instead of 1 and 2 (Corollary 3) reduce to the pair condition by fixing M − 2 elements.

**What must be assumed.**  An earlier version of this plan claimed that the pair condition alone gives every N, by
algebra.  That is false, since it only constrains g on the image of t_ω.  With 𝒳 = {0, 1, 3}, t_ω = id and t* = 0, 0, 1,
the sums are determined at N = 1, 2 but not at N = 3 (0 + 0 + 3 = 1 + 1 + 1).  An image with interior is not enough
either: with 𝒳 = [0, 1] ∪ {10}, t*(x) = x on [0, 1] and t*(10) = 11, the pair condition holds but N = 10 fails (nine 0s
and a 10, against ten 1s).  𝒳 must be connected.  The paper uses this in step 3(d) without listing it among its
assumptions (v2, Appendix A); a box is connected, so 64 is safe.

**What `agda-nn` already has** (`UAT.Link.*` is in `agda-MLIR`), and how it bears on this plan:

| Theorem there | Says | Bearing |
|---|---|---|
| `UAT.Set.relu-deep-sets`, `UAT.SetD.relu-deep-setsᵈ` | deep sets ρ(Σᵢ φ(xᵢ)) approximate every uniformly continuous symmetric function of N points in a box | for each fixed N, with a latent dimension that grows with N; PAIRS is the case where one finite-dimensional φ is exact for every N |
| `UAT.Link.Set` | the same for the compiled networks | 64 can be stated for them |
| `UAT.ReLU.Box.relu-uat-box-log` | ReLU networks approximate uniformly continuous scalar functions on a box | an approximate form of the paper's assumption (A1) |
| `UAT.Poly.Bernstein.bernstein` | polynomials are uniformly dense on [0, 1]ᵈ | the approximation half of 66 (b); now also in `agda-reals`, with coefficients, and used from there ([how](../OtherLibrariesPlan.md#from-bernsteins-theorem-to-the-density-theorem)) |

**Should any of it move to `qbs`?**  No.  The candidates are all analysis over an ordered field, so they belong lower
down, in `agda-reals`, where both `agda-nn` and (through 81) `qbs` can use them:

- `UAT.Poly.Bernstein`, `UAT.PL.*` and the box continuity of `UAT.Base`, as `UPSTREAM.md` there already proposes;
- the staged `Upstream.*` lemmas (mean-value inequality, antiderivative, Riemann sums, finite sums and products).
  `qbs` has its own derivative certificates and FTC on cuts, and does not need them.

The rest of `UAT.*`, except `UAT.Link.*`, is the core of `agda-nn`.
What `qbs` should supply in the other direction, later: the laws of the samplers in `NN.Random` (uniform, Bernoulli,
normal), and cross-entropy as a negative log-likelihood.  Both would be statements here about ideal samplers and
densities, not moved code.

## Out of reach

- **Sufficiency in the frequentist sense, and the full Fisher–Neyman theorem.**  Both need conditional laws given a
  statistic (disintegration).  Sufficiency here is Bayesian: equal statistics give equal posteriors, for every prior.
  For the same reason, the step from "sufficient at N = 2" to the pair condition is not formalised.
- **Corollary 2 of the paper** (Koopman–Pitman–Darmois).  Needs smooth densities and derivatives in x.
- **∇A(η) = E_η[T], and strict convexity of A.**  `SignedLimits.deriv-Ex` differentiates under the integral, along steps
  ½ⁿ and with a dominating function; the domination for a general family is missing.  Strictness also needs the
  equality case of Gibbs' inequality.
- **Existence of the moment-matching member.**  Needs compactness or lower semicontinuity of KL.
- **The Barron–Sheu rate**, KL error O(k^{−2r}) for log-densities in the Sobolev space Hʳ.  The theorem would belong
  here, but it needs Sobolev spaces and Jackson-type bounds, which none of the libraries has; the bounds would go to
  `agda-reals`.  Item 66 is the version without a rate.
- **N-draw results for statistics that can be infinite.**  e^{a+b} ≈ e^{a} e^{b} fails when a negative part is ∞, so
  they assume `FinTs T`.
- **The posterior of 60 as a conditional of the joint law.**  60 proves the density form of Bayes' rule.  A family as a
  kernel Θ ⇒ T X can now be built with `KernelScale._⊙_` (plan 08), but conditioning on the data needs disintegration.

## Done: items 56–62, 65, 66, 79, 80, 81 (56–60 on 2026-11-06; 65, 80, 81 and density part 2 of 66 (b) on 2026-12-25; the rest on 2026-12-24)

| Item | Module | Result |
|---|---|---|
| 56 | `Analysis/ExpFamAlg` | sums of statistics, the update (χ, ν) ↦ (χ + Σᵢ Tᵢ, ν + N) and its composition, in any commutative ring |
| 57 | `Inference/ExpFamily` | discrete families ∏ⱼ θⱼ^{Tⱼ(x)}: conjugate updating and Bayesian sufficiency, also normalised; Bernoulli |
| 58 | `Continuous/ExpWeight` | e^{s} for signed s: e^{s+t} ≈ e^{s} e^{t}, log e^{s} ≃ s, positive and finite |
| 59 | `Continuous/ExpFamily` | Z(η), P_η, A(η); N draws form the family with Σᵢ T and partition Z(η)ᴺ; Exp(λ), the Gaussian at η = 0 |
| 60 | `Continuous/ExpFamilyPost` | conjugate updating and Bayesian sufficiency for continuous parameters, also normalised |
| 61 | `Continuous/ExpFamilyKL` | KL(P_{η₁} ‖ P_{η₂}) = A₂ − A₁ − ⟨η₂ − η₁, E_{η₁}[T]⟩; A₁ + ⟨η₂ − η₁, E_{η₁}[T]⟩ ≤ A₂ |
| 62 | `Continuous/ExpFamilyProj` | D(P ‖ P_η) = D(P ‖ P*) + D(P* ‖ P_η) when E_{P*}[T] = E_P[T], so P* is the closest member |
| 65 | `Inference/PairsTheorem` | t* = A t_ω + b at every point (a hypothesis) ⇒ equal Σᵢ t_ω(xᵢ) give equal posteriors, also normalised, at every N |
| 66 (a) | `Continuous/ExpSieve` | KL ≤ ε for normalised densities e^{f}, e^{g} with f − g ≤ ε; \|log Z_f − log Z_g\| ≤ ε; KL ≤ 2ε before normalisation |
| 66 (b) | `Continuous/ExpFamilyBdd`, `ExpFamilyPoly` | every η has a member when the statistics are bounded; x, …, x^k against the uniform law, its moments 1/(j+2), and 62 with no side conditions |
| 66 (b) | `Continuous/ExpFamilyDense` | \|f − p\| ≤ ε gives KL(q·h ‖ P_η) ≤ 2ε; KL limits of members, assuming `PolyApprox f` |
| 79 | `Continuous/ExpFamilyGauss`, `ExpFamilyGaussKL`, `Inference/GaussExpFamily` | at every η: Z(η) = e^{η²/2} Z(0), P_η = N(η, 1), E_η[x] = η, KL(P_{η₁} ‖ P_{η₂}) = (η₂ − η₁)²/2 |
| 66 (b) | `reals/QBS/Reals/ExpFamilyDensity`, `Weierstrass`, `DyadicWeierstrass`, `Continuous/UnitPoint`, `UniformTest` | `PolyApprox f` for uniformly continuous f, so for every m some member has KL(e^{f}·U ‖ P_η) ≤ ½ᵐ |
| 81, `reals/QBS/Reals/SignedInstance` and | `Continuous/SignedOrderTotal`, `SignedLattice`, `SignedField`, `Analysis/StrictFromTotal` | `Sg` has a total order, a strict order as in a Heyting field, maxima and minima, inverses, and the Archimedean property |
| 80 | `Continuous/ExpFamilyRate` | for every cut 0 < λ < ∞: Z(−λ) = 1/λ, and P_{−λ} has density λ e^{−λx} |

Helpers: `ExpWeightAlg`, `ExpFamilyAlg`, `ExpFamilyAux`, `ExpFamilyPostAlg`, `ExpFamilyPostAux`,
`ProdReweight`, `ExpFamilyKLAlg`, `ExpFamilyProjAux`, `ExpSieveAlg`, `ExpFamilyDenseAlg`, `ExpFamilyGaussAlg`, `ExpFamilyGaussTr`, `PairsTheoremAlg`.  Each module checked in 14 s or less with
dependencies built, except those of 79 (up to about 30 s).  The full log of the round is in the
history of this file (commit `29c73c6`).

## Conventions

- Parameters are vectors over the signed values (`SgLinAlg.Vec`), statistics are families `Fin k → SgT X`.
- Normalisation is by a value n with Z · n ≈ 1, never by division.
- Prove algebraic identities over an abstract commutative ring, then connect them to the cuts by bridge lemmas.
  Unfolding cut operations in goal types is what makes modules slow.
- Do not hide a key identity in a module hypothesis: the first version of 60 did, and had to be redone.

## References

- A. Wehenkel, M. Kagan, L. Heinrich, C. Pollard (2026), *It Just Takes Two: Scaling Amortized Inference to Large Sets*,
  arXiv:2605.07972 (read here in v2).
- A. R. Barron, C.-H. Sheu (1991), *Approximation of Density Functions by Sequences of Exponential Families*, Ann.
  Statist. 19(3), 1347–1369, doi:10.1214/aos/1176348252.
