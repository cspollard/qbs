# Plan 07: exponential families, information geometry, and PAIRS

Exponential families in the continuous model, the KL divergence inside them, and the statistical half of the PAIRS
theorem of Wehenkel, Kagan, Heinrich and Pollard (2026).  The half about embedders belongs in `agda-nn`, the library
split off from `agda-MLIR` on 2026-12-24.  [OtherLibrariesPlan.md](../OtherLibrariesPlan.md)
has the planned chain of libraries, `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`, and what moves where.

**Status (2026-12-26):** every numbered item of this plan that belongs in `qbs` is done: 56–62, 65, 66 and 79–82.  So are nuisance parameters and what a head learns (sections below);
Of "How large must the embedding be?", items 83–86 are done, so are 87 (the grid) and the worst-case bound of 96 (histograms), on 2026-12-27; 88 and 89 are planned.  `Inference/HeadsFunction` is planned.  The density theorem of 66 (b)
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

Checked against the Agda on 2026-12-26.  "Done" names the theorem; modules `Stats.*` and `UAT.*` are in `agda-nn`, the others here.

| Part of the paper | State |
|---|---|
| Theorem 1: sufficient at 2 ⇒ sufficient at every N | done, for independent data from an exponential family, with no nuisance integrated out (`pairs-theorem`, `joined-pairs-theorem`); *sufficient* means equal posteriors under every prior.  Weaker hypotheses: items 90 and 92 below, both done; with a nuisance integrated out: 91, done; profiled out: 93; for other pools: 94 |
| Theorem 1, t* affine in the embedding | done if the differences η(θ₀) − η(θ₁) separate vectors (`joined-statistic-affine`).  For networks too: every network with a `PairsBox` meets the hypotheses (`network-regular` in `Stats.Pairs.NetworkCorollaries`) |
| the same with no exponential family, for independent data with positive likelihoods and any pool | done, if equal pools are linked by exchanges (`Stats.Join`) |
| (A3), the image has interior | done for networks, under conditions on the weights, which need at most as many outputs as inputs; otherwise item 92 |
| connected data (step 3(d)) | a hypothesis; holds if the data are a box of inputs |
| (A1), the embedders include every continuous map | no class of finite networks has this; replaced by approximation, (a) below |
| one fixed prior | done: sufficient at N under one proper prior is sufficient at N under every prior (`one-prior`, `one-size-one-prior` in `Stats.Pairs.Corollaries`).  The general step: equal posteriors under one prior that sees every point (`Seen`) give equal likelihood ratios (`full-head` in `Inference/HeadsPrior`), used in `Stats.Join`.  `Seen` holds for priors with an atom at every point, and in exponential families for priors that charge every neighbourhood (`charges-seen`).  Open: that a named continuous prior, such as a Gaussian, does |
| (A2), (A4): a global optimum of the loss gives the true posterior | open; needs the equality case of Gibbs' inequality and a model of the loss |
| Corollary 3: sizes 1 and M in place of 1 and 2 | done: one size M ≥ 2 is enough, and size 1 is not needed (`smaller-size`, `one-size` in `Stats.Pairs.Corollaries`).  In general form it is `one-size` (`UAT.Exchange.SizeCriterion`): where common data can be removed, size M gives every smaller size |
| Corollary 3: two optimal embedders are in one affine class | done for a minimal family: t* is affine in each, and the first embedder is affine in the second if its matrix has a left inverse (`same-class`), so only if it has at most as many outputs as t* |
| Corollary 2, "only if" (Koopman–Pitman–Darmois) | out of reach, see below |
| Remark 4, approximate sufficiency | open, (b) below |
| nuisance parameters integrated out, or profiled | done: for two data sets (`Nuisance*`), for updatable embeddings such as pools (`Heads`), and from one training size of the joint posterior (`Stats.Join`).  From one size M ≥ 2m of the marginal posterior of θ alone: done, item 91.  To do: the same for the profile likelihood ratio, item 93 |

**(a) Large networks are nearly sufficient: done in `agda-nn` (d8bff17), 2026-12-25.**  For every activation that is uniformly continuous on every interval and no
polynomial, every hidden depth ≥ 1 and every ε, one network with as many outputs as t* has coordinates has its pooled sum within N ε of that of t*, for every N.
If η is bounded by H in ℓ¹, its posterior is within KL 2 N H ε of the true one, both ways (`Stats.Pairs.Universal`; `ExpSieve`, 66 (a), has the step to KL).
Exact sufficiency cannot be had this way: it would make t* affine in the embedding, so for ReLU piecewise linear, and x² is not.

**Pooling in any commutative monoid: done in `agda-nn` (`UAT.Exchange`), 2026-12-26.**  Sufficiency on pairs gives every N if sets with equal pools are linked by exchanges of
two elements.  That holds if the embeddings form a submonoid, for every maximum, for products of such pools, and for sums if the embeddings cover a box and the data are
joined to it.  Next there: such pools with a nuisance (item 94), and which monoids can occur (item 95).

**Nuisance parameters: done in `qbs`**, 2026-12-26, next section.

**The PAIRS theorem in more generality** (planned 2026-12-26, all in `agda-nn`; details of 91 and 93–95 in its `UAT.md`, "Next steps", 0 (f) and (h)–(j)).

| Item | Theorem | State |
|---|---|---|
| 90 | *No continuity.*  Sufficient at 2 ⇒ sufficient at every N, from a box in the embeddings and joined data only (`box-sufficient`).  Before, `ContinuousOn` asked t_ω to determine every coordinate of t*, also one the likelihood does not depend on, so families that are not minimal were covered only in part.  The affine form keeps the hypothesis | done, 2026-12-26, on the branch `dev/pairs-weaker`: `UAT.Pairs.Sizes`, `Stats.Pairs.Theorem` and the corollaries; `Stats.Pairs.Unseen` is a family that the version with continuity excluded |
| 91 | *A nuisance integrated out.*  The same for every posterior with a minimal sufficient sum, so for the marginal posterior of θ.  `Stats.Pairs.Theorem` has independent data and no nuisance; `Stats.Join` needs the joint posterior | done (2026-12-26, `Stats.Pairs.Marginal`): the statistic need be minimal for the marginal posterior only at the one size M ≥ 2m, and then the embedder is sufficient for (θ, ψ) at every size.  Minimality is proved for a Gaussian mean, for every prior on the variance that does not fix it and has a finite moment (`gauss-minimal` in `Stats.Pairs.GaussNuisance`; by Chebyshev's inequality for integrals, so no Gamma integral is needed) |
| 92 | *More outputs than the data have dimensions.*  If the sums of m embeddings contain a box, sufficiency at 2m gives every N.  For l outputs and data of dimension p this needs l ≤ m p, for a smooth or ReLU embedder.  So it says how large the training sets must be: for a Gaussian in the plane with unknown mean and covariance l = 5, p = 2, m = 3, sets of 6 | done, 2026-12-26, on the branch `dev/pairs-weaker`, from one size M ≥ 2m: `UAT.Pairs.Tuples`, `UAT.Pairs.Fold` and `Stats.Pairs.Tuples`, for networks too if their Jacobians at m inputs, side by side, have a right inverse; `Stats.Pairs.Parabola` is x ↦ (x, x²) with m = 2.  Open: the Gaussian in the plane, and weights that give such an inverse |
| 93 | *A nuisance profiled out.*  The same for the profile likelihood ratio of θ, sup_ψ ℓ(θ, ψ) / sup_θ′,ψ ℓ(θ′, ψ), if a pooled statistic is minimal sufficient for it: then sufficient at 2 (or at 2m, by 92) for the profile gives every N.  Another way to the profile is through 91: sufficient for the marginal posterior at every N gives the profile at every N (`marginal-profile`) | done (2026-12-26, `Stats.Pairs.Profile`: `profile-sums`, `profile-joint`), with minimality at the one size M ≥ 2m as a hypothesis; the example below shows that it can hold (`Stats.Pairs.GaussProfile`: `gauss-profile-minimal`) |
| 94 | *Any commutative monoid, with a nuisance.*  91 and 93 for an embedder pooled in any commutative monoid M: the box is replaced by "equal pools are linked by exchanges of at most d data", and sufficient at sizes up to d for the marginal posterior or the profile of θ gives every size.  If they are linked only once common data are added, the statistic must have values in a cancellative monoid.  Covers maxima, products of pools such as a sum beside a maximum, and finite monoids | done (2026-12-26): `UAT.Exchange.Minimal` for any relation between data sets, `Stats.NuisanceHead` for the marginal posterior and the profile, and `Stats.MaxExample`, where the pool is the maximum and all the hypotheses hold |
| 95 | *Which monoids can occur.*  For independent data with positive densities, embeddings that form a submonoid, and an embedder sufficient at sizes ≤ 2, the likelihood ratios of one datum are p(x ∣ θ) / p(x ∣ θ₀) = C(θ, θ₀) χ(t(x)), with χ a homomorphism from M to ([0, ∞), ×), a *character*.  So sums give exponential families (if χ is continuous), and finite groups give nothing.  Also: a mean pool cannot learn a maximum, however wide the network | by hand; `affine-statistic` in `UAT.Exchange` is the main step |

Order: 90, 92, 91, 93, 94, 95.  Item 92 comes before 91 and 93 because their natural example needs it.

**The example for 91 and 93: a Gaussian mean with the variance as the nuisance.**  The statistic is (x, x²).  Its image is a curve, which contains no box, but the
sums of two contain one, so m = 2 and training sets of size 4 are enough by item 92.  Let S(θ) = Σ(xₙ − θ)², a quadratic in θ whose leading coefficient is N.
- *Integrated out (91, proved).*  The marginal likelihood is G(S(θ)), with G(s) = ∫ e^{−τs − Nb} dρ and τ = 1/(2σ²).  G falls strictly, and by Chebyshev's inequality G(u + δ)/G(u) is not constant in u
  unless τ is.  So proportional marginal likelihoods give equal quadratics, hence equal Σx and Σx².
- *Profiled out (93, proved another way in `Stats.Pairs.GaussProfile`: with b = −½ log τ, scaling is a shift, so no profile is infinite).*  By hand:  With all variances allowed the profile likelihood is proportional to S(θ)^−(N/2).  Equal ratios give proportional quadratics, so equal ones.
  The profile is infinite at θ if all data are equal to θ, which the statement has to allow for.

Without a minimal sufficient statistic for θ alone, sufficiency for θ on small sets need not extend.  Then train on the posterior of (θ, ψ): that gives every marginal and every profile (`Stats.Join`).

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

For a pool in any commutative monoid, what sufficiency for the marginal posterior gives is in the next section.
**Open, in `agda-nn`:** large networks give nearly the right profile likelihood ratio (log within 2 N H ε); and the PAIRS theorem for the marginal posterior and the profile of θ alone,
items 91, 93 and 94 above.

## What the head learns, and how many events are enough

Done on 2026-12-26.  An embedder pools a data set in a commutative monoid, and a head is trained on the pool.  Two questions: what is the pool sufficient for, given
what the head learns; and which training sizes give every size.  The statements are types in `Inference/HeadsStatements` here (proofs in `Heads`, `HeadsPeak`,
`HeadsPeakAlg`, `HeadsPeakCopies`, `HeadsPrior`, `HeadsReduce`) and in `UAT.Exchange.SizeStatements` in `agda-nn` (proofs in `SizeCriterion`, `SizeExamples`, `SizeFinite`).

**What the head learns.**  "Sufficient" below means that equal pools give proportional likelihoods in all parameters (θ, ψ).  That is Bayesian sufficiency for every prior, and
the Fisher–Neyman condition (`Factorises`).  Here ψ is the nuisance.

| The head gives exactly | The pool is sufficient for | Statement |
|---|---|---|
| the posterior of all parameters, one prior, size n | all parameters, at size n | `FullHead` |
| the posterior of θ, one prior, all sizes ≥ N₀ | all parameters, between joined points, at every size | `PosteriorHead` |
| the profile likelihood ratio of θ, all sizes ≥ N₀ | the same | `ProfileHead` |
| any sublinear functional of ℓ(θ, ·) for each θ, all sizes ≥ N₀ | the same | `HeadLinked` |
| any of these, if all points are joined | every prior, every profile, Fisher–Neyman | `AllHeads` |

- *Joined* points: (θ₀, ψ₀) and (θ₁, ψ₁) are linked if some data set Z has a well-separated maximum in ψ at ψ₀ for θ₀ and at ψ₁ for θ₁; joined is a chain of links.
  Between points that are not joined, information about ψ alone can be lost.
- *Why* (`PeakRatio`): X and Y with equal pools still have equal pools after adding m copies of Z.  Where L_Z(θ, ·) ≤ r the integrand is at most (r/s)ᵐ relative to the peak, so
  the reduced likelihood of X with Zᵐ, divided by that of Zᵐ, tends to L_X(θ, ψ₀).  Only sublinearity is used, so the integral over ψ and the supremum have one proof.
- *Any updatable embedding* will do: the relation "equal size and equal embeddings" must survive adding the same data to both.  Pools in commutative monoids have this (`MonoidPool`).
- At one size n, a head for θ alone does not give sufficiency for all parameters.
- *Example* (`HeadsExample`): one bit per datum, with a likelihood that depends on θ and ψ through whether each is ≥ 1; the embedding is the size and the number of ones, both
  priors are δ₀ + δ₁.  It meets every hypothesis of `PosteriorHead` and `AllHeads`, and the nuisance matters.  There is no example yet for `ProfileHead`.
- *Open: a head for θ alone, exact at one size N only.*  `HeadLinked` uses arbitrarily many copies of Z, so it needs all sizes ≥ N₀.  With only m copies the ratios should agree up to an
  error that falls geometrically in m; that needs explicit rates in `HeadsPeakCopies.Bounds`.
- Sufficiency is a property of the embedding.  Credible sets from the head need not have frequentist coverage.

**How many events are enough.**  Train on sets of size at most N.  An *exchange* replaces at most N data by as many others with the same pool.

| Setting | N is enough for every size if | Statement |
|---|---|---|
| any posterior that respects adding data | and only if equal pools are linked by exchanges | `LinkedEnough`, `Criterion` |
| common data can be removed: independent data | and only if they are linked once common data are added | `StablyLinkedEnough`, `Criterion` |
| also k copies agree ⇒ one copy agrees: positive likelihoods | and only if some k copies of both are linked so | `RootLinkedEnough`, `Criterion` |
| pool determines the embeddings up to order, such as one-hot embeddings | N = 1 | `SizeOne` |
| the embeddings form a submonoid, or cover a box to which the data are joined, or the pool is a maximum | N = 2 | done, `UAT.Exchange` |
| finitely many kinds of data, any commutative monoid | some N | `FiniteData` |
| three kinds of data, embeddings 0, 1, N + 1, summed | N is not enough, N + 1 is needed | `NoUniversalSize` |
| infinitely many kinds of data | possibly no N: embeddings 0 and n! | `NoSize` |

- "Only if" is over all posteriors of that kind: when it fails, some relation with these properties is sufficient up to N and not beyond.
- For independent data, training at the single size N is as good as training at all sizes ≤ N (`OneSize`).
- *With a nuisance.*  The posterior of all of (θ, ψ) respects adding data, so the table applies.  The posterior of θ alone need not.  It does if a pooled statistic is minimal
  sufficient for it (`MinimalCongruent`).  Otherwise train the head on (θ, ψ).  If all points are joined this asks nothing extra of the embedding, by `AllHeads`.
- For finitely many kinds of data the smallest N is the largest degree in a minimal Markov basis (Diaconis and Sturmfels, 1998) for sums in ℤᵏ; `FiniteData` is a graded form of
  Rédei's theorem.  Its proof needs only Dickson's lemma and a lexicographic order.

**The two halves together: done in `agda-nn`, 2026-12-26** (`Stats.Join`, statements in `Stats.JoinStatements`).  If the posterior of (θ, ψ) is exact at the single size N, for one prior that sees
every point, and equal pools are linked by exchanges of at most N data, then the embedding is sufficient in every sense at every size, for a pool in any commutative monoid.
For one model, exact at N is the same as "exchanges of at most N data with equal pools do not change the likelihood ratios", so N is enough for it if that implies the same for every change that keeps size and pool.
`Stats.JoinExample`: no N serves all embeddings.  Everything here is for exact heads; for heads that are nearly exact see (a) and (b) above.

## How large must the embedding be?

Planned on 2026-12-26; "Order of work" below has the state of each step.  The question: given a tolerance, how many outputs k must the embedder have, and how large must the networks be, for the posterior or the
profile likelihood ratio to be that close to the truth?  This is the analogue for data sets of Barron and Sheu (1991), who approximate one log-density by k basis functions of x.  Here
a whole family is approximated at once, and that changes what k depends on.

**Setting.**  N independent data, s(θ, x) = log p(x | θ) bounded on Θ × X, θ of dimension p (nuisances included), x of dimension d.  The embedder is T : X → ℝᵏ, pooled by a sum.

**The quantity that decides k.**  Let ε_k be the smallest sup-norm error of a separated approximation

  s(θ, x) ≈ a(θ) + b(x) + Σ_{j ≤ k} η_j(θ) T_j(x).

It is the distance from the family to the exponential families with k statistics (the Kolmogorov k-width of the log-likelihoods, up to a(θ) and b(x)).  The term b costs nothing, since it
cancels in the posterior, and neither does a, since the head knows N.  With ε = ε_k, for every data set of size N and every prior:

| Target | Error | So tolerance δ needs | State |
|---|---|---|---|
| log-likelihood ratios, log profile likelihood ratios | ≤ 2Nε | ε ≤ δ / 2N | immediate; `ApproxProfile` has a version with factors |
| posterior, joint or marginal, in KL | ≤ (Nε)² / 2 | ε ≤ √(2δ) / N | Hoeffding's lemma, KL ≤ osc² / 8.  Item 83 aims at (Nε)², by an elementary proof |

The existing bound (`Stats.Pairs.Universal`) is linear in the error of the log-likelihood.  The quadratic one is better for small errors, and is why Barron and Sheu have k^{−2r} and not k^{−r}.

**How fast ε_k falls.**  Expand in θ or in x, whichever is cheaper:

| Assumption | ε_k | k for ε |
|---|---|---|
| none on Θ | – | the covering number of Θ in the metric sup_x ∣s(θ, x) − s(θ′, x)∣ |
| s is L-Lipschitz in θ on a cube of side D (sup norm) | ≤ L D / (2 k^{1/p}) | (L D / 2ε)ᵖ |
| r derivatives in θ | O(k^{−r/p}) | O(ε^{−p/r}) |
| r derivatives in x | O(k^{−r/d}) | O(ε^{−d/r}) |
| analytic in θ | exponentially small in k^{1/p} | O(logᵖ(1/ε)) |
| exponential family with m statistics | 0 for k ≥ m | m |

The expansion in θ is explicit: T_j(x) = s(θ_j, x), the log-likelihoods at k grid points, and η_j(θ) are interpolation weights.  So **k is governed by the number of parameters and the smoothness in them, not by
the dimension of the data**, unless x is the simpler of the two.  A function-valued nuisance has p = ∞, and then only the expansion in x is left.

**Is that k necessary?**  Only if the embedding must serve every size, or the head is regular.
- At one fixed N, k of order N d can pool data without any loss, whatever the family, by separating multisets.  The head then has to be wild.  So a lower bound on k alone, at one N, is false.
- For a fixed embedding used at many sizes, repeating a pair N/2 times shows that the defect on pairs is at most 2/N of that at N.  The stable version of Cauchy's equation, (b) above, then gives
  ε_k ≤ C_k δ / N, if the embeddings cover a box.  That would match the upper bound up to C_k, whose growth with k is to be found.  This would be the real theorem: *the k needed is the inverse of the width.*

**The dependence on N is a worst case.**  For typical data and the best head the loss of information is E KL(posterior given X ‖ posterior given the pool), the conditional mutual information of θ and X given the pool.
Heuristically, by asymptotic normality, for k ≥ p and a pool that identifies θ, it tends to ½ E log(det J(θ) / det J_T(θ)) as N → ∞: J is the Fisher information of one datum, and J_T the part of it from the projection of the
score on the span of T in L²(p_θ).  So it *saturates*.  The average criterion is then: approximate the scores, in L², to relative squared error about 2δ/p, with k independent of N.  The proof needs
asymptotic normality, which `qbs` does not have.

**The hyperparameters.**  In the worst case the errors add up to, on the log-likelihood,

  N · (ε_k + H ε_φ) + ε_ρ(N),  plus an error from training.

| Hyperparameter | Where it enters |
|---|---|
| k, outputs of the embedder | ε_k.  The only limit on information: width and depth cannot make up for a k that is too small (with a regular head) |
| width, depth, activation and weight bound of the embedder φ | ε_φ, the sup error in each T_j.  Here d and the smoothness in x matter: P weights give about P^{−s/d} for s derivatives, or width^{−1/2} without d if T_j has a finite Barron norm |
| H = sup_θ ‖η(θ)‖₁ | multiplies ε_φ.  Only the product of H and the scale of T has a meaning.  It is 1 for piecewise linear interpolation, and grows like logᵖ k for Chebyshev points |
| size and form of the head ρ | ε_ρ.  Its inputs are the k pooled values, N and θ.  For a head of the form N a(θ) + ⟨η(θ), z⟩ only a and η are learned, functions of p variables, so k does not enter as a dimension.  A general head on ℝᵏ could need far more |
| normalisation of the head | none is needed for likelihood ratios.  A normalised density must resolve posteriors of width N^{−1/2}.  A profile head learns z ↦ sup_ψ, convex and H-Lipschitz for heads of that form |
| the pool: sum or mean, and N as an input | a mean keeps the range bounded but must be resolved to δ/(N H); a mean without N loses the size.  Numerical precision enters like ε_φ |
| largest N served, N_max | through N in the worst case; saturates on average |
| sizes seen in training | whether success at them carries over to every N: "how many events are enough", above |
| simulations and optimisation | a separate error, growing with the number of weights over the number of simulated sets; the analogue of m/n in Barron and Sheu, whose n is **not** our N |

For given N and δ: choose k from ε_k, then the embedder with H ε_φ ≈ ε_k, then the head with ε_ρ ≈ N ε_k.

**A numerical check** (Cauchy location family, θ ∈ [−2, 2], statistics s(θ_j, ·), flat prior, 100 random data sets for each N; all bounds held):

| k | ε, nearest point | ε, piecewise linear | ε, Chebyshev | asymptotic loss with the best head, Chebyshev |
|---|---|---|---|---|
| 4 | 0.49 | 0.37 | 0.25 | 0.09 |
| 8 | 0.25 | 0.078 | 0.020 | 4 · 10⁻⁴ |
| 16 | 0.12 | 0.018 | 2.3 · 10⁻⁴ | 9 · 10⁻⁸ |

These are the predicted rates: 1/k, 1/k², exponential.  For KL ≤ 0.01 the worst-case bound asks for ε ≤ 0.14/N; at N = 1000 that is met at k = 24 with Chebyshev points, and k = 16 just fails it.

**Order of work.**  (Items 83–86 were done on 2026-12-26, 87 and the bound of 96 on 2026-12-27; next are 88, 97 and the family of 96.)

| Item | Theorem | Where | State |
|---|---|---|---|
| 83 | *Quadratic KL.*  Log-likelihoods within e of each other give posteriors with KL ≤ c, whenever cosh²(e) ≤ e^c | `qbs`, `Continuous/ExpSieveQuad` | done (2026-12-26), `quadratic-KL` |
| 84 | *Separated approximation.*  If s(θ, x) is within ε of a(θ) + b(x) + Σ_{j ≤ k} w_j(θ) T_j(x), the head N a + ⟨w, pool of T⟩ gives a posterior within the bound of 83 at e = Nε, for every N and every prior with an evidence in (0, ∞) | `qbs`, `Inference/EmbeddingSize` | done, `separated-posterior`, `head-exists` |
| 85 | *Covering number.*  k points that ε-cover Θ: T_j(x) = s(θ_j, x) is such an embedding, if the nearest point can be chosen measurably.  Without a choice: data sets with equal pools have posteriors within the bound at e = 2Nε | the same | done, `cover-sufficient`, `choice-separated` |
| 86 | cosh²(e) ≤ e^{e²}, so that the bounds are (Nε)² and (2Nε)² | `agda-reals`, `Data.Real.Abstract.Exp.Cosh`, then `reals/QBS/Reals/EmbeddingSize` | done, `cosh-square`; the bounds with it are `quadratic-KL-sq`, `separated-posterior-sq`, `cover-sufficient-sq` |
| 87 | *Lipschitz in θ*: the points of a grid on a cube, k = ⌈LD/2ε⌉ᵖ, with the measurable choice; then piecewise linear weights for two derivatives | `qbs`, `reals/` | the grid is done (2026-12-27), `grid-separated`, `grid-posterior-sq`: k = (1 + m)ᵈ and ε = L/(1 + m); piecewise linear weights are planned |
| 88 | *A named architecture*: a deep set with k outputs, a pool by sums and the head of 84, from `Stats.Pairs.Universal` applied to T.  The error is N(ε + H ε_φ).  k is explicit from 87; the width exists but has no explicit bound, unless the approximation theorems of `agda-nn` get rates | `agda-nn`, `stats/` | planned, needs 84 and a new pin of `qbs` |
| 89 | *The converse*, after (b): ε_k ≤ C_k δ / N | `agda-nn` | planned |
| 96 | *A histogram is an exponential family*, and approximates independent data with a log-density Lipschitz in x: "Histograms" below | `qbs`, `reals/` | the bound is done (2026-12-27), `grid-histogram`, `histogram-posterior-sq`, with the value of log p at a point of each cell; that the normalised version is an exponential family (`histogram-family`) is planned |
| 97 | *Histograms, on average*: the expected KL is at most N ε², not (N ε)² | `qbs` | planned, after 96 |
| 98 | *The comparison* of histograms, Barron–Sheu bases and embeddings as in PAIRS, by rates and in one numerical example | `qbs`, `plans/` first | planned, after 96 and 87 |
| – | rates r/p and analytic families, Barron's width^{−1/2}, the average case | – | later |

**Histograms (items 96–98, planned on 2026-12-27; by hand so far).**  Cut the data space [0, 1]ᵈ into k = Jᵈ equal cells B_j, and embed x by the indicators T_j(x) = 1 if x ∈ B_j, else 0.  The pool is the vector of
bin counts.  Replace p(· | θ) by its mean over each cell: q(x | θ) = k P_θ(B_j) for x ∈ B_j.
- *It is an exponential family, exactly*, with statistic T, natural parameters η_j(θ) = log(k P_θ(B_j)) and log-partition 0; the counts are sufficient for q.  The posterior under q is the posterior given the counts.
- *96, for every data set.*  If log p(· | θ) is L-Lipschitz in the sup norm, for every θ, then |log p − log q| ≤ ε = L k^{−1/d}, since the mean lies between the least and the greatest value on the cell.
  So `separated-posterior-sq` (84, 86) with a = b = 0 and w = η gives KL ≤ (N ε)² = N² L² k^{−2/d} for the two posteriors, both ways, for every N.
  With the value of log p at a point of each cell in place of the mean the same holds and no integral over cells is needed, but then q is not normalised.  Do this version first.
- *97, on average.*  For θ from the prior and N data from p(· | θ), the chain rule for KL gives E KL(posterior given X ‖ posterior given the counts) ≤ N E_θ KL(p_θ ‖ q_θ) ≤ N ε² = N L² k^{−2/d}.
  The left side is the information about θ lost by binning.  For a smooth family it should even stay bounded in N ("The dependence on N is a worst case", above).
- *98, the comparison*, by the number k of outputs.  Each row bounds the sup-norm error ε_k; the KL is then (N ε_k)² at worst and N ε_k² on average.

| Embedding | Chosen from | ε_k | Exact at finite k |
|---|---|---|---|
| histogram, k cells | nothing | k^{−1/d}, however smooth log p is | only if log p is constant on the cells, up to a(θ) + b(x) |
| Barron–Sheu bases: piecewise polynomials, polynomials, trigonometric series | the smoothness r in x | k^{−r/d} | only if log p is in the span, up to a(θ) + b(x) |
| log-likelihoods at k parameter points (87) | the family | k^{−1/p}, better if smooth in θ, whatever d is | only in special cases |
| the best embedding with k outputs, the ideal for PAIRS | the family | the width: never worse than any row above | for every exponential family, from k = its number of statistics |

  A histogram is the case r = 1 of Barron and Sheu (splines of order 1).  Their theorem is for d = 1 and in KL, about k^{−2r}, for log-densities with r square-integrable derivatives; for d > 1 and in the sup norm the row is
  the usual rate of approximation.  It also has an estimation error k/n, for one unknown density; here the family is known, or simulated.
  *Two cautions.*  The last row is about the best embedding.  That one trained on pairs comes near it needs the approximate form of PAIRS, (b) above, which is open.  And upper bounds do not show that histograms are
  slower: that needs a lower bound, k^{−1/d} for one log-density that is not constant, which is elementary for equal cells.
  *Example*: a mixture θ f₁ + (1 − θ) f₀ of two known densities on [0, 1]ᵈ.  It is no exponential family in general, p = 1, and s is analytic in θ on [δ, 1 − δ], so a learned embedding needs few outputs for any d.
- *Pairs are not even needed for a histogram.*  If the bin of x is sufficient for one datum, independence makes the counts sufficient for every N.  The box theorems of `agda-nn` do not apply, as the embeddings are finitely
  many points; `UAT.Exchange` does.
- *Done means*: `histogram-family` (q is an exponential family with the counts as statistic), `histogram-posterior` (the bound of 96, with k explicit for a given tolerance), then `histogram-average` (97) and the table with proofs or
  references for each row.  Missing: integrals over the cells, the chain rule for KL in the form of 97 (see `InfoProduct`), and Taylor's theorem with a remainder for piecewise polynomials.

**Outcome, items 87 and 96 (2026-12-27).**  Statements in `Inference/GridStatements`, proofs in `Inference/Grid` and `reals/QBS/Reals/Grid`.  One argument gives both: cut Θ, or the data space, into cells on which s varies by at most ε,
and let excluded middle pick a point in each cell that is not empty.  For the parameters the embedding is s at the k points, and the weights are the indicators of the cells, which must be measurable (`GridMeasurable`).  For the data the
embedding is the indicator of the cell of x, so its pool is a histogram, and the weights are s at the k points; the cells need not be measurable.  With d coordinates in [0, 1], s L-Lipschitz in the sup norm and h = 1/(1 + m), k = (1 + m)ᵈ
outputs give ε = L h, and KL ≤ (N L h)² for every N.  `fine-enough`: every ε > 0 is reached.  The index of a value t is found by deciding i h ≤ t for i = m, …, 1 (`GridCells.idx`), and the set where it is k is Borel by induction.
Not shown: that the embedding is measurable in x, any lower bound on k, or a better rate for smooth s.  The modules check in 3–17 s, under 1.6 GB.

*Route of 83.*  Let P, Q be the normalised measures of e^f and e^g, u = f − g ∈ [−e, e], and p = dP/dQ.  Then if E_P p ≤ e^c then KL(P ‖ Q) = E_P log p ≤ c, since log p ≤ c − 1 + p e^{−c}.  And
E_P p = E_P e^u · E_P e^{−u}, since the normalisers of p cancel.  With a = e^e, every value t = e^u is in [1/a, a], so t + 1/t ≤ a + 1/a, and by the inequality of the means the product is at
most ((a + 1/a)/2)² = cosh²(e) (Kantorovich).  No calculus is needed.  The constant is 1, not the sharp ½ of Hoeffding's lemma: **KL ≤ (Nε)², not (Nε)²/2**.  The rate is the same.  The proof bounds
E_P p, so also the Rényi divergence of order 2, log E_P p; that is not stated in Agda.

*Route of 86.*  In any Archimedean ordered field with an exponential such that 1 + x ≤ e^x: e^y ≤ 1/(1 − y) bounds sinh(y) by y(1 + O(y)), so cosh²(y) = 1 + sinh²(y) ≤ e^{K y²} for small y, with K as near to 1 as
wanted.  Doubling keeps K: cosh(2x) = 2 cosh²(x) − 1 ≤ cosh⁴(x), as (z − 1)² ≥ 0.  Then K → 1.

**What the libraries lack for this** (found on 2026-12-26).

| Missing | Where it belongs | What we do |
|---|---|---|
| cosh²(x) ≤ e^{x²} for a natural exponential.  `Data.Real.Abstract.Exp` has 1 + x ≤ e^x and e^x (1 − x) ≤ 1, nothing of second order | `agda-reals`, `Data.Real.Abstract.Exp` | done (item 86) |
| `expW` of `qbs` as an `IsNaturalExp` of `agda-reals`.  (`agda-nn` uses the exponential from the power series of `agda-reals` instead, not known to be the same function) | `qbs`, `reals/` | done, `isNaturalExp` in `reals/QBS/Reals/EmbeddingSize` |
| a KL bound of second order in the sup norm (`ExpSieve` has 2e) | `qbs` | done (item 83) |
| posteriors for a general log-likelihood s(θ, x), outside exponential families; `KLBound` and `PosteriorsWithin` are in `agda-nn`, for exponential families only | `qbs` | done, `KLWithin` and `loglik` in `Inference/EmbeddingSizeStatements`.  `Stats.Pairs.Approximate` could use them |
| a measurable choice of the nearest of k points | `qbs` | a hypothesis of 85; done for a grid, `grid-measurable` (item 87) |
| rates in the approximation theorems (width for a given error) | `agda-nn` | for explicit widths in 88, later |
| Kolmogorov widths, Jackson-type bounds, Sobolev or Barron norms | `agda-reals` | later, not needed for 83–88 |
| asymptotic normality of posteriors | `qbs` | needed only for the average case |

*To move*, small general lemmas proved next to their first use: `1+≤expW`, `expW-inverse` (`ExpWeightLower`) to `ExpWeight`; `FinT-sumT`, `atSg-sumT` (`EmbeddingSizeAux`) to `SgMoments`;
`KLBound-resp` to `KLDiv`; `Σ-mono-≤` to `Analysis/SignedOrder` and `Σ-single` to `SgLinAlg`; `isNaturalExp` to `reals/QBS/Reals/SignedInstance`; the order lemmas `≤-diff`, `0≤*`, `≤-*ˡ`, `≤-*` of `Cosh` to
`Data.Real.Abstract.Field.Properties` in `agda-reals`.  Moving them to modules low in the import graph rechecks most of the library, so they wait for the next such change.

## How much of the quasi-Borel category is used

Checked on 2026-12-26, by following the imports of `agda-nn` and searching both libraries for uses of the function space `_⇨Q_`, `evalQ` and `curryQ`.
**So far the theorems do not need Cartesian closure.  For parameters in standard Borel spaces their content is classical s-finite measure theory.**

| Part | What it uses of `qbs` | Would standard Borel spaces do? |
|---|---|---|
| `agda-nn` `src/`: networks, the exchange theorems, training sizes | nothing | not applicable: algebra and analysis |
| `agda-nn` `stats/`: PAIRS, large networks | s-finite measures on Θ, weights, reweighting, normalising, the signed values.  Θ is any quasi-Borel space; the data are a plain type, the embedder a plain function | yes, for Θ standard Borel |
| `Inference/Nuisance*`, `Heads*` | also products Θ × Ψ, kernels Θ ⇒ T Ψ, the joint π ⋉ ρ | yes, for Θ and Ψ standard Borel |
| `Continuous/Weights`, on which all of these depend | `cartesianClosed` only as the package in which the monoid of weights is stated; no evaluation or currying | yes |
| `CoproductParam`, `CoproductParamBin` | `curryQ` and `evalQ`: cases with a parameter | yes, by another proof |

**What the category gives already.**
- *Generality for free.*  The theorems hold for every quasi-Borel Θ and Ψ, so for function spaces too, with no change of proof.  This is where Cartesian closure matters: the
  space X ⇨ [0, ∞] of all random-element-preserving functions exists, and evaluation is a morphism.  Classically there is no such object: no σ-algebra on the set of all Borel
  functions ℝ → ℝ makes evaluation measurable (Aumann, 1961).
- *Kernels are morphisms* Θ ⇒ T Ψ, so there are no measurability side conditions.  This needs the monad T, not closure; s-finite kernels have it classically as well.

**Where closure would be used in earnest: a parameter that is a function.**  Take Ψ = X ⇨ [0, ∞], an unknown shape f such as a background spectrum or an efficiency curve, and give the
datum x the likelihood p(θ, x, f(x)).  It is a morphism because `evalQ` is.  Checked in a scratch file: with this Ψ the model is an instance of `PosteriorHead` as it stands.  Not checked:
that the hypotheses hold in an interesting example.  Three cautions:
- Many function-valued nuisances have a classical treatment, since spaces such as C([0, 1]) or L² are Polish.  Closure removes the need to choose one.
- `Seen`, `Peak` and `Charged` ask a prior to charge the neighbourhood of a point.  For priors with atoms this holds on every space; for others on a function space it is a real hypothesis.
  With infinitely many parameters a well-separated maximum may also fail to exist.
- A finite-dimensional sum pool is then rarely sufficient.  Without a finite-dimensional statistic, pools with values in larger monoids are the relevant ones, which `UAT.Exchange` allows.

**What the category costs.**  Conditional laws given a statistic (disintegration) exist for standard Borel spaces and are not available for quasi-Borel spaces in general.  This is why
sufficiency is stated through likelihoods and posteriors with densities, here as proportional likelihoods and `Factorises`, and not as a conditional law ("Out of reach" below).

**Other places where closure would matter**, none started: priors on functions and on kernels, (T X)^Θ; de Finetti's theorem in its quasi-Borel form
([plan 06](06-future-directions.md), "A higher-order showcase"); optimising over all heads or decision rules as one object.  The embedders themselves do not need it: a network of fixed
architecture has finitely many weights.

**To do**, after item 87: a module `Inference/HeadsFunction` with the example above, an unknown function as the nuisance and a prior with atoms, meeting all the
hypotheses.  It would be the first PAIRS result that uses `evalQ`.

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
embedders to `agda-nn`, probability and statistics to `qbs`.  The library `stats/` of `agda-nn` uses `qbs`, so the whole theorem
is there; `qbs` never uses `agda-nn`.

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

- The statement (proved: `box-data-affine` in `UAT.Pairs.Connected`).  Let 𝒳 be a box, t_ω uniformly continuous on it, and t* = g ∘ t_ω with g uniformly continuous
  on the image.  Suppose the image contains a ball, and the pair condition holds.  Then t* = A t_ω + b on 𝒳.
- The route.  On the ball, g(c + ·) − g(c) is additive, so it is linear over ℚ, and linear by continuity.  If y, y′ in
  the image are closer than the radius, then y − y′ = c₂ − c₁ for points of the ball, and the pair condition gives
  g(y) − g(y′) = A(y − y′).  So t* − A t_ω is constant along a chain of small steps in 𝒳, as in `bounded` of
  `UAT.Poly.Bernstein`.
- Sets of size 1 and M instead of 1 and 2 (Corollary 3) reduce to the pair condition by fixing M − 2 elements (`smaller-size`).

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
  From that, item 82 gives the pair condition, and `Heads.ratio-sufficient` gets the factorisation of Fisher and Neyman
  (`Factorises`) from equal likelihood ratios, for positive likelihoods; neither uses conditional laws.
- **Corollary 2 of the paper** (Koopman–Pitman–Darmois).  Needs smooth densities and derivatives in x.
- **∇A(η) = E_η[T], and strict convexity of A.**  `SignedLimits.deriv-Ex` differentiates under the integral, along steps
  ½ⁿ and with a dominating function; the domination for a general family is missing.  Strictness also needs the
  equality case of Gibbs' inequality.
- **Existence of the moment-matching member.**  Needs compactness or lower semicontinuity of KL.
- **The Barron–Sheu rate**, KL error O(k^{−2r}) for log-densities in the Sobolev space Hʳ.  The theorem would belong
  here, but it needs Sobolev spaces and Jackson-type bounds, which none of the libraries has; the bounds would go to
  `agda-reals`.  Item 66 is the version without a rate.
  For the size of an embedding a version without Sobolev spaces is planned, "How large must the embedding be?" above.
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
| 79 | `Continuous/ExpFamilyGauss`, `ExpFamilyGaussFin`, `ExpFamilyKLOne`, `ExpFamilyGaussKL`, `Inference/GaussExpFamily` | at every η: Z(η) = e^{η²/2} Z(0), P_η = N(η, 1), E_η[x] = η, KL(P_{η₁} ‖ P_{η₂}) = (η₂ − η₁)²/2 |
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
- C. Heunen, O. Kammar, S. Staton, H. Yang (2017), *A Convenient Category for Higher-Order Probability Theory*, LICS 2017, arXiv:1701.02547.
- R. J. Aumann (1961), *Borel structures for function spaces*, Illinois J. Math. 5, 614–630.
