# Plan 07: exponential families, information geometry, and PAIRS

Exponential families in the continuous model, the KL divergence inside them, and the statistical half of the PAIRS
theorem of Wehenkel, Kagan, Heinrich and Pollard (2026).  The half about embedders belongs in `agda-nn`, the library
split off from `agda-MLIR` on 2026-12-24.  [OtherLibrariesPlan.md](../OtherLibrariesPlan.md)
has the planned chain of libraries, `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`, and what moves where.

**Status (2026-12-25):** items 56–62, 65, 66 (a), the families of 66 (b) and part 1 of its density theorem are done, and so are 79 and 80.
The part of 81 inside `qbs` is done.  **Next:** proposed below.  Part 2 of the density theorem, Bernstein's theorem, waits for `agda-reals`, where the request is being implemented ([request-agda-reals.md](request-agda-reals.md)).  Item numbers are fixed, since headers and other plans cite them.
Numbers 67–78 are plan 08's, so new items here start at 79.

| Item | What | Where | Needs | State |
|---|---|---|---|---|
| 56–60 | the families, conjugate updating, sufficiency | `qbs` | – | done |
| 61 | KL inside a family; A is convex | `qbs`, `Continuous/ExpFamilyKL` | 59 | done |
| 62 | the moment-matching member is the closest | `qbs`, `Continuous/ExpFamilyProj` | 61 | done |
| 63 | additive and continuous on a ball ⇒ linear (Cauchy's equation) | `agda-reals` | – | moved (proposed) |
| 64 | the pair condition makes the embedder affine | `agda-nn` | 63 | moved (proposed) |
| 65 | affine embedder ⇒ sufficient at every N | `qbs`, `Inference/PairsTheorem` | 60 | done |
| 66 (a) | KL from a sup-norm error | `qbs`, `Continuous/ExpSieve` | 61 | done |
| 66 (b), families | polynomial families on [0, 1], and 62 for them | `qbs`, `Continuous/ExpFamilyPoly` | 62, 66 (a) | done |
| 66 (b), density 1 | KL limits of members, assuming uniform polynomial approximation | `qbs`, `Continuous/ExpFamilyDense` | 66 (a) | done |
| 66 (b), density 2 | Bernstein: `PolyApprox f` for uniformly continuous f (Barron–Sheu without the rate) | `qbs` | a route, below | waiting |
| 79 | the Gaussian family at every η | `qbs`, `Continuous/ExpFamilyGauss` | 59 | done |
| 80 | Exp(λ) at every real rate | `qbs`, `Continuous/ExpFamilyRate` | 59 | done |
| 81 | the signed values are an ordered Heyting field of `agda-reals` | `qbs`, `Continuous/SignedField` and others | – | lemmas done; the records wait for `agda-reals` |

Order: part 2 of the density theorem when `agda-reals` has the theorem; 81 with it, or when the PAIRS
theorem needs it.

## Proposed next: the unit interval inside the signed values

Not yet confirmed by the user.  Bernstein's theorem will be about functions on `Sg`, while a log-density f in `PolyApprox f`
is a test on the unit interval `AQ`, whose points are cuts x ≤ 1.  To write, in `qbs` alone: the embedding of `AQ` into `Sg`
and its inverse on 0 ≤ x ≤ 1, a uniformly continuous f carried to a function on `Sg`, and the match between the
tolerances 1/(n+1) and ½ᵐ.  This is the step "Points" in [OtherLibrariesPlan.md](../OtherLibrariesPlan.md); it needs the lattice
and the Archimedean property of item 81, and no other library.  Check first which form of continuity the theorem takes
once it is in `agda-reals`.

## Waiting: item 66 (b), density theorem, part 2

Part 1 (`ExpFamilyDense`) shows: a density q = e^{f} on [0, 1] is a limit, in KL, of members of the polynomial families
(`ExpFamilyPoly`), **if** `Density.PolyApprox f` holds: for every m there are k, a₀ and η with
|f − (a₀ + η₁x + … + η_k x^k)| ≤ ½ᵐ at every point.  This is Barron and Sheu's subject, without their rate.  Part 2 is a
Bernstein theorem giving `PolyApprox f` for uniformly continuous f, including the conversion of the Bernstein form
Σⱼ C(n,j) xʲ (1−x)ⁿ⁻ʲ f(j/n) into the coefficients a₀, η.  Three routes to the theorem, the choice being the user's:
- through `agda-reals`, by item 81 (below): **chosen** (2026-12-25); it waits for the theorem
  (`UAT.Poly.Bernstein` in `agda-nn`) to move to `agda-reals`;
- here, from n coin flips and `WeakLaw.chebyshev`;
- here, from the identity Σⱼ C(n,j) xʲ yⁿ⁻ʲ (j − nx)² = n x y (with y = 1 − x), proved by induction over a commutative
  ring, which would need no coin model and no binomial law.  Untried.

## The other items

- **81 The signed values as a field of `agda-reals`.**  `Data.Real.Abstract` there is about ordinary setoids at any
  universe level, imports only the standard library, and mentions no ℚ.  So `Sg` can be made an instance directly, with
  no map to Bishop's reals and no conversion between ℚ and ℚᵘ.
  Tested on 2026-12-24, on copies of `agda-reals` 16bace1 and `agda-MLIR` e855eca (before `agda-nn` was split off): given `IsOrderedHeytingField`,
  `IsPseudoOrderedLattice` and `IsArchimedean` for `Sg` as hypotheses, `bernstein` typechecks at `Sg`.
  Done on 2026-12-25, from `lem₁` and with no other library: every field of those structures, in `Continuous/SignedOrderTotal`,
  `SignedLattice` and `SignedField`.  On copies of the record files of `agda-reals` b91b5f7 the lemmas fill all of them as they
  stand.  Left: the module that does this against `agda-reals` itself; its text is in
  [OtherLibrariesPlan.md](../OtherLibrariesPlan.md), "Item 81".  `IsCauchyComplete` is separate and not needed for Bernstein.
  This is what makes `qbs` depend on `agda-reals`.  Keep the instance out of `src/QBS.agda`, so that the main library
  does not.  More in [OtherLibrariesPlan.md](../OtherLibrariesPlan.md).

## PAIRS: what goes where

The paper shows that an embedder trained on sets of size 1 and 2 gives a sufficient mean pool at every size.  In its
proof, sufficiency at N = 1 gives t* = g ∘ t_ω; sufficiency at N = 2 gives the **pair condition**, that
g(y₁) + g(y₂) depends only on y₁ + y₂; Cauchy's functional equation then makes g affine.

**The rule.**  A lemma goes to the lowest library that can state it: real analysis to `agda-reals`, networks and
embedders to `agda-nn`, probability and statistics to `qbs`.  `agda-nn` will be able to use `qbs`, so the whole theorem
can be stated there; `qbs` never uses `agda-nn`.

| Step of PAIRS | Mathematics | Home | Item |
|---|---|---|---|
| sufficient at N = 1 ⇒ t* = g ∘ t_ω | conditional laws | `qbs` | out of reach, assumed |
| sufficient at N = 2 ⇒ the pair condition | conditional laws | `qbs` | out of reach, assumed |
| additive and continuous on a ball ⇒ linear | real analysis | `agda-reals` | 63 |
| the pair condition ⇒ t* = A t_ω + b on a box | embedders | `agda-nn` | 64 |
| the same for the compiled networks | network programs | `agda-MLIR`, as `UAT.Link.Set` | after 64 |
| t* = A t_ω + b ⇒ equal posteriors at every N | statistics | `qbs` | 65 |
| exponential families, KL, moment matching, Barron–Sheu | statistics | `qbs` | 56–62, 66, 79, 80 |
| the whole theorem, 64 with 65 | both | `agda-nn`, in its statistical part | after 64, 65, 81 |

Items 63 and 64 are proposed; nothing is written in the other repositories.  They fit there because uniform continuity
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
| `UAT.Poly.Bernstein.bernstein` | polynomials are uniformly dense on [0, 1]ᵈ | the approximation half of 66 (b); its polynomials are not written with coefficients ([what is left](../OtherLibrariesPlan.md#from-bernsteins-theorem-to-the-density-theorem)) |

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

## Done: items 56–62, 65, 66 (a), 79, 80, and of 66 (b) the families and density part 1 (56–60 on 2026-11-06, 65 and 80 on 2026-12-25, the rest on 2026-12-24)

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
| 81, the part inside `qbs` | `Continuous/SignedOrderTotal`, `SignedLattice`, `SignedField`, `Analysis/StrictFromTotal` | `Sg` has a total order, a strict order as in a Heyting field, maxima and minima, inverses, and the Archimedean property |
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
