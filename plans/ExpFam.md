# Plan 07: exponential families, information geometry, and PAIRS

Exponential families in the continuous model, the KL divergence inside them, and the statistical half of the PAIRS
theorem of Wehenkel, Kagan, Heinrich and Pollard (2026).  The half about embedders belongs in `agda-nn`, the library to
be factored out of `agda-MLIR` (its `UAT.*` modules are the start of it).  [OtherLibrariesPlan.md](../OtherLibrariesPlan.md)
has the planned chain of libraries, `agda-logic` < `agda-reals` < `qbs` < `agda-nn` < `agda-mlir`, and what moves where.

**Status (2026-12-24):** items 56–60 are done.  **Next: item 61.**  Item numbers are fixed, since headers and other
plans cite them.  Numbers 67–78 are plan 08's, so new items here start at 79.

| Item | What | Where | Needs | State |
|---|---|---|---|---|
| 56–60 | the families, conjugate updating, sufficiency | `qbs` | – | done |
| 61 | KL inside a family; A is convex | `qbs`, `Continuous/ExpFamilyKL` | 59 | **next** |
| 62 | the moment-matching member is the closest | `qbs`, `Continuous/ExpFamilyProj` | 61 | open |
| 63 | additive and continuous on a ball ⇒ linear (Cauchy's equation) | `agda-reals` | – | moved (proposed) |
| 64 | the pair condition makes the embedder affine | `agda-nn` | 63 | moved (proposed) |
| 65 | affine embedder ⇒ sufficient at every N | `qbs`, `Inference/PairsTheorem` | 60 | open, small |
| 66 | KL from a sup-norm error; polynomial families (Barron–Sheu without the rate) | `qbs`, `Continuous/ExpSieve` | 61, 62; 81 for the density theorem | open |
| 79 | the Gaussian family at every η | `qbs`, `Continuous/ExpFamilyGauss` | 59 | open |
| 80 | Exp(λ) at every real rate | `qbs`, in `Continuous/ExpFamily` | 59 | open, small |
| 81 | the signed values are an ordered Heyting field of `agda-reals` | `qbs`, a separate module | – | open, when needed |

Order: 61, 62, then 65, 66, 79, 80 in any order; 81 when 66 or the PAIRS theorem needs it.  79 with 61 gives
KL(N(μ,1) ‖ N(0,1)) = μ²/2, which `TODO.md` asks for.

## Next: item 61

The route was read off the sources and has not been typechecked.  Fix one family (h, k, T) with finite statistics
(`FinTs T`) and parameters η₁, η₂, with partitions Zᵢ, normalisers nᵢ (`Zᵢ · nᵢ ≈ 1`) and log-partitions Aᵢ.

1. **Statement** (`KL-expFam`).  `KL Q p i` takes a base Q and a density p.  Take Q = P_{η₂} (`ExpFamily.probPre`) and
   p = e^{⟨η₁ − η₂, T⟩ + (A₂ − A₁)}, that is `expWT (dotT k (η₁ − η₂) T +T constT (A₂ − A₁))`.  Then
   KL ≃∞ ι∞ (A₂ − A₁ − ⟨η₂ − η₁, E_{η₁}[T]⟩), if each Tⱼ is integrable under P_{η₁} (`SignedExpect.Int`).
2. **The density is right:** `densPre P_{η₂} p ≈ᴹ P_{η₁}`, by `ExpFamilyPostAux.reweight-reweight` and
   `ExpFamilyAux.expWT-+T`.  It needs e^{A} ≈ Z, the converse of `ExpWeight.log-expW`: not stated yet, but short from
   `LogNeg.UD` (x · e^{log⁻ x} ≈ e^{log⁺ x}) and `ExpWeight.exp-inv`.
3. **Its logarithm** is the exponent, by `ExpWeight.log-expW` at each point (`atSg`).
4. **Integrate:** `Ex-+`, `Ex-scale`, `Ex-const`, and `Ex∞-ι` to pass from `Sg∞` to `Sg` (`SignedExpect`).  `KLInt`
   comes from `KLInt-fin`, since P_{η₂} has mass 1 (`probPre-mass`).
5. **Convexity** (`convex-A`): A₂ ≥ A₁ + ⟨η₂ − η₁, E_{η₁}[T]⟩, from `KL-nonneg` and step 4, in the order `_≤S_` of
   `Analysis/SignedOrder`.  A lemma from `ι∞ x ≤∞ ι∞ y` to `x ≤S y` is probably needed; both are the same cross-added
   inequality.

To prove first: `dotT` is linear in T (`dotT-+`), but ⟨η₁ − η₂, T⟩ = ⟨η₁, T⟩ − ⟨η₂, T⟩ is not stated.  Use `atSg-dot`
(`ExpFamilyPostAux`) and `ExpFamAlg`.  Keep the algebra over an abstract ring, in `Continuous/ExpFamilyKLAlg`.

Done means: both modules check with no holes, each in about 15 s or less with dependencies built; `docs/Interface.md`,
`docs/Modules.md`, `src/QBS.agda`, and the status here and in `TODO.md` are updated.

## The other items

- **62 `Continuous/ExpFamilyProj`.**  Let P = f · h be a probability with T integrable, and P* a member of the family
  with E_{P*}[T] ≃ E_P[T].  Then D(P ‖ P_η) ≃ D(P ‖ P*) + D(P* ‖ P_η) for every η (`pythagorean-expFam`), so P*
  minimises D(P ‖ ·) over the family (`moment-matching-opt`, by `KL-nonneg`).  No derivatives: log p_η is affine in T, so
  D(P ‖ P_η) − D(P ‖ P*) and D(P* ‖ P_η) are both A(η) − A(η*) − ⟨η − η*, E_P[T]⟩.  Existence of P* is not claimed.
- **65 `Inference/PairsTheorem`.**  If t* ≈ A t_ω + b pointwise, then data sets of the same size N with equal
  Σᵢ t_ω(xᵢ) have equal posteriors, at every N.  Proof: Σᵢ t*(xᵢ) = A Σᵢ t_ω(xᵢ) + N b, then
  `ExpFamilyPost.posterior-data-sufficient` and its normalised form.  The affine relation is a hypothesis here; 64
  supplies it.
- **66 `Continuous/ExpSieve`.**
  (a) If two normalised densities are e^{f}, e^{g} against the same base and |f − g| ≤ ε pointwise, their KL divergence
  is at most ε; if only the exponents before normalisation are within ε, it is at most 2ε.
  (b) The polynomial family on [0, 1], T(x) = (x, …, x^k) against the uniform law (moments: `UniformMomentN`), with 62
  specialised to it.
  With (a), a Bernstein theorem gives density approximation without a rate: a density with uniformly continuous
  logarithm on [0, 1] is a limit, in KL, of polynomial exponential families.  This is Barron and Sheu's subject and is
  stated and proved here.  The Bernstein theorem itself comes from `UAT.Poly.Bernstein` through 81.  Without 81 it can
  be proved here from n coin flips and `WeakLaw.chebyshev`, at the price of a second proof.
- **79 `Continuous/ExpFamilyGauss`.**  Z(η) = ∫ e^{ηx − x²/2} dx = e^{η²/2} Z(0), by completing the square.  The
  translation invariance it needs is proved (`RealShift.∫-shiftR`).  Then identify P_η with N(η, 1) (`GaussShift`).
- **80 Exp(λ) for 0 < λ < ∞.**  `ExpFamily.ExpRate` takes a rate with a reciprocal and natural bounds.  `LogRecip.recC-mul`
  gives the reciprocal and `ExpWeight.bnd-natE` the bounds, so this is an instantiation.
- **81 The signed values as a field of `agda-reals`.**  `Data.Real.Abstract` there is about ordinary setoids at any
  universe level, imports only the standard library, and mentions no ℚ.  So `Sg` can be made an instance directly, with
  no map to Bishop's reals and no conversion between ℚ and ℚᵘ.
  Tested on 2026-12-24, on copies of `agda-reals` 16bace1 and `agda-MLIR` e855eca: given `IsOrderedHeytingField`,
  `IsPseudoOrderedLattice` and `IsArchimedean` for `Sg` as hypotheses, `bernstein` typechecks at `Sg`.
  To prove: those three structures.  The ring is done (`Signed.isCommutativeRing`), and `LogRecip.recC-mul` and
  `MonusAlg.cut-total` should give inverses and comparison.  The strict order (not y ≤ x), the lattice and the
  Archimedean property are to be written, from `lem₁`.  `IsCauchyComplete` is separate and not needed for Bernstein.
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

**What `agda-MLIR` already has**, and how it bears on this plan:

| Theorem there | Says | Bearing |
|---|---|---|
| `UAT.Set.relu-deep-sets`, `UAT.SetD.relu-deep-setsᵈ` | deep sets ρ(Σᵢ φ(xᵢ)) approximate every uniformly continuous symmetric function of N points in a box | for each fixed N, with a latent dimension that grows with N; PAIRS is the case where one finite-dimensional φ is exact for every N |
| `UAT.Link.Set` | the same for the compiled networks | 64 can be stated for them |
| `UAT.ReLU.Box.relu-uat-box-log` | ReLU networks approximate uniformly continuous scalar functions on a box | an approximate form of the paper's assumption (A1) |
| `UAT.Poly.Bernstein.bernstein` | polynomials are uniformly dense on [0, 1]ᵈ | the approximation half of 66 |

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

## Done: items 56–60 (2026-11-06)

| Item | Module | Result |
|---|---|---|
| 56 | `Analysis/ExpFamAlg` | sums of statistics, the update (χ, ν) ↦ (χ + Σᵢ Tᵢ, ν + N) and its composition, in any commutative ring |
| 57 | `Inference/ExpFamily` | discrete families ∏ⱼ θⱼ^{Tⱼ(x)}: conjugate updating and Bayesian sufficiency, also normalised; Bernoulli |
| 58 | `Continuous/ExpWeight` | e^{s} for signed s: e^{s+t} ≈ e^{s} e^{t}, log e^{s} ≃ s, positive and finite |
| 59 | `Continuous/ExpFamily` | Z(η), P_η, A(η); N draws form the family with Σᵢ T and partition Z(η)ᴺ; Exp(λ), the Gaussian at η = 0 |
| 60 | `Continuous/ExpFamilyPost` | conjugate updating and Bayesian sufficiency for continuous parameters, also normalised |

Helpers: `ExpWeightAlg`, `ExpFamilyAlg`, `ExpFamilyAux`, `ExpFamilyPostAlg`, `ExpFamilyPostAux`,
`ProdReweight`.  Each module checked in 14 s or less with dependencies built.  The full log of the round is in the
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
