# Request to `agda-reals`: Bernstein's theorem, and Cauchy's functional equation

2026-12-25, from `qbs` (<https://github.com/cspollard/qbs>), read against `agda-reals` b91b5f7 and `agda-nn` 2bc663e.

**Implemented** in `agda-reals` 712c155 (2026-12-25), and used in `reals/`.  The text below is the request as sent.

`qbs` formalises quasi-Borel spaces, measures and statistics in Agda.  It would like to use `Data.Real.Abstract` for real
analysis over its own ordered field of signed values.  We ask for three things, in order of priority.  **Only the first is
blocking us**, and its proof already exists in `agda-nn`.

| | What | Work | Who needs it |
|---|---|---|---|
| 1 | Bernstein's approximation theorem | move an existing proof, 10 modules, 2002 lines | `qbs`, now |
| 2 | the same with explicit polynomial coefficients | a short new lemma | `qbs`, now |
| 3 | additive and continuous on a box ⇒ linear | a new proof | `agda-nn`, later |

## 1. Bernstein's theorem

**What.**  `UAT.Poly.Bernstein.bernstein` of [`agda-nn`](https://github.com/cspollard/agda-nn): every uniformly continuous
function on [0, 1]ᵈ is within 1/(n+1) of a Bernstein polynomial.

```agda
bernstein : IsArchimedean → ∀ d (f : Point → A) → IsUniformlyContinuousᴮ d 0ᵖ 1ᵖ f →
            ∀ n → Σ[ m ∈ ℕ ] Within d n 0ᵖ 1ᵖ f (Bern d (suc m) 1/[1+ m ] f)
```

It takes an `IsOrderedHeytingField` and an `IsPseudoOrderedLattice` as module parameters, like the rest of
`Data.Real.Abstract`.  It is constructive, and `--without-K --safe`.

**Why it should move.**  It is real analysis, with nothing about networks in it.  `qbs` cannot take it from `agda-nn`, because
`agda-nn` is meant to depend on `qbs` later.  We need it to show that a density e^f on [0, 1], with f uniformly continuous, is a
limit in KL divergence of polynomial exponential families.  That theorem is proved in `qbs` except for this step, which it takes
as a hypothesis.

**What has to come with it.**  Its imports outside `agda-reals` and the standard library are these ten modules:

| Module in `agda-nn` | Lines | Remark |
|---|---|---|
| `UAT.Poly.Bernstein` | 703 | the theorem, also on general boxes (`bernstein-box`) |
| `UAT.PL.Lattice` | 372 | sums over the vertices of a grid |
| `UAT.Base` | 145 | boxes and uniform continuity on them.  Its definitions about networks and symmetric functions (`Universal`, `Symmetric`, `Tuple`, …) can stay in `agda-nn` |
| `UAT.Family` | 50 | families indexed by ℕ, side by side |
| `Upstream.Series.Base`, `Upstream.Field.{Abs, Lattice, Properties}`, `Upstream.Lattice.Properties`, `Upstream.Order.Properties` | 732 | lemmas already staged for `agda-reals`; the ledger [`UPSTREAM.md`](https://github.com/cspollard/agda-nn/blob/main/UPSTREAM.md) gives the target module of each |

**Tested.**  On copies of `agda-reals` b91b5f7 (`src/Data` only) and those modules, `UAT.Poly.Bernstein` typechecks unchanged:
19 s with everything it needs, under a 3 GB heap limit.  No change to an existing `agda-reals` module was necessary, although
`agda-nn` pins the older commit 8ef11fb.

**Your choices.**
- Names and places.  `UPSTREAM.md` suggests `Data.Real.Abstract.Approximation`, with box continuity in
  `Data.Real.Abstract.Continuity`.  Any names suit us.
- Whether to ask first for a proof that box continuity at d = 1 agrees with your `IsUniformlyContinuous`, as `UPSTREAM.md`
  proposes.  We would use exactly that, since our functions have one variable.
- Whether to take the rest of `Upstream.*` at the same time.  We do not need it.

## 2. The polynomial with its coefficients

**What.**  The Bernstein polynomials are sums over the basis b n k, defined by a recursion on the degree.  We need them as
a₀ + a₁ y + … + a_n yⁿ.  With `S n g y = Σ[< suc n ] (λ k → g k * b n k y)` as in `UAT.Poly.Bernstein`:

```agda
coeff   : ℕ → (ℕ → A) → ℕ → A
S-coeff : ∀ n g y → S n g y ≈ Σ[< suc n ] (λ j → coeff n g j * y ^ j)
```

**How.**  The basis satisfies b (n+1) k = (1 − y)·b n k + y·b n (k − 1), so the coefficients follow by the same recursion.  This uses
only the laws of a commutative ring.

**The form we would use**, for f : A → A uniformly continuous on [0, 1] in your one-dimensional sense:

> for every n there are m and a₀, …, a_m with ∣ f x − Σ_{j ≤ m} a_j xʲ ∣ ≤ 1/(n+1) for all x in [0, 1].

If you prefer to take only the move, we can prove this part and send it to you.

## 3. Cauchy's functional equation on a box

**What.**  Let r > 0, and let G : Point → A be uniformly continuous on the box [−r, r]ᵈ, in an Archimedean field.  Suppose
G (x + y) ≈ G x + G y whenever x, y and x + y are in the box.  Then G is linear there: with eᵢ the i-th unit vector,

> G x ≈ Σ_{i < d} (r⁻¹ · G (r eᵢ)) · xᵢ for all x in the box.

**How.**  In one variable, additivity gives G (q r) ≈ q · G r for rational q in [−1, 1], since every step stays in the box;
uniform continuity and the Archimedean property extend it to the whole interval.  In d variables, split x into its coordinates;
the partial sums stay in the box.  We have not written any of this in Agda.

**Why.**  It is the analytic step of a theorem about learned embeddings (the PAIRS theorem, arXiv:2605.07972): an embedding that
is sufficient for data sets of size 1 and 2 is sufficient for every size.  The rest belongs to `agda-nn` and `qbs`; the last
step is proved in `qbs` (`QBS.Inference.PairsTheorem`).  There is no hurry.

## What we rely on

Three properties of `Data.Real.Abstract` make it usable from `qbs`.  We would be glad if they stayed, and would like to know
before one of them changes:

- it works for a carrier at any universe level, with a setoid equality;
- it imports only the standard library, neither `agda-categories` nor `agda-logic`;
- it mentions no particular type of rationals.

On our side, we still have to prove that our signed values satisfy `IsOrderedHeytingField`, `IsPseudoOrderedLattice` and
`IsArchimedean`.  With those three as hypotheses, `bernstein` already typechecks at our values (tested on 2026-12-24, on
`agda-reals` 16bace1).

`qbs` uses Agda 2.7.0.1, the standard library v2.3 and `agda-categories` v0.3.0.  If you plan to move to newer versions, please
tell us, since one project cannot mix two versions.
