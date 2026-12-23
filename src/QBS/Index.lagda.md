<!--
```agda
{-# OPTIONS --safe --without-K #-}

-- The landing page of the HTML documentation: what the library is, how to read it, and the headline results.  The code
-- blocks import the modules and names the prose talks about, so Agda checks those links.  `make html` renders this file
-- with pandoc to `html/index.html`.
module QBS.Index where
```
-->

# Quasi-Borel spaces in Agda

A library about probability for programs that may take other programs as arguments, following Heunen, Kammar, Staton
and Yang, [*A Convenient Category for Higher-Order Probability Theory*](https://arxiv.org/abs/1701.02547).  It is
checked with `--safe --without-K` and has no postulates.  Where classical logic is needed, excluded middle is an
explicit argument (called `lem` or `lem₁`) of the module or theorem.

[Source code](https://github.com/cspollard/qbs) ·
[Guide](https://github.com/cspollard/qbs/blob/main/docs/Guide.md) (task by task) ·
[Interface](https://github.com/cspollard/qbs/blob/main/docs/Interface.md) (the public names) ·
[All modules](Everything.html)

## What is here

**Quasi-Borel spaces.**  A quasi-Borel space is a set together with a chosen class of "random elements": functions into
it from a fixed source of randomness.  A morphism is a function that preserves them.  The source is a parameter of the
library.  See [Core](QBS.Core.html) and [the category](QBS.Category.html).

```agda
open import QBS.Core using (RandomSource; QBS; Hom)
open import QBS.Category using (QBSCat)
```

**Lower reals.**  Values such as masses and integrals lie in [0, ∞].  A value is a
[lower cut](QBS.Analysis.LowerReals.html) of the rationals.  The complete semiring structure on these cuts uses
excluded middle.

```agda
open import QBS.Analysis.LowerReals using (Cut; LowerRealsOmega)
```

**Probability interfaces.**  [`ProbabilityInterface`](QBS.Probability.html) says what a monad of probability measures
on a cartesian closed category must provide.  [`StatisticalInterface`](QBS.Statistical.html) adds soft conditioning: a
larger monad of measures with `score` and normalisation.  [`IsQBSLike`](QBS.IsQBSLike.html) and
[`IsStatisticalQBSLike`](QBS.IsStatisticalQBSLike.html) bundle them with the structure a program needs.

```agda
open import QBS.Probability using (ProbabilityInterface)
open import QBS.Statistical using (StatisticalInterface)
open import QBS.IsQBSLike using (IsQBSLike)
open import QBS.IsStatisticalQBSLike using (IsStatisticalQBSLike)
```

## Headline results

### The category and its two models

- For every random source, the category of quasi-Borel spaces has all small limits and colimits
  ([Complete](QBS.Complete.html)) and is cartesian closed ([Exponential](QBS.Exponential.html)).  No classical
  assumption is used.
- **Discrete model** (the source is ℕ): for any normalisable complete semiring of weights, the category satisfies the
  whole statistical interface ([Model.Discrete](QBS.Model.Discrete.html)).  The
  [Boolean, Viterbi and [0, ∞] weights](QBS.Model.Instances.html) each need excluded middle.
- **Continuous model** (the source is Cantor space, infinite sequences of bits): assuming excluded middle, s-finite
  measures satisfy the statistical interface ([SFiniteStat](QBS.Continuous.SFiniteStat.html)).  An s-finite measure
  is represented by a weighted random element and a probability measure on the source; two are equal when they give
  every test function the same integral.

```agda
open import QBS.Complete using (complete; cocomplete)
open import QBS.Exponential using (cartesianClosed)
open import QBS.Model.Discrete using (discreteStatisticalQBSLike)
open import QBS.Classical using (LEM₀; LEM₁)

module _ (lem : LEM₀) where
  open import QBS.Continuous.SFiniteStat using (module SFiniteStat)
  open SFiniteStat lem using (continuousStat)
```

### Theorems in the continuous model

All of these assume excluded middle.

- **Fair coin.**  Splitting a fair-coin sequence into its even and odd bits gives two independent fair coins: merging
  two independent ones has the same integrals as a single fair coin ([CoinIndep](QBS.Continuous.CoinIndep.html)).
- **Uniform distribution.**  The number u in [0, 1] whose binary digits are fair coin flips has mean ½
  ([Uniform](QBS.Continuous.Uniform.html)), and P(u ≤ t) = t for 0 ≤ t ≤ 1
  ([UniformCDF](QBS.Continuous.UniformCDF.html)).
- **Lebesgue measure.**  An s-finite measure on [0, ∞] that gives each interval [a, b), with a ≤ b finite, the mass
  b − a, and gives the point ∞ mass zero, equals Lebesgue measure ([LebesgueInterval](QBS.Continuous.LebesgueInterval.html)).
- **Dominated convergence.**  For an s-finite measure and test functions into [0, ∞]: if hₙ converges pointwise to f,
  every hₙ is at most g, and the integral of g is bounded by a natural number, then the integrals of hₙ converge to
  that of f ([Dominated](QBS.Continuous.Dominated.html)).
- **Standard Gaussian.**  A probability measure on the real line, defined by the symmetrised density e^(−x²/2) and
  normalised without any value for π, has mean 0, second moment 1 and variance 1
  ([GaussReal](QBS.Inference.GaussReal.html)).
- **Estimators.**  Take n independent observations with a common law, and a signed test f which under that law has
  mean m and variance s (f and f² integrable).  Write fᵢ for f of the i-th observation and Sₙ for Σfᵢ.  Then Sₙ has
  expectation n·m and variance n·s, and n·Σfᵢ² − Sₙ² has expectation (n² − n)·s: the sample mean and sample variance
  are unbiased, stated without division ([IIDLaw](QBS.Inference.IIDLaw.html)).
- **Weak law of large numbers.**  Under the same hypotheses with n ≥ 1, let χ be a test function with
  (nε)²·χ ≤ (Sₙ − n·m)² everywhere.  Then n·ε²·E[χ] ≤ s.  The intended χ is the indicator of
  |Sₙ − n·m| ≥ nε ([IIDLaw](QBS.Inference.IIDLaw.html)).
- **Gibbs' inequality.**  Let Q be an s-finite measure of total mass 1 and p a density with ∫ p dQ = 1.  Then the
  Kullback–Leibler divergence of p·Q from Q is non-negative ([KLDiv](QBS.Continuous.KLDiv.html)).
- **Likelihood of a Poisson process.**  Let ρ be an s-finite measure and g a density.  The Poisson process with
  intensity g·ρ, a measure on finite sequences, has density e^(−∫g dρ)·∏g(xᵢ) against the exponential measure
  Σ ρⁿ/n! of ρ ([PoissonProcess](QBS.Continuous.PoissonProcess.html)).  A
  [worked example](QBS.Example.PoissonModel.html) treats a counting experiment unbinned and binned.

```agda
module _ (lem₁ : LEM₁) where
  open import QBS.Continuous.CoinIndep using (module CoinIndep)
  open CoinIndep lem₁ using (fairCoin-indep)
  open import QBS.Continuous.Uniform using (module Uniform)
  open Uniform lem₁ using (uniform; ∫-uniform-id)
  open import QBS.Continuous.UniformCDF using (module UniformCDF)
  open UniformCDF lem₁ using (cdf)
  open import QBS.Continuous.LebesgueInterval using (module LebesgueInterval)
  open LebesgueInterval lem₁ using (leb-unique)
  open import QBS.Continuous.Dominated using (module Dominated)
  open Dominated lem₁ using (dct)
  open import QBS.Inference.GaussReal using (module GaussReal)
  open GaussReal lem₁ using (gaussR; E-atᴵ-X; E-atᴵ-X²; var-gaussR)
  open import QBS.Inference.IIDLaw using (module IIDLaw)
  open IIDLaw lem₁ using (iid-mean; iid-var; iid-ss; iid-weak-law)
  open import QBS.Continuous.KLDiv using (module KLDiv)
  open KLDiv lem₁ using (KL-nonneg)
  open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
  open PoissonProcess lem₁ using (PPP; L; PPP-likelihood)
  open import QBS.Example.PoissonModel using (module PoissonModel)
  open PoissonModel lem₁ using (module Model)
```

## How to read the library

- To see a program run, start with [Example.Program](QBS.Example.Program.html).
  [Example.Recipes](QBS.Example.Recipes.html) has the imports to copy for each kind of result.
- [The overview module](QBS.html) lists the main modules area by area, in reading order.
- Every module begins with a comment that says what it proves and how.  Names in the code are links to their
  definitions.

```agda
import QBS
open import QBS.Example.Program
open import QBS.Example.Recipes
```
