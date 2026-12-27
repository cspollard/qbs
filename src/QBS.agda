{-# OPTIONS --safe --without-K #-}

-- Quasi-Borel spaces in Agda: an overview of the library, one section per area.  The imports below are qualified
-- (`import M as N`), so this module exports nothing; it is the reading order, and checking it checks the main entry
-- points.  One line per module: `docs/Modules.md`; the public names: `docs/Interface.md`; how the layers fit
-- together: `docs/Architecture.md`; a task-oriented tour: `docs/Guide.md`.
--
-- The library follows Heunen, Kammar, Staton and Yang, *A Convenient Category for Higher-Order Probability Theory*
-- (arXiv:1701.02547).  A quasi-Borel space is a set X with a class of "random elements" R → X, for a type R of random
-- sources.  The quasi-Borel spaces over a fixed `RandomSource S` form a category `QBSCat S`.  Probability lives in a
-- monad on that category.  The library states what a probability monad is once, abstractly, and builds two models.
--
--   Abstract layer   `QBSCat S` is complete, cocomplete and cartesian closed, for every random source S, with no
--                    hypotheses.  `ProbabilityInterface` and `StatisticalInterface` describe the measure monads;
--                    `IsQBSLike` and `IsStatisticalQBSLike` bundle them with the category.
--   Discrete model   R = ℕ; measures are weighted countable families over a complete semiring (Boolean, Viterbi,
--                    ℕ∞, additive [0,∞]); the instance is generic in the semiring and has no hypotheses on the monads.
--   Continuous model R = Cantor space 2^ℕ; measures are Daniell functionals on the measurable functions, built up
--                    from the Borel σ-algebra; it has the fair coin, the uniform distribution and the s-finite monad.
--                    It assumes excluded middle (`lem`, `lem₁`) as module parameters (`docs/Classical.md`).
--   Inference        Bayesian and frequentist statistics, stated over the abstract interface or the discrete model, and
--                    in the continuous model, likelihoods of Poisson processes.
--   Examples         programs in `do`-notation, Bayes' rule, conditioning, a Poisson counting experiment.
--
-- Start with `Example.Program` for a program that runs, or with `IsStatisticalQBSLike` for the abstract statement.
module QBS where

------------------------------------------------------------------------
-- The category of quasi-Borel spaces

-- A random source (the "reals" R, measurable maps R → R, measurable countable partitions), quasi-Borel spaces over it,
-- and their homs.
import QBS.Core as Core

-- `QBSCat S` as an agda-categories `Category`.
import QBS.Category as Category

-- Finite and then all small limits, finite and then all small colimits.
import QBS.Limits as Limits
import QBS.Colimits as Colimits
import QBS.Complete as Complete

-- Function spaces, and the canonical `CartesianClosed (QBSCat S)`.
import QBS.Exponential as Exponential

-- The space ℛQ of random sources: random elements of X are exactly the maps ℛQ ⇒ X.
import QBS.Probes as Probes

------------------------------------------------------------------------
-- Probability and soft conditioning, abstractly

-- `ProbabilityInterface`: a commutative strong monad T on a cartesian closed category with a probe object ℛ, whose
-- global elements `measure μ : 1 ⇒ T ℛ` are the probability measures on ℛ, with Fubini over a splitting ℛ ≅ ℛ × ℛ.
import QBS.Probability as Probability

-- `ProbMonad CC` (`CommMonad`): a commutative monad on a cartesian closed category.  `StrongPoint`: its strength at
-- global elements, generic over any such monad.
import QBS.CommMonad as CommMonad
import QBS.StrongPoint as StrongPoint

-- `StatisticalInterface`: weights (`Weights`, a commutative monoid with zero), a measure monad with `score`, countable sums and
-- scaling, and `normalize : M X ⇒ Prob X + 1`.  `StatisticalLemmas` has bind linear in the measure.
import QBS.Statistical as Statistical
import QBS.StatisticalLemmas as StatisticalLemmas

-- `IsQBSLike` and `IsStatisticalQBSLike`: the minimal structure for probability the QBS way, and for soft conditioning;
-- `Instance` gives them for `QBSCat S` from the monads.
import QBS.IsQBSLike as IsQBSLike
import QBS.IsStatisticalQBSLike as IsStatisticalQBSLike
import QBS.Instance as Instance

------------------------------------------------------------------------
-- The discrete model (R = ℕ)

-- Complete semirings, the weight classes (probability, sub-probability, all measures), and the measure monad over them.
import QBS.Model.Semiring as Semiring
import QBS.Model.WeightClasses as WeightClasses
import QBS.Model.Monad as Monad

-- The model of `ProbabilityInterface` and `StatisticalInterface`, and the packaged `IsStatisticalQBSLike`.
import QBS.Model.ProbInstance as ProbInstance
import QBS.Model.StatWeights as StatWeights
import QBS.Model.StatNormalize as StatNormalize
import QBS.Model.StatInstance as StatInstance
import QBS.Model.Discrete as Discrete

-- Concrete weights: Boolean (possibility), Viterbi (max, ×), and the additive extended non-negative reals.
import QBS.Model.Instances as Instances

-- Sub-probability measures: soft conditioning that discards runs.
import QBS.Model.SubProb as SubProb

------------------------------------------------------------------------
-- The continuous model (R = Cantor space)

-- Cantor space with its Borel σ-algebra is a random source; quasi-Borel spaces over it are those of HKSV.
import QBS.Borel.Source as BorelSource
import QBS.Borel.Category as BorelCategory

-- The extended non-negative reals as lower cuts of ℚ; Daniell functionals; the Riesz–Daniell correspondence between
-- them and σ-additive Borel measures.
import QBS.Analysis.LowerReals as LowerReals
import QBS.Analysis.Measure as Measure
import QBS.Analysis.Riesz as Riesz

-- Integrals of unbounded functions, with Tonelli and Fubini.
import QBS.Analysis.Lebesgue as Lebesgue
import QBS.Analysis.Tonelli as Tonelli
import QBS.Analysis.Tensor as Tensor

-- The probability monad over Cantor space, packaged as an `IsQBSLike`.
import QBS.Continuous.Monad as ContinuousMonad
import QBS.Continuous.ProbInstance as ContinuousProbInstance
import QBS.Continuous.RealModel as RealModel

-- The s-finite measure monad and its `StatisticalInterface`.
import QBS.Continuous.SFinite as SFinite
import QBS.Continuous.SFiniteStat as SFiniteStat

-- The fair coin, and the uniform distribution on [0,1] with its mean, second moment, variance and CDF.
import QBS.Continuous.FairCoin as FairCoin
import QBS.Continuous.Uniform as Uniform
import QBS.Continuous.UniformMean as UniformMean
import QBS.Continuous.UniformCDF as UniformCDF
import QBS.Continuous.UniformVariance as UniformVariance

-- The KL divergence between two members of an exponential family, and convexity of the log-partition.
import QBS.Continuous.ExpFamilyKL as ExpFamilyKL
-- The member of the family with matching moments is the closest one in KL divergence.
import QBS.Continuous.ExpFamilyProj as ExpFamilyProj
-- A sup-norm error ε in the exponent gives KL divergence at most ε, or 2ε before normalisation.
import QBS.Continuous.ExpSieve as ExpSieve
-- Bounded statistics on a probability base: every parameter has a member; item 62 with no side conditions.
import QBS.Continuous.ExpFamilyBdd as ExpFamilyBdd
-- The polynomial exponential families on [0,1], against the uniform law.
import QBS.Continuous.ExpFamilyPoly as ExpFamilyPoly
-- KL approximation of densities by polynomial families, conditional on uniform polynomial approximation; the library in
-- reals/ (it needs agda-reals) removes the condition for uniformly continuous log-densities.
import QBS.Continuous.ExpFamilyDense as ExpFamilyDense
-- The points of [0,1] as signed values, and uniform continuity of tests on [0,1].
import QBS.Continuous.UnitPoint as UnitPoint
import QBS.Continuous.UniformTest as UniformTest
-- The Gaussian family at every η: partition e^{η²/2} Z(0), mean η, members translates of the standard Gaussian.
import QBS.Continuous.ExpFamilyGauss as ExpFamilyGauss
-- KL(P_η₁ ‖ P_η₂) = (η₂ − η₁)²/2 in the Gaussian family.
import QBS.Continuous.ExpFamilyGaussFin as ExpFamilyGaussFin
import QBS.Continuous.ExpFamilyKLOneAlg as ExpFamilyKLOneAlg
import QBS.Continuous.ExpFamilyKLOne as ExpFamilyKLOne
import QBS.Continuous.ExpFamilyGaussKL as ExpFamilyGaussKL
-- The members are N(η, 1); KL(N(μ,1) ‖ N(0,1)) = μ²/2.
import QBS.Inference.GaussExpFamily as GaussExpFamily
-- Exp(λ) is a member of the exponential family for every rate 0 < λ < ∞.
import QBS.Continuous.ExpFamilyRate as ExpFamilyRate
-- An embedder of which the statistic is an affine function is sufficient at every sample size.
import QBS.Inference.PairsTheorem as PairsTheorem
-- Two samples have equal posteriors under every prior exactly when their log-likelihood ratios agree.
import QBS.Inference.PosteriorContrast as PosteriorContrast

-- A nuisance parameter beside the parameter of interest: marginal posteriors, profile likelihood ratios, and the case
-- of an exponential family.  The statements are types in `NuisanceStatements`.
import QBS.Inference.NuisanceStatements as NuisanceStatements
import QBS.Inference.Nuisance as Nuisance
import QBS.Inference.NuisanceProfile as NuisanceProfile
import QBS.Inference.NuisanceExpFamily as NuisanceExpFamily
import QBS.Inference.NuisanceExample as NuisanceExample
-- What an embedding is sufficient for, by what its head learns, with an instance of every hypothesis.
import QBS.Inference.HeadsStatements as HeadsStatements
import QBS.Inference.Heads as Heads
import QBS.Inference.HeadsExample as HeadsExample
import QBS.Inference.EmbeddingSize as EmbeddingSize

------------------------------------------------------------------------
-- Poisson processes (continuous model)

-- One import for the names below: `open import QBS.Poisson`, `open Poisson lem₁`.
import QBS.Poisson as Poisson

-- Finite sequences, the exponential measure `ExpM μ = Σₙ μⁿ/n!`, and the Poisson process with its likelihood.
import QBS.Continuous.ListQ as ListQ
import QBS.Continuous.ListEntries as ListEntries
import QBS.Continuous.ExpMeasure as ExpMeasure
import QBS.Continuous.PoissonProcess as PoissonProcess

-- The same as kernels in a parameter.
import QBS.Continuous.PoissonKernel as PoissonKernel

-- Splitting by side, restriction to a set and to the cells of a partition, superposition.
import QBS.Continuous.PoissonSplit as PoissonSplit
import QBS.Continuous.PoissonRestrict as PoissonRestrict
import QBS.Continuous.PoissonSelect as PoissonSelect
import QBS.Continuous.PoissonPartition as PoissonPartition
import QBS.Continuous.PoissonSuper as PoissonSuper

-- Campbell's formulas for the mean and covariance of sums over the process, and the rationals among the signed values.
import QBS.Continuous.Campbell as Campbell
import QBS.Continuous.RationalSigned as RationalSigned
-- The signed values are an ordered field with a lattice: total order, strict order, inverses, Archimedean property.
import QBS.Continuous.SignedOrderTotal as SignedOrderTotal
import QBS.Continuous.SignedLattice as SignedLattice
import QBS.Continuous.SignedField as SignedField

------------------------------------------------------------------------
-- Inference

-- Bayesian inference: posterior, sequential updating, evidence, the Bernoulli model.
import QBS.Inference.Bayesian as Bayesian
import QBS.Inference.CoinBias as CoinBias

-- Frequentist inference: experiments, statistics, bias, variance, mean squared error; estimation from uniform draws.
import QBS.Inference.Frequentist as Frequentist
import QBS.Inference.UniformExperiment as UniformExperiment

-- The likelihood of a parameter given the points of a Poisson process; the law of the number of points and of the
-- counts in bins.
import QBS.Inference.PoissonLikelihood as PoissonLikelihood
import QBS.Inference.PoissonDist as PoissonDist
import QBS.Inference.PoissonBinned as PoissonBinned

------------------------------------------------------------------------
-- Examples

-- Probabilistic programs in `do`-notation, Bayes' rule, and conditioning.
import QBS.Example.Program as Program
import QBS.Example.Bayes as Bayes
import QBS.Example.Conditioning as Conditioning
import QBS.Example.HardConditioning as HardConditioning

-- A counting experiment with signal and background, unbinned and binned.
import QBS.Example.PoissonModel as PoissonModel

-- Copy-and-paste set-ups for the imports each kind of result needs.
import QBS.Example.Recipes as Recipes
