{-# OPTIONS --safe --without-K #-}

-- Statements about a nuisance parameter ψ beside the parameter of interest θ, as types (plan 07, "Nuisance parameters").
-- A likelihood is a weight ℓ(θ, ψ) with values in [0, ∞] on Θ × Ψ, for one data set; ℓ and ℓ′ belong to two data sets.
--   * `Proportional ℓ ℓ′`: ℓ = c ℓ′ with 0 < c < ∞, "the two data sets are equivalent for (θ, ψ) jointly";
--   * `marginalPosterior μ ℓ`: the posterior ℓ · μ under a joint prior μ, pushed forward to Θ (not normalised);
--     `SameMarginal μ ℓ ℓ′`: the normalised ones agree, for all normalisers;
--   * `marginalLik ρ ℓ` (θ ↦ ∫ ℓ(θ, ψ) dρ(θ)(ψ)) for a nuisance prior ρ, which may depend on θ;
--   * `IsProfile ℓ P`: P θ = sup_ψ ℓ(θ, ψ);  `SameProfile ℓ ℓ′`: the profile likelihood ratios P θ₀ / P θ₁ agree, written
--     P θ₀ · P′ θ₁ = P θ₁ · P′ θ₀ (`SameRatio`);  `SameNormalisedProfile`: so do P θ / sup P;
--   * `Charged ρ ℓ`: every value of ℓ(θ, ·) is nearly reached on a set of positive ρ(θ)-mass.  It holds if ρ(θ) has full
--     support and ℓ(θ, ·) is continuous, or if ρ(θ) has an atom at every ψ.
-- The theorems, each a type here and a proof in `Nuisance*`:
--   * `JointMarginal`, `JointProfile`: equivalent jointly ⇒ the same marginal posterior under every prior, and the same profile;
--   * `MarginalDensity`: the marginal posterior under π ⋉ ρ is marginalLik · π;
--   * `PosteriorRatio`: equal marginal posteriors under the priors (δ_θ₀ + δ_θ₁) ⋉ ρ give equal ratios of marginalLik;
--   * `MarginalProfile`: if for infinitely many m the data sets repeated m times have equal ratios of marginalLik, for one ρ, then
--     the profile likelihood ratios agree;
--   * `ApproxMarginal`, `ApproxProfile`: if ℓ and ℓ′ are within a factor K, ratios are within K².
module QBS.Inference.NuisanceStatements where

open import Data.Nat.Base using (ℕ; zero; suc) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)

module NuisanceStatements (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _*_; 1#)
  open Weights lem using (WQ; constW)
  open Bounded A using (Bnd)
  open SignedLog lem₁ using (PosQ)
  open SFinite lem using (module C; XW; TQ; _≈ᴹ_; ∫ᴹ; mapM)
  open SFiniteIncl lem using (ιPre)
  open SFiniteNorm lem using (massP; normPre)
  open SFiniteReweight lem using (reweightPre; mulH)
  open CondIID lem₁ using (jointM; inner)
  open PosteriorContrast lem₁ using (pairPrior)
  open C using (Pre)
  open Hom

  Pt : QBS S → Set₁
  Pt X = Setoid.Carrier (QBS.Carrier X)

  -- a value in (0, ∞)
  Positive : Cut → Set₁
  Positive c = PosQ c × Bnd c

  Proportional : ∀ {X : QBS S} → Hom S X WQ → Hom S X WQ → Set₁
  Proportional {X} v w = Σ Cut (λ c → Positive c × (∀ x → map v ⟨$⟩ x ≈ c * (map w ⟨$⟩ x)))

  -- v and w are within a factor K
  Within : ∀ {X : QBS S} → Cut → Hom S X WQ → Hom S X WQ → Set₁
  Within {X} K v w = ∀ x → (map v ⟨$⟩ x ≤ K * (map w ⟨$⟩ x)) × (map w ⟨$⟩ x ≤ K * (map v ⟨$⟩ x))

  -- ℓᵐ, the likelihood of the data repeated m times
  pow : ∀ {X : QBS S} → ℕ → Hom S X WQ → Hom S X WQ
  pow {X} zero v = constW {X} 1#
  pow {X} (suc m) v = mulH {X} v (pow {X} m v)

  IsSup : {I : Set₁} → (I → Cut) → Cut → Set₁
  IsSup f s = (∀ i → f i ≤ s) × (∀ b → (∀ i → f i ≤ b) → s ≤ b)

  -- P θ₀ / P θ₁ = P′ θ₀ / P′ θ₁
  SameRatio : {I : Set₁} → (I → Cut) → (I → Cut) → Set₁
  SameRatio P P′ = ∀ θ₀ θ₁ → P θ₀ * P′ θ₁ ≈ P θ₁ * P′ θ₀

  module _ {Θ Ψ : QBS S} where
    private
      ΘΨ = _×Q_ S Θ Ψ

    Lik : Set₁
    Lik = Hom S ΘΨ WQ

    --------------------------------------------------------------------------
    -- the marginal posterior

    marginalPosterior : Pre (XW ΘΨ) → Lik → Pre (XW Θ)
    marginalPosterior μ ℓ = mapM {ΘΨ} {Θ} (fstQ S) (reweightPre {ΘΨ} ℓ μ)

    SameMarginal : Pre (XW ΘΨ) → Lik → Lik → Set₁
    SameMarginal μ ℓ ℓ′ = ∀ n n′ (hn : massP {Θ} (marginalPosterior μ ℓ) * n ≈ 1#)
      (hn′ : massP {Θ} (marginalPosterior μ ℓ′) * n′ ≈ 1#) →
      _≈ᴹ_ {Θ} (ιPre {Θ} (normPre {Θ} (marginalPosterior μ ℓ) n hn)) (ιPre {Θ} (normPre {Θ} (marginalPosterior μ ℓ′) n′ hn′))

    marginalLik : Hom S Θ (TQ Ψ) → Lik → Hom S Θ WQ
    marginalLik ρ ℓ = inner {Θ} {Ψ} ρ ℓ

    marg : Hom S Θ (TQ Ψ) → Lik → Pt Θ → Cut
    marg ρ ℓ θ = map (marginalLik ρ ℓ) ⟨$⟩ θ

    --------------------------------------------------------------------------
    -- the profile

    IsProfile : Lik → (Pt Θ → Cut) → Set₁
    IsProfile ℓ P = ∀ θ → IsSup (λ ψ → map ℓ ⟨$⟩ (θ , ψ)) (P θ)

    SameProfile : Lik → Lik → Set₁
    SameProfile ℓ ℓ′ = ∀ P P′ → IsProfile ℓ P → IsProfile ℓ′ P′ → SameRatio P P′

    -- P θ / sup P
    SameNormalisedProfile : Lik → Lik → Set₁
    SameNormalisedProfile ℓ ℓ′ = ∀ P P′ G G′ → IsProfile ℓ P → IsProfile ℓ′ P′ → IsSup P G → IsSup P′ G′ →
      ∀ θ → P θ * G′ ≈ P′ θ * G

    Charged : Hom S Θ (TQ Ψ) → Lik → Set₁
    Charged ρ ℓ = ∀ θ ψ q → 0ℚᵘ < q → Cut.mem (map ℓ ⟨$⟩ (θ , ψ)) q →
      Σ (Hom S Ψ WQ) (λ U → (∀ ψ′ → map U ⟨$⟩ ψ′ ≤ 1#) ×
        (∀ ψ′ → PosQ (map U ⟨$⟩ ψ′) → Cut.mem (map ℓ ⟨$⟩ (θ , ψ′)) q) × PosQ (∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) U))

    --------------------------------------------------------------------------
    -- the theorems

    JointMarginal : Set₁
    JointMarginal = ∀ ℓ ℓ′ → Proportional {ΘΨ} ℓ ℓ′ → ∀ μ → SameMarginal μ ℓ ℓ′

    JointMarginalLik : Set₁
    JointMarginalLik = ∀ ℓ ℓ′ → Proportional {ΘΨ} ℓ ℓ′ → ∀ ρ → Proportional {Θ} (marginalLik ρ ℓ) (marginalLik ρ ℓ′)

    MarginalDensity : Set₁
    MarginalDensity = ∀ π ρ ℓ → _≈ᴹ_ {Θ} (marginalPosterior (jointM {Θ} {Ψ} π ρ) ℓ) (reweightPre {Θ} (marginalLik ρ ℓ) π)

    ProfileExists : Set₁
    ProfileExists = ∀ ℓ → Σ (Pt Θ → Cut) (IsProfile ℓ)

    JointProfile : Set₁
    JointProfile = ∀ ℓ ℓ′ → Proportional {ΘΨ} ℓ ℓ′ → SameProfile ℓ ℓ′

    ProfileNormalised : Set₁
    ProfileNormalised = ∀ ℓ ℓ′ → SameProfile ℓ ℓ′ → SameNormalisedProfile ℓ ℓ′

    PosteriorRatio : Set₁
    PosteriorRatio = ∀ ρ ℓ ℓ′ → (∀ θ → Positive (marg ρ ℓ θ)) → (∀ θ → Positive (marg ρ ℓ′ θ)) →
      (∀ θ₀ θ₁ → SameMarginal (jointM {Θ} {Ψ} (pairPrior {Θ} θ₀ θ₁) ρ) ℓ ℓ′) → SameRatio (marg ρ ℓ) (marg ρ ℓ′)

    -- ρ(θ) finite; the likelihoods may be unbounded, with P θ = ∞
    MarginalProfile : Set₁
    MarginalProfile = ∀ ρ ℓ ℓ′ → (∀ θ → Bnd (massP {Ψ} (map ρ ⟨$⟩ θ))) →
      Charged ρ ℓ → Charged ρ ℓ′ →
      (∀ M → Σ ℕ (λ m → M ≤ℕ m × SameRatio (marg ρ (pow {ΘΨ} m ℓ)) (marg ρ (pow {ΘΨ} m ℓ′)))) → SameProfile ℓ ℓ′

    ApproxMarginal : Set₁
    ApproxMarginal = ∀ K ℓ ℓ′ → Within {ΘΨ} K ℓ ℓ′ → ∀ ρ θ₀ θ₁ →
      marg ρ ℓ θ₀ * marg ρ ℓ′ θ₁ ≤ (K * K) * (marg ρ ℓ θ₁ * marg ρ ℓ′ θ₀)

    ApproxProfile : Set₁
    ApproxProfile = ∀ K ℓ ℓ′ → Within {ΘΨ} K ℓ ℓ′ → ∀ P P′ → IsProfile ℓ P → IsProfile ℓ′ P′ → ∀ θ₀ θ₁ →
      P θ₀ * P′ θ₁ ≤ (K * K) * (P θ₁ * P′ θ₀)
