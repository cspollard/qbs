{-# OPTIONS --safe --without-K #-}

-- A nuisance parameter in an exponential family (plan 07, "Nuisance parameters").  The parameter space is Θ × Ψ, with natural
-- parameters η, log-partition A and data likelihoods `likData` (`ExpFamilyPost.Posteriors`; μΘ is its base measure, on which
-- the likelihood does not depend).  For samples t, t′ of the same size:
--   * `sums-contrast`: equal sums `sumV` of the statistics give `PosteriorContrast.SameContrast`;
--   * `contrast-proportional`: SameContrast gives jointly `Proportional` likelihoods;
--   * `contrast-marginal-lik`: hence proportional marginal likelihoods under every nuisance prior ρ;
--   * `contrast-marginal`: hence the same marginal posterior under every joint prior;
--   * `contrast-profile`: hence the same profile likelihood ratios.
-- The statements are the types `ContrastProportional`, `ContrastMarginalLik`, `ContrastMarginal`, `ContrastProfile`.
-- Route: with θ₀ a point of Θ × Ψ (the base measure has one, `PosteriorContrast.point`), `PosteriorContrastAlg.shift-expo`
-- says that the two exponents differ by d = ⟨Σ t − Σ t′, η(θ₀)⟩ at every parameter, so the likelihoods have the ratio e^d,
-- which is positive and finite (`ExpWeight.expW-pos`, `expW-fin`); then `Nuisance.joint-marginal-lik`, `joint-marginal` and
-- `NuisanceProfile.joint-profile`.
module QBS.Inference.NuisanceExpFamily where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.PosteriorContrastAlg using (module PosteriorContrastAlg)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceProfile using (module NuisanceProfile)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

module NuisanceExpFamily (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; trans; sym; *-cong)
  open Bounded A using (Sg; signedRing; _+S_; -S_; _≃_)
  open SgLinAlg signedRing using (Vec; _≈V_; _·_; Σ-cong)
  open ExpFamAlg signedRing using (sumV)
  open ExpFamilyPostAlg signedRing using (expo)
  open PosteriorContrastAlg signedRing using (shift-expo)
  open SignedTest lem₁ using (SgT; FinT; FinTs)
  open SFinite lem using (module C; XW; TQ)
  open C using (Pre)
  open ExpWeight lem₁ using (expW; atSg; expW-cong; expW-+; expW-pos; expW-fin)
  open ExpFamilyPost lem₁ using (module Posteriors)
  open PosteriorContrast lem₁ using (SameContrast; ηAt; point)
  open Nuisance lem₁ using (joint-marginal; joint-marginal-lik)
  open NuisanceProfile lem₁ using (joint-profile)
  open NuisanceStatements lem₁
  open Hom

  private
    module R = CommutativeRing signedRing

  module _
      {Θ Ψ : QBS S}
      {k : ℕ}
      (η : Fin k → SgT (_×Q_ S Θ Ψ))
      (A-stat : SgT (_×Q_ S Θ Ψ))
      (finη : FinTs η)
      (finA : FinT A-stat) where

    private
      ΘΨ = _×Q_ S Θ Ψ
      module P (μΘ : Pre (XW ΘΨ)) = Posteriors {ΘΨ} μΘ η A-stat finη finA

      Contrast : ∀ {N} → (Fin N → Vec k) → (Fin N → Vec k) → Set₁
      Contrast = SameContrast {ΘΨ} η A-stat finη finA

      ηθ : Setoid.Carrier (QBS.Carrier ΘΨ) → Vec k
      ηθ = ηAt {ΘΨ} η A-stat finη finA

    -- the statements
    ContrastProportional ContrastMarginalLik ContrastMarginal ContrastProfile : Set₁
    ContrastProportional = ∀ {N} (μΘ : Pre (XW ΘΨ)) (t t′ : Fin N → Vec k) → Contrast t t′ →
      Proportional {ΘΨ} (P.likData μΘ t) (P.likData μΘ t′)
    ContrastMarginalLik = ∀ {N} (μΘ : Pre (XW ΘΨ)) (t t′ : Fin N → Vec k) → Contrast t t′ → ∀ (ρ : Hom S Θ (TQ Ψ)) →
      Proportional {Θ} (marginalLik ρ (P.likData μΘ t)) (marginalLik ρ (P.likData μΘ t′))
    ContrastMarginal = ∀ {N} (μΘ : Pre (XW ΘΨ)) (t t′ : Fin N → Vec k) → Contrast t t′ → ∀ (μ : Pre (XW ΘΨ)) →
      SameMarginal {Θ} {Ψ} μ (P.likData μΘ t) (P.likData μΘ t′)
    ContrastProfile = ∀ {N} (μΘ : Pre (XW ΘΨ)) (t t′ : Fin N → Vec k) → Contrast t t′ →
      SameProfile {Θ} {Ψ} (P.likData μΘ t) (P.likData μΘ t′)

    sums-contrast : ∀ {N} (t t′ : Fin N → Vec k) → sumV t ≈V sumV t′ → Contrast t t′
    sums-contrast t t′ e θ₀ θ₁ = R.+-cong {sumV t · ηθ θ₀} {sumV t′ · ηθ θ₀} {sumV t′ · ηθ θ₁} {sumV t · ηθ θ₁}
      (dot (sumV t) (sumV t′) e (ηθ θ₀)) (dot (sumV t′) (sumV t) (λ i → R.sym (e i)) (ηθ θ₁))
      where
        dot : ∀ x y → x ≈V y → ∀ v → x · v ≃ y · v
        dot x y h v = Σ-cong k (λ i → R.*-cong (h i) R.refl)

    private
      -- the exponent of the likelihood, ⟨Σ t, η(θ)⟩ − N A(θ)
      ex : ∀ {N} → (Fin N → Vec k) → Setoid.Carrier (QBS.Carrier ΘΨ) → Sg
      ex {N} t θ = expo (sumV t) N (ηθ θ) (atSg A-stat finA θ)

      lik-at : ∀ {N} μΘ (t : Fin N → Vec k) θ → map (P.likData μΘ t) ⟨$⟩ θ ≈ expW (ex t θ)
      lik-at {N} μΘ t θ = trans (P.likData-factor μΘ t θ) (P.priorWeight-at μΘ (sumV t) N θ)

    contrast-proportional : ContrastProportional
    contrast-proportional {N} μΘ t t′ h = expW d , (expW-pos d , expW-fin d) , λ θ →
      trans (lik-at μΘ t θ) (trans (expW-cong {ex t θ} {d +S ex t′ θ}
          (shift-expo N (sumV t) (sumV t′) (ηθ θ₀) (ηθ θ) (atSg A-stat finA θ) (h θ₀ θ)))
        (trans (expW-+ d (ex t′ θ)) (*-cong (OmegaSemiring.refl A {expW d}) (sym (lik-at μΘ t′ θ)))))
      where
        θ₀ = point {ΘΨ} μΘ
        d = sumV t · ηθ θ₀ +S -S (sumV t′ · ηθ θ₀)

    contrast-marginal-lik : ContrastMarginalLik
    contrast-marginal-lik μΘ t t′ h ρ = joint-marginal-lik {Θ} {Ψ} (P.likData μΘ t) (P.likData μΘ t′)
      (contrast-proportional μΘ t t′ h) ρ

    contrast-marginal : ContrastMarginal
    contrast-marginal μΘ t t′ h μ = joint-marginal {Θ} {Ψ} (P.likData μΘ t) (P.likData μΘ t′)
      (contrast-proportional μΘ t t′ h) μ

    contrast-profile : ContrastProfile
    contrast-profile μΘ t t′ h = joint-profile {Θ} {Ψ} (P.likData μΘ t) (P.likData μΘ t′) (contrast-proportional μΘ t t′ h)
