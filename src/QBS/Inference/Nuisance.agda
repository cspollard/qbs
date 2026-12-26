{-# OPTIONS --safe --without-K #-}

-- A nuisance parameter ψ beside θ: the joint and the marginal posterior (plan 07, "Nuisance parameters").  The statements
-- are the types of `NuisanceStatements`:
--   * `joint-marginal`: jointly proportional likelihoods give the same marginal posterior under every joint prior;
--   * `joint-marginal-lik`: and proportional marginal likelihoods under every nuisance prior ρ;
--   * `marginal-density`: the marginal posterior under π ⋉ ρ is marginalLik · π;
--   * `posterior-ratio`: equal marginal posteriors under the priors (δ_θ₀ + δ_θ₁) ⋉ ρ give equal ratios of marginalLik;
--   * `marg-at`: marginalLik at θ is the integral of ℓ(θ, ·) against ρ(θ);  `∫ᴹ-≤`: the integral is monotone.
-- Route: `PosteriorContrast.reweight-scale`, push along `fstQ` (`∫ᴹ-map`), then `norm-scale`; the inner integral is
-- `SFiniteStrong.∫ᴹ-σ`, a factor depending on θ only comes out by `Product.cmul`, and the joint integral is
-- `CondIID.∫-joint`.  Under the two-point prior the normalised posterior has the weights n m(θ₀), n m(θ₁); a marginal
-- likelihood that takes different values at θ₀, θ₁ is a separating test, so `PosteriorContrast.two-point-weights` and
-- `RatioAlg.ratio` give the ratio; if neither m nor m′ separates, there is nothing to prove.
module QBS.Inference.Nuisance where

open import Data.Empty using (⊥)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.Product using (module Product)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.PosteriorContrastAlg using (module RatioAlg)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

module Nuisance (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open Lebesgue lem using (J-mono)
  open OmegaSemiring A
    using ( _≈_; _≤_; _+_; _*_; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc; distribˡ; *-mono )
  open RatioAlg (OmegaSemiring.commutativeSemiring A) using (ratio)
  module CutR = SetoidReasoning (OmegaSemiring.setoid A)
  open Weights lem using (WQ; constW)
  open SFinite lem using (module C; XW; TQ; ∫ᴹ; ψ; mψ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_)
  open SFiniteStrong lem using (fixH; ∫ᴹ-σ)
  open SFiniteSum lem using (scalePre; ∫ᴹ-scale)
  open SFiniteReweight lem using (reweightPre; mulH; ∫ᴹ-reweight)
  open SFiniteNorm lem using (massP; normPre; ∫-normPre; inv-resp)
  open SFiniteIncl lem using (ιPre)
  open Product lem using (cmul)
  open CondIID lem₁ using (jointM; ∫-joint)
  open PosteriorContrast lem₁
    using (pairPrior; ∫-pairPrior; norm-scale; reweight-scale; two-point-weights; sum-inverse)
  open NuisanceStatements lem₁
  open C using (Pre)
  open C.Pre using (m; α)
  open Hom

  -- the integral is monotone
  ∫ᴹ-≤ : ∀ {X : QBS S} (p : Pre (XW X)) (f g : Hom S X WQ) → (∀ x → map f ⟨$⟩ x ≤ map g ⟨$⟩ x) → ∫ᴹ {X} p f ≤ ∫ᴹ {X} p g
  ∫ᴹ-≤ {X} p f g le = J-mono (m p) {ψ {X} p f} {ψ {X} p g} (mψ {X} p f) (mψ {X} p g)
    (λ r → *-mono (proj₁ (α p ⟨$⟩ r)) (le (proj₂ (α p ⟨$⟩ r))))

  module _ {Θ Ψ : QBS S} where
    private
      ΘΨ = _×Q_ S Θ Ψ

    marg-at : ∀ (ρ : Hom S Θ (TQ Ψ)) (ℓ : Lik {Θ} {Ψ}) θ → marg ρ ℓ θ ≈ ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) (fixH {Θ} {Ψ} θ ℓ)
    marg-at ρ ℓ θ = ∫ᴹ-σ {Θ} {Ψ} θ (map ρ ⟨$⟩ θ) ℓ

    private
      marginal-scale : ∀ (c : Cut) (ℓ ℓ′ : Lik {Θ} {Ψ}) → (∀ x → map ℓ ⟨$⟩ x ≈ c * (map ℓ′ ⟨$⟩ x)) → ∀ μ →
        _≈ᴹ_ {Θ} (marginalPosterior μ ℓ) (scalePre {Θ} c (marginalPosterior μ ℓ′))
      marginal-scale c ℓ ℓ′ e μ f = begin
        ∫ᴹ {Θ} (marginalPosterior μ ℓ) f                   ≈⟨ ∫ᴹ-map {ΘΨ} {Θ} (fstQ S) (reweightPre {ΘΨ} ℓ μ) f ⟩
        ∫ᴹ {ΘΨ} (reweightPre {ΘΨ} ℓ μ) g                  ≈⟨ reweight-scale {ΘΨ} c ℓ ℓ′ μ e g ⟩
        ∫ᴹ {ΘΨ} (scalePre {ΘΨ} c (reweightPre {ΘΨ} ℓ′ μ)) g
          ≈⟨ ∫ᴹ-scale {ΘΨ} c (reweightPre {ΘΨ} ℓ′ μ) g ⟩
        c * ∫ᴹ {ΘΨ} (reweightPre {ΘΨ} ℓ′ μ) g
          ≈⟨ *-cong refl (sym (∫ᴹ-map {ΘΨ} {Θ} (fstQ S) (reweightPre {ΘΨ} ℓ′ μ) f)) ⟩
        c * ∫ᴹ {Θ} (marginalPosterior μ ℓ′) f              ≈⟨ sym (∫ᴹ-scale {Θ} c (marginalPosterior μ ℓ′) f) ⟩
        ∫ᴹ {Θ} (scalePre {Θ} c (marginalPosterior μ ℓ′)) f ∎
        where g = _∘H_ S f (fstQ S)
              open CutR

    joint-marginal : JointMarginal {Θ} {Ψ}
    joint-marginal ℓ ℓ′ (c , _ , e) μ =
      norm-scale {Θ} c (marginalPosterior μ ℓ) (marginalPosterior μ ℓ′) (marginal-scale c ℓ ℓ′ e μ)

    joint-marginal-lik : JointMarginalLik {Θ} {Ψ}
    joint-marginal-lik ℓ ℓ′ (c , cp , e) ρ = c , cp , λ θ → begin
      marg ρ ℓ θ                                              ≈⟨ marg-at ρ ℓ θ ⟩
      ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) (fixH {Θ} {Ψ} θ ℓ)
        ≈⟨ ∫ᴹ-cong {Ψ} (map ρ ⟨$⟩ θ) {fixH {Θ} {Ψ} θ ℓ} {mulH {Ψ} (constW {Ψ} c) (fixH {Θ} {Ψ} θ ℓ′)} (λ y → e (θ , y)) ⟩
      ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) (mulH {Ψ} (constW {Ψ} c) (fixH {Θ} {Ψ} θ ℓ′)) ≈⟨ cmul {Ψ} (map ρ ⟨$⟩ θ) c (fixH {Θ} {Ψ} θ ℓ′) ⟩
      c * ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) (fixH {Θ} {Ψ} θ ℓ′)            ≈⟨ *-cong refl (sym (marg-at ρ ℓ′ θ)) ⟩
      c * marg ρ ℓ′ θ                                         ∎
      where open CutR

    private
      -- under ρ(θ) a function of θ is a constant factor
      inner-fst-factor : ∀ (ρ : Hom S Θ (TQ Ψ)) (ℓ : Lik {Θ} {Ψ}) (f : Hom S Θ WQ) θ →
        marg ρ (mulH {ΘΨ} ℓ (_∘H_ S f (fstQ S))) θ ≈ marg ρ ℓ θ * (map f ⟨$⟩ θ)
      inner-fst-factor ρ ℓ f θ = begin
        marg ρ G θ                                                       ≈⟨ marg-at ρ G θ ⟩
        ∫ᴹ {Ψ} q (fixH {Θ} {Ψ} θ G)
          ≈⟨ ∫ᴹ-cong {Ψ} q {fixH {Θ} {Ψ} θ G} {mulH {Ψ} (constW {Ψ} c) (fixH {Θ} {Ψ} θ ℓ)} (λ y → *-comm _ _) ⟩
        ∫ᴹ {Ψ} q (mulH {Ψ} (constW {Ψ} c) (fixH {Θ} {Ψ} θ ℓ))            ≈⟨ cmul {Ψ} q c (fixH {Θ} {Ψ} θ ℓ) ⟩
        c * ∫ᴹ {Ψ} q (fixH {Θ} {Ψ} θ ℓ)                                  ≈⟨ *-cong refl (sym (marg-at ρ ℓ θ)) ⟩
        c * marg ρ ℓ θ                                                   ≈⟨ *-comm _ _ ⟩
        marg ρ ℓ θ * c                                                   ∎
        where G = mulH {ΘΨ} ℓ (_∘H_ S f (fstQ S))
              c = map f ⟨$⟩ θ
              q = map ρ ⟨$⟩ θ
              open CutR

    marginal-density : MarginalDensity {Θ} {Ψ}
    marginal-density π ρ ℓ f = begin
      ∫ᴹ {Θ} (marginalPosterior μ ℓ) f               ≈⟨ ∫ᴹ-map {ΘΨ} {Θ} (fstQ S) (reweightPre {ΘΨ} ℓ μ) f ⟩
      ∫ᴹ {ΘΨ} (reweightPre {ΘΨ} ℓ μ) g              ≈⟨ ∫ᴹ-reweight {ΘΨ} ℓ μ g ⟩
      ∫ᴹ {ΘΨ} μ (mulH {ΘΨ} ℓ g)                     ≈⟨ ∫-joint {Θ} {Ψ} π ρ (mulH {ΘΨ} ℓ g) ⟩
      ∫ᴹ {Θ} π (marginalLik ρ (mulH {ΘΨ} ℓ g))
        ≈⟨ ∫ᴹ-cong {Θ} π {marginalLik ρ (mulH {ΘΨ} ℓ g)} {mulH {Θ} (marginalLik ρ ℓ) f} (inner-fst-factor ρ ℓ f) ⟩
      ∫ᴹ {Θ} π (mulH {Θ} (marginalLik ρ ℓ) f)       ≈⟨ sym (∫ᴹ-reweight {Θ} (marginalLik ρ ℓ) π f) ⟩
      ∫ᴹ {Θ} (reweightPre {Θ} (marginalLik ρ ℓ) π) f ∎
      where μ = jointM {Θ} {Ψ} π ρ
            g = _∘H_ S f (fstQ S)
            open CutR

    private
      -- the marginal posterior under (δ_θ₀ + δ_θ₁) ⋉ ρ
      module TwoPoint (ρ : Hom S Θ (TQ Ψ)) (θ₀ θ₁ : Pt Θ) where
        μ : Pre (XW ΘΨ)
        μ = jointM {Θ} {Ψ} (pairPrior {Θ} θ₀ θ₁) ρ

        module Data (ℓ : Lik {Θ} {Ψ}) (pos : ∀ θ → Positive (marg ρ ℓ θ)) where
          l₀ l₁ : Cut
          l₀ = marg ρ ℓ θ₀
          l₁ = marg ρ ℓ θ₁

          inverse = sum-inverse l₀ l₁ (proj₁ (pos θ₀)) (proj₂ (pos θ₀)) (proj₂ (pos θ₁))

          inv : Cut
          inv = proj₁ inverse

          mass-inv : (l₀ + l₁) * inv ≈ 1#
          mass-inv = proj₂ inverse

          ∫-post : ∀ f → ∫ᴹ {Θ} (marginalPosterior μ ℓ) f ≈ l₀ * (map f ⟨$⟩ θ₀) + l₁ * (map f ⟨$⟩ θ₁)
          ∫-post f = trans (marginal-density (pairPrior {Θ} θ₀ θ₁) ρ ℓ f)
            (trans (∫ᴹ-reweight {Θ} (marginalLik ρ ℓ) (pairPrior {Θ} θ₀ θ₁) f)
              (∫-pairPrior {Θ} θ₀ θ₁ (mulH {Θ} (marginalLik ρ ℓ) f)))

          post-inv : massP {Θ} (marginalPosterior μ ℓ) * inv ≈ 1#
          post-inv = inv-resp (sym (trans (∫-post (constW {Θ} 1#)) (+-cong (*-one l₀) (*-one l₁)))) mass-inv
            where *-one : ∀ x → x * 1# ≈ x
                  *-one = OmegaSemiring.*-identityʳ A

          weights-sum : inv * l₀ + inv * l₁ ≈ 1#
          weights-sum = trans (sym (distribˡ inv l₀ l₁)) (trans (*-comm _ _) mass-inv)

          mean : ∀ f → ∫ᴹ {Θ} (ιPre {Θ} (normPre {Θ} (marginalPosterior μ ℓ) inv post-inv)) f
            ≈ (inv * l₀) * (map f ⟨$⟩ θ₀) + (inv * l₁) * (map f ⟨$⟩ θ₁)
          mean f = trans (∫-normPre {Θ} (marginalPosterior μ ℓ) inv post-inv f) (trans (*-cong refl (∫-post f))
            (trans (distribˡ inv _ _) (+-cong (sym (*-assoc _ _ _)) (sym (*-assoc _ _ _)))))

      module Pair (ρ : Hom S Θ (TQ Ψ)) (ℓ ℓ′ : Lik {Θ} {Ψ}) (pos : ∀ θ → Positive (marg ρ ℓ θ))
          (pos′ : ∀ θ → Positive (marg ρ ℓ′ θ)) (θ₀ θ₁ : Pt Θ)
          (same : SameMarginal (jointM {Θ} {Ψ} (pairPrior {Θ} θ₀ θ₁) ρ) ℓ ℓ′) where
        open TwoPoint ρ θ₀ θ₁
        module D = Data ℓ pos
        module D′ = Data ℓ′ pos′

        means : ∀ f → (D.inv * D.l₀) * (map f ⟨$⟩ θ₀) + (D.inv * D.l₁) * (map f ⟨$⟩ θ₁)
          ≈ (D′.inv * D′.l₀) * (map f ⟨$⟩ θ₀) + (D′.inv * D′.l₁) * (map f ⟨$⟩ θ₁)
        means f = trans (sym (D.mean f)) (trans (same D.inv D′.inv D.post-inv D′.post-inv f) (D′.mean f))

        -- a test with different values at θ₀ and θ₁ gives the ratio
        separated : (f : Hom S Θ WQ) → Positive (map f ⟨$⟩ θ₀) → Positive (map f ⟨$⟩ θ₁) →
          (map f ⟨$⟩ θ₀ ≈ map f ⟨$⟩ θ₁ → ⊥) → D.l₀ * D′.l₁ ≈ D.l₁ * D′.l₀
        separated f (_ , b₀) (_ , b₁) ne = trans
          (ratio (D.l₀ + D.l₁) D.inv D′.inv D.l₀ D.l₁ D′.l₀ D′.l₁ D.mass-inv
            (two-point-weights b₀ b₁ ne D.weights-sum D′.weights-sum (means f))
            (two-point-weights b₁ b₀ (λ e → ne (sym e)) (swap D.weights-sum) (swap D′.weights-sum)
              (trans (+-comm _ _) (trans (means f) (+-comm _ _)))))
          (*-comm _ _)
          where
            open OmegaSemiring A using (+-comm)
            swap : ∀ {x y} → x + y ≈ 1# → y + x ≈ 1#
            swap e = trans (+-comm _ _) e

        decide : (D.l₀ ≈ D.l₁) ⊎ (D.l₀ ≈ D.l₁ → ⊥) → (D′.l₀ ≈ D′.l₁) ⊎ (D′.l₀ ≈ D′.l₁ → ⊥) →
          D.l₀ * D′.l₁ ≈ D.l₁ * D′.l₀
        decide (inj₂ ne) _ = separated (marginalLik ρ ℓ) (pos θ₀) (pos θ₁) ne
        decide (inj₁ _) (inj₂ ne) = separated (marginalLik ρ ℓ′) (pos′ θ₀) (pos′ θ₁) ne
        decide (inj₁ e) (inj₁ e′) = *-cong e (sym e′)

    posterior-ratio : PosteriorRatio {Θ} {Ψ}
    posterior-ratio ρ ℓ ℓ′ pos pos′ same θ₀ θ₁ = decide (lem₁ _) (lem₁ _)
      where open Pair ρ ℓ ℓ′ pos pos′ θ₀ θ₁ (same θ₀ θ₁)
