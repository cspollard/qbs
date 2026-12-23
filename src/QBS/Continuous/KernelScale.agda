{-# OPTIONS --safe --without-K #-}

-- Kernels into s-finite measures scaled by weights that depend on the parameter (plan 08, items 70 and 71):
--   * `scaleK w K : Θ ⇒ T X`, θ ↦ w(θ) · K θ, with its integrals `∫ᴹ-scaleK`;
--   * the kernel with a density `g ⊙ ρ : Θ ⇒ T X`, θ ↦ g(θ , ·) · ρ, for `g : Θ × X ⇒ WQ` and an s-finite ρ, with
--     `⊙-at : (g ⊙ ρ) θ ≈ᴹ reweightPre (g(θ , ·)) ρ`.
-- Route: `scaleK` is the double strength `CondIID.ψH` of the measure `SFiniteIncl.scoreH (w θ)` on 1 with K θ, pushed to
-- X, and integrated by `Product.∫-prod′` and `SFiniteIncl.∫ᴹ-score`.  `g ⊙ ρ` is the join of the kernel
-- (θ , x) ↦ g(θ , x) · δₓ against δ_θ ⊗ ρ (`SFiniteStrong.σH`), by `∫ᴹ-join`, `∫ᴹ-map` and `∫ᴹ-σ`.
module QBS.Continuous.KernelScale where

open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (_⟨$⟩_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; sndQ; pairQ; 1Q)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteMonad using (module SFiniteMonad)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Inference.CondIID using (module CondIID)

module KernelScale (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; refl; sym; *-cong; setoid)
  open SetoidReasoning setoid
  open Weights (lemOf lem₁) using (WQ)
  open SFinite (lemOf lem₁) using (XW; TQ; TH; ∫ᴹ; ∫ᶠ; ∫ᴹ-map; ∫ᴹ-join; ∫ᴹ-cong; ∫ᴹ-η; ηM; _≈ᴹ_; mapM; module C)
  open SFiniteMonad (lemOf lem₁) using (joinT)
  open SFiniteStrong (lemOf lem₁) using (σH; σPre; ∫ᴹ-σ; fixH)
  open SFiniteIncl (lemOf lem₁) using (scoreH; scorePre; ∫ᴹ-score)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′)
  open CondIID lem₁ using (ψH; ψ-at)
  open BoolOn S using (constQ)
  open QBS
  open Hom

  ----------------------------------------------------------------------------
  -- scaling a kernel by a weight that depends on the parameter

  scaleK : ∀ {Θ X : QBS S} → Hom S Θ WQ → Hom S Θ (TQ X) → Hom S Θ (TQ X)
  scaleK {Θ} {X} w K = _∘H_ S (TH (sndQ S {1Q S} {X}))
    (_∘H_ S (ψH (1Q S) X) (pairQ S (_∘H_ S scoreH w) K))

  private
    -- the product with the measure of mass c on 1
    ∫-score-prod : ∀ {X : QBS S} c (t : C.Pre (XW X)) (h : Hom S X WQ) →
      ∫ᴹ {_×Q_ S (1Q S) X} (prodPre {1Q S} {X} (scorePre c) t) (_∘H_ S h (sndQ S)) ≈ c * ∫ᴹ {X} t h
    ∫-score-prod {X} c t h = begin
      ∫ᴹ {_×Q_ S (1Q S) X} (prodPre {1Q S} {X} (scorePre c) t) h₂  ≈⟨ ∫-prod′ {1Q S} {X} (scorePre c) t h₂ ⟩
      ∫ᴹ {1Q S} (scorePre c) (intR {1Q S} {X} t h₂)               ≈⟨ ∫ᴹ-score c (intR {1Q S} {X} t h₂) ⟩
      c * (map (intR {1Q S} {X} t h₂) ⟨$⟩ tt)                     ≈⟨ *-cong refl (intR-pt {1Q S} {X} t h₂ tt) ⟩
      c * ∫ᴹ {X} t (fixH {1Q S} {X} tt h₂)
        ≈⟨ *-cong refl (∫ᴹ-cong {X} t {fixH {1Q S} {X} tt h₂} {h} (λ _ → refl)) ⟩
      c * ∫ᴹ {X} t h ∎
      where h₂ = _∘H_ S h (sndQ S {1Q S} {X})

  ∫ᴹ-scaleK : ∀ {Θ X : QBS S} (w : Hom S Θ WQ) (K : Hom S Θ (TQ X)) θ (h : Hom S X WQ) →
    ∫ᴹ {X} (map (scaleK w K) ⟨$⟩ θ) h ≈ (map w ⟨$⟩ θ) * ∫ᴹ {X} (map K ⟨$⟩ θ) h
  ∫ᴹ-scaleK {Θ} {X} w K θ h = begin
    ∫ᴹ {X} (map (scaleK w K) ⟨$⟩ θ) h
      ≈⟨ ∫ᴹ-map {_×Q_ S (1Q S) X} {X} (sndQ S) (map (ψH (1Q S) X) ⟨$⟩ (s , t)) h ⟩
    ∫ᴹ {_×Q_ S (1Q S) X} (map (ψH (1Q S) X) ⟨$⟩ (s , t)) h₂     ≈⟨ ψ-at {1Q S} {X} s t h₂ ⟩
    ∫ᴹ {_×Q_ S (1Q S) X} (prodPre {1Q S} {X} s t) h₂            ≈⟨ ∫-score-prod (map w ⟨$⟩ θ) t h ⟩
    (map w ⟨$⟩ θ) * ∫ᴹ {X} t h ∎
    where
      s = scorePre (map w ⟨$⟩ θ)
      t = map K ⟨$⟩ θ
      h₂ = _∘H_ S h (sndQ S {1Q S} {X})

  ----------------------------------------------------------------------------
  -- a measure with a density that depends on the parameter

  private
    -- (θ , x) ↦ g(θ , x) · δₓ
    point : ∀ {Θ X : QBS S} → Hom S (_×Q_ S Θ X) WQ → Hom S (_×Q_ S Θ X) (TQ X)
    point {Θ} {X} g = scaleK g (_∘H_ S (ηM X) (sndQ S))

  _⊙_ : ∀ {Θ X : QBS S} → Hom S (_×Q_ S Θ X) WQ → C.Pre (XW X) → Hom S Θ (TQ X)
  _⊙_ {Θ} {X} g ρ = _∘H_ S (joinT X) (_∘H_ S (TH (point g))
    (_∘H_ S (σH Θ X) (pairQ S (idH S {Θ}) (constQ {Θ} {TQ X} ρ))))

  private
    ∫-point : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) θ x (h : Hom S X WQ) →
      ∫ᴹ {X} (map (point g) ⟨$⟩ (θ , x)) h ≈ (map g ⟨$⟩ (θ , x)) * (map h ⟨$⟩ x)
    ∫-point {Θ} {X} g θ x h = begin
      ∫ᴹ {X} (map (point g) ⟨$⟩ (θ , x)) h     ≈⟨ ∫ᴹ-scaleK g (_∘H_ S (ηM X) (sndQ S)) (θ , x) h ⟩
      (map g ⟨$⟩ (θ , x)) * ∫ᴹ {X} (map (ηM X) ⟨$⟩ x) h  ≈⟨ *-cong refl (∫ᴹ-η {X} x h) ⟩
      (map g ⟨$⟩ (θ , x)) * (map h ⟨$⟩ x) ∎

  ⊙-at : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) θ →
    _≈ᴹ_ {X} (map (g ⊙ ρ) ⟨$⟩ θ) (reweightPre {X} (fixH {Θ} {X} θ g) ρ)
  ⊙-at {Θ} {X} g ρ θ h = begin
    ∫ᴹ {X} (map (g ⊙ ρ) ⟨$⟩ θ) h                                  ≈⟨ ∫ᴹ-join {X} (mapM k d) h ⟩
    ∫ᴹ {TQ X} (mapM k d) (∫ᶠ {X} h)                               ≈⟨ ∫ᴹ-map {_×Q_ S Θ X} {TQ X} k d (∫ᶠ {X} h) ⟩
    ∫ᴹ {_×Q_ S Θ X} d hk                                          ≈⟨ ∫ᴹ-σ {Θ} {X} θ ρ hk ⟩
    ∫ᴹ {X} ρ (fixH {Θ} {X} θ hk)
      ≈⟨ ∫ᴹ-cong {X} ρ {fixH {Θ} {X} θ hk} {mulH {X} gθ h} (λ x → ∫-point g θ x h) ⟩
    ∫ᴹ {X} ρ (mulH {X} gθ h)                                      ≈⟨ sym (∫ᴹ-reweight {X} gθ ρ h) ⟩
    ∫ᴹ {X} (reweightPre {X} gθ ρ) h ∎
    where
      k = point g
      d = σPre {Θ} {X} (θ , ρ)
      hk = _∘H_ S (∫ᶠ {X} h) k
      gθ = fixH {Θ} {X} θ g
