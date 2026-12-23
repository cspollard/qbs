{-# OPTIONS --safe --without-K #-}

-- Taking off the first point of the exponential measure (plan 08, item 76; item 73 uses the same step).  For an
-- s-finite measure μ on X and a test F on sequences:
--   * `consInt s F = x ↦ ∫ F(x ∷ xs) ds(xs)`, a test on X, with its values `consInt-pt`;
--   * `layer-cons`: (n+1) · ∫ F d(layer μ (n+1)) ≈ ∫ (∫ F(x ∷ xs) d(layer μ n)(xs)) dμ(x).
-- Route: μⁿ⁺¹ = μ ⊗ μⁿ (`FinProd.prodⁿ`), so `Product.∫-prod′` integrates the tail first; `ExpMeasure.layer-∫` and
-- (n+1) · 1/(n+1)! ≈ 1/n! (`ExpMoments.ι-nat`) for the weights.
module QBS.Continuous.ExpFirst where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (_,_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.ExpMoments using (module ExpMoments)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)

module ExpFirst (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; refl; sym; trans; *-cong; *-assoc; setoid) renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Exp A using (natE)
  open ExpMoments A (EL.qinvC (lemOf lem₁)) (EL.inv-ok (lemOf lem₁)) using (ι-nat)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open SFiniteStrong (lemOf lem₁) using (fixH)
  open FinProd lem₁ using (prodⁿ)
  open Product (lemOf lem₁) using (cmul; intR; intR-pt; ∫-prod′)
  open ListQ lem₁ using (Pow; ListQ; inj; consH)
  open ExpMeasure lem₁ using (layer; fact⁻¹; layer-∫)
  open QBS
  open Hom

  consInt : ∀ {X} → C.Pre (XW (ListQ X)) → Hom S (ListQ X) WQ → Hom S X WQ
  consInt {X} s F = intR {X} {ListQ X} s (_∘H_ S F consH)

  consInt-pt : ∀ {X} (s : C.Pre (XW (ListQ X))) (F : Hom S (ListQ X) WQ) x →
    map (consInt s F) ⟨$⟩ x ≈ ∫ᴹ {ListQ X} s (fixH {X} {ListQ X} x (_∘H_ S F consH))
  consInt-pt {X} s F x = intR-pt {X} {ListQ X} s (_∘H_ S F consH) x

  private
    powᴹ : ∀ {X} → C.Pre (XW X) → ∀ n → C.Pre (XW (Pow X n))
    powᴹ {X} μ n = prodⁿ n (λ _ → X) (λ _ → μ)

    at : ∀ {X} → Hom S (ListQ X) WQ → ∀ n → Hom S (Pow X n) WQ
    at {X} F n = _∘H_ S {Pow X n} {ListQ X} {WQ} F (inj n)

    -- the integral over the tail, with the weight 1/n!
    tail-int : ∀ {X} (μ : C.Pre (XW X)) n (F : Hom S (ListQ X) WQ) x →
      fact⁻¹ n * (map (intR {X} {Pow X n} (powᴹ μ n) (at F (suc n))) ⟨$⟩ x) ≈ map (consInt (layer μ n) F) ⟨$⟩ x
    tail-int {X} μ n F x = sym (begin
      map (consInt (layer μ n) F) ⟨$⟩ x                 ≈⟨ consInt-pt (layer μ n) F x ⟩
      ∫ᴹ {ListQ X} (layer μ n) Fx                       ≈⟨ layer-∫ μ n Fx ⟩
      fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (at Fx n)
        ≈⟨ *-cong refl (∫ᴹ-cong {Pow X n} (powᴹ μ n) {at Fx n} {fixH {X} {Pow X n} x (at F (suc n))} (λ _ → refl)) ⟩
      fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (fixH {X} {Pow X n} x (at F (suc n)))
        ≈⟨ *-cong refl (sym (intR-pt {X} {Pow X n} (powᴹ μ n) (at F (suc n)) x)) ⟩
      fact⁻¹ n * (map (intR {X} {Pow X n} (powᴹ μ n) (at F (suc n))) ⟨$⟩ x) ∎)
      where Fx = fixH {X} {ListQ X} x (_∘H_ S F consH)

    weight : ∀ n I → natE (suc n) * (fact⁻¹ (suc n) * I) ≈ fact⁻¹ n * I
    weight n I = trans (sym (*-assoc _ _ _)) (*-cong (ι-nat n) refl)

  layer-cons : ∀ {X} (μ : C.Pre (XW X)) n (F : Hom S (ListQ X) WQ) →
    natE (suc n) * ∫ᴹ {ListQ X} (layer μ (suc n)) F ≈ ∫ᴹ {X} μ (consInt (layer μ n) F)
  layer-cons {X} μ n F = begin
    natE (suc n) * ∫ᴹ {ListQ X} (layer μ (suc n)) F
      ≈⟨ *-cong refl (layer-∫ μ (suc n) F) ⟩
    natE (suc n) * (fact⁻¹ (suc n) * ∫ᴹ {Pow X (suc n)} (powᴹ μ (suc n)) (at F (suc n)))
      ≈⟨ weight n _ ⟩
    fact⁻¹ n * ∫ᴹ {Pow X (suc n)} (powᴹ μ (suc n)) (at F (suc n))
      ≈⟨ *-cong refl (∫-prod′ {X} {Pow X n} μ (powᴹ μ n) (at F (suc n))) ⟩
    fact⁻¹ n * ∫ᴹ {X} μ I
      ≈⟨ sym (cmul μ (fact⁻¹ n) I) ⟩
    ∫ᴹ {X} μ (mulH {X} (constW {X} (fact⁻¹ n)) I)
      ≈⟨ ∫ᴹ-cong {X} μ {mulH {X} (constW {X} (fact⁻¹ n)) I} {consInt (layer μ n) F} (tail-int μ n F) ⟩
    ∫ᴹ {X} μ (consInt (layer μ n) F) ∎
    where I = intR {X} {Pow X n} (powᴹ μ n) (at F (suc n))
