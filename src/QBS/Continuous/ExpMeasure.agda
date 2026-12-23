{-# OPTIONS --safe --without-K #-}

-- The exponential `ExpM μ = Σₙ (1/n!) μⁿ` of an s-finite measure μ on X, a measure on the finite sequences `ListQ X`
-- (plan 08, item 68):
--   * `layer μ n`, the term (1/n!) μⁿ pushed to sequences, with its integrals `layer-∫`;
--   * `∫-ExpM`: ∫ ∏ᵢ g(xᵢ) d(ExpM μ) ≈ exp(∫ g dμ);
--   * `ExpM-cong`: ExpM respects ≈ᴹ;
--   * `ExpM-density`: ExpM (g · μ) ≈ᴹ (∏ g) · ExpM μ;
--   * `ExpM-map`: ExpM (h₊ μ) ≈ᴹ (mapL h)₊ (ExpM μ).
-- Route: term by term in n (`SFiniteSum.∫ᴹ-sum`, `∫ᴹ-scale`, `SFinite.∫ᴹ-map`), from `FinProd.∫-rectⁿ` and
-- `FinProd.prodⁿ-cong`, `ProdReweight.prod-reweight` (by induction on n, `pow-density`) and `IID.mapM-prodⁿ`.
module QBS.Continuous.ExpMeasure where

open import Data.Nat.Base using (ℕ; zero; suc)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.IID using (module IID)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ProdReweight using (module ProdReweight)
open import QBS.Continuous.ListQ using (module ListQ)

module ExpMeasure (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; *-cong; *-identityˡ; setoid) renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Series A using (∑ᶠ; ∑ᶠ-cong)
  open Exp A using (pw)
  open EL using (expC)
  open Weights (lemOf lem₁) using (WQ)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale; sumPre; ∫ᴹ-sum; ∫ᴹ-sum-cong)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open FinProd lem₁ using (prodT; ∏ⁿ; prodⁿ; ∫-rectⁿ; prodⁿ-cong)
  open IID lem₁ using (fⁿ; mapM-prodⁿ)
  open Product (lemOf lem₁) using (prodPre; prod-cong)
  open ProdReweight (lemOf lem₁) using (prod-reweight)
  open ListQ lem₁ using (Pow; ListQ; inj; mapL; prodL)
  open QBS
  open Hom

  fact⁻¹ : ℕ → ∣A∣
  fact⁻¹ = EL.ι (lemOf lem₁)

  private
    -- the n-th power of a measure, and the restriction of a test to sequences of length n
    powᴹ : ∀ {X} → C.Pre (XW X) → ∀ n → C.Pre (XW (Pow X n))
    powᴹ {X} μ n = prodⁿ n (λ _ → X) (λ _ → μ)

    at : ∀ {X} → Hom S (ListQ X) WQ → ∀ n → Hom S (Pow X n) WQ
    at {X} F n = _∘H_ S {Pow X n} {ListQ X} {WQ} F (inj n)

  layer : ∀ {X} → C.Pre (XW X) → ℕ → C.Pre (XW (ListQ X))
  layer {X} μ n = scalePre {ListQ X} (fact⁻¹ n) (mapM {Pow X n} {ListQ X} (inj n) (prodⁿ n (λ _ → X) (λ _ → μ)))

  ExpM : ∀ {X} → C.Pre (XW X) → C.Pre (XW (ListQ X))
  ExpM {X} μ = sumPre {ListQ X} (layer μ)

  layer-∫ : ∀ {X} (μ : C.Pre (XW X)) n (F : Hom S (ListQ X) WQ) → ∫ᴹ {ListQ X} (layer μ n) F ≈
    fact⁻¹ n * ∫ᴹ {Pow X n} (prodⁿ n (λ _ → X) (λ _ → μ)) (_∘H_ S {Pow X n} {ListQ X} {WQ} F (inj n))
  layer-∫ {X} μ n F = begin
    ∫ᴹ {ListQ X} (layer μ n) F                                          ≈⟨ ∫ᴹ-scale {ListQ X} (fact⁻¹ n) _ F ⟩
    fact⁻¹ n * ∫ᴹ {ListQ X} (mapM {Pow X n} {ListQ X} (inj n) (powᴹ μ n)) F
      ≈⟨ *-cong refl (∫ᴹ-map {Pow X n} {ListQ X} (inj n) (powᴹ μ n) F) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (at F n) ∎

  ----------------------------------------------------------------------------
  -- product tests

  ∏-const : ∀ n a → ∏ⁿ n (λ _ → a) ≈ pw a n
  ∏-const zero a = refl
  ∏-const (suc n) a = *-cong refl (∏-const n a)

  layer-rect : ∀ {X} (μ : C.Pre (XW X)) (g : Hom S X WQ) n →
    ∫ᴹ {ListQ X} (layer μ n) (prodL g) ≈ fact⁻¹ n * pw (∫ᴹ {X} μ g) n
  layer-rect {X} μ g n = begin
    ∫ᴹ {ListQ X} (layer μ n) (prodL g)                  ≈⟨ layer-∫ μ n (prodL g) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (at (prodL g) n)
      ≈⟨ *-cong refl (∫ᴹ-cong {Pow X n} (powᴹ μ n) {at (prodL g) n} {prodT n (λ _ → X) (λ _ → g)} (λ _ → refl)) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (prodT n (λ _ → X) (λ _ → g))
      ≈⟨ *-cong refl (∫-rectⁿ n (λ _ → X) (λ _ → μ) (λ _ → g)) ⟩
    fact⁻¹ n * ∏ⁿ n (λ _ → ∫ᴹ {X} μ g)                 ≈⟨ *-cong refl (∏-const n _) ⟩
    fact⁻¹ n * pw (∫ᴹ {X} μ g) n ∎

  ∫-ExpM : ∀ {X} (μ : C.Pre (XW X)) (g : Hom S X WQ) →
    ∫ᴹ {ListQ X} (ExpM μ) (prodL g) ≈ expC (lemOf lem₁) (∫ᴹ {X} μ g)
  ∫-ExpM {X} μ g = begin
    ∫ᴹ {ListQ X} (ExpM μ) (prodL g)                  ≈⟨ ∫ᴹ-sum {ListQ X} (layer μ) (prodL g) ⟩
    ∑ᶠ (λ n → ∫ᴹ {ListQ X} (layer μ n) (prodL g))    ≈⟨ ∑ᶠ-cong (layer-rect μ g) ⟩
    expC (lemOf lem₁) (∫ᴹ {X} μ g) ∎

  ----------------------------------------------------------------------------
  -- ExpM respects ≈ᴹ

  layer-cong : ∀ {X} {μ ν : C.Pre (XW X)} → _≈ᴹ_ {X} μ ν → ∀ n → _≈ᴹ_ {ListQ X} (layer μ n) (layer ν n)
  layer-cong {X} {μ} {ν} e n F = begin
    ∫ᴹ {ListQ X} (layer μ n) F                    ≈⟨ layer-∫ μ n F ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (at F n)
      ≈⟨ *-cong refl (prodⁿ-cong n (λ _ → X) (λ _ → μ) (λ _ → ν) (λ _ → e) (at F n)) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ ν n) (at F n)   ≈⟨ sym (layer-∫ ν n F) ⟩
    ∫ᴹ {ListQ X} (layer ν n) F ∎

  ExpM-cong : ∀ {X} {μ ν : C.Pre (XW X)} → _≈ᴹ_ {X} μ ν → _≈ᴹ_ {ListQ X} (ExpM μ) (ExpM ν)
  ExpM-cong {X} {μ} {ν} e = ∫ᴹ-sum-cong {ListQ X} (layer μ) (layer ν) (layer-cong e)

  ----------------------------------------------------------------------------
  -- densities

  -- the empty product: nothing to reweight
  pow-density-nil : ∀ {X} (g : Hom S X WQ) (μ : C.Pre (XW X)) →
    _≈ᴹ_ {Pow X zero} (prodⁿ zero (λ _ → X) (λ _ → μ))
      (reweightPre {Pow X zero} (prodT zero (λ _ → X) (λ _ → g)) (prodⁿ zero (λ _ → X) (λ _ → μ)))
  pow-density-nil {X} g μ F = begin
    ∫ᴹ {Pow X zero} (powᴹ μ zero) F
      ≈⟨ ∫ᴹ-cong {Pow X zero} (powᴹ μ zero) {F} {mulH {Pow X zero} g⁰ F} (λ _ → sym (*-identityˡ _)) ⟩
    ∫ᴹ {Pow X zero} (powᴹ μ zero) (mulH {Pow X zero} g⁰ F)     ≈⟨ sym (∫ᴹ-reweight {Pow X zero} g⁰ (powᴹ μ zero) F) ⟩
    ∫ᴹ {Pow X zero} (reweightPre {Pow X zero} g⁰ (powᴹ μ zero)) F ∎
    where g⁰ = prodT zero (λ _ → X) (λ _ → g)

  pow-density : ∀ {X} (g : Hom S X WQ) (μ : C.Pre (XW X)) n →
    _≈ᴹ_ {Pow X n} (prodⁿ n (λ _ → X) (λ _ → reweightPre {X} g μ))
      (reweightPre {Pow X n} (prodT n (λ _ → X) (λ _ → g)) (prodⁿ n (λ _ → X) (λ _ → μ)))
  pow-density {X} g μ zero F = pow-density-nil g μ F
  pow-density {X} g μ (suc n) F = begin
    ∫ᴹ {Pow X (suc n)} (powᴹ (reweightPre {X} g μ) (suc n)) F
      ≈⟨ prod-cong {X} {Pow X n} (λ _ → refl) (pow-density {X} g μ n) F ⟩
    ∫ᴹ {Pow X (suc n)} (prodPre {X} {Pow X n} (reweightPre {X} g μ) (reweightPre {Pow X n} gⁿ (powᴹ μ n))) F
      ≈⟨ prod-reweight {X} {Pow X n} g gⁿ μ (powᴹ μ n) F ⟩
    ∫ᴹ {Pow X (suc n)} (reweightPre {Pow X (suc n)} (prodT (suc n) (λ _ → X) (λ _ → g)) (powᴹ μ (suc n))) F ∎
    where gⁿ = prodT n (λ _ → X) (λ _ → g)

  layer-density : ∀ {X} (g : Hom S X WQ) (μ : C.Pre (XW X)) (F : Hom S (ListQ X) WQ) n →
    ∫ᴹ {ListQ X} (layer (reweightPre {X} g μ) n) F ≈ ∫ᴹ {ListQ X} (layer μ n) (mulH {ListQ X} (prodL g) F)
  layer-density {X} g μ F n = begin
    ∫ᴹ {ListQ X} (layer (reweightPre {X} g μ) n) F            ≈⟨ layer-∫ (reweightPre {X} g μ) n F ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ (reweightPre {X} g μ) n) (at F n)   ≈⟨ *-cong refl (pow-density g μ n (at F n)) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (reweightPre {Pow X n} gⁿ (powᴹ μ n)) (at F n)
      ≈⟨ *-cong refl (∫ᴹ-reweight {Pow X n} gⁿ (powᴹ μ n) (at F n)) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (mulH {Pow X n} gⁿ (at F n))
      ≈⟨ *-cong refl (∫ᴹ-cong {Pow X n} (powᴹ μ n) {mulH {Pow X n} gⁿ (at F n)} {at gF n} (λ _ → refl)) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (at gF n)              ≈⟨ sym (layer-∫ μ n gF) ⟩
    ∫ᴹ {ListQ X} (layer μ n) gF ∎
    where
      gⁿ = prodT n (λ _ → X) (λ _ → g)
      gF = mulH {ListQ X} (prodL g) F

  ExpM-density : ∀ {X} (g : Hom S X WQ) (μ : C.Pre (XW X)) →
    _≈ᴹ_ {ListQ X} (ExpM (reweightPre {X} g μ)) (reweightPre {ListQ X} (prodL g) (ExpM μ))
  ExpM-density {X} g μ F = begin
    ∫ᴹ {ListQ X} (ExpM (reweightPre {X} g μ)) F            ≈⟨ ∫ᴹ-sum {ListQ X} (layer (reweightPre {X} g μ)) F ⟩
    ∑ᶠ (λ n → ∫ᴹ {ListQ X} (layer (reweightPre {X} g μ) n) F)  ≈⟨ ∑ᶠ-cong (layer-density g μ F) ⟩
    ∑ᶠ (λ n → ∫ᴹ {ListQ X} (layer μ n) (mulH {ListQ X} (prodL g) F))
      ≈⟨ sym (∫ᴹ-sum {ListQ X} (layer μ) (mulH {ListQ X} (prodL g) F)) ⟩
    ∫ᴹ {ListQ X} (ExpM μ) (mulH {ListQ X} (prodL g) F)      ≈⟨ sym (∫ᴹ-reweight {ListQ X} (prodL g) (ExpM μ) F) ⟩
    ∫ᴹ {ListQ X} (reweightPre {ListQ X} (prodL g) (ExpM μ)) F ∎

  ----------------------------------------------------------------------------
  -- push-forward along a map of the points

  layer-map : ∀ {X Y} (h : Hom S X Y) (μ : C.Pre (XW X)) (F : Hom S (ListQ Y) WQ) n →
    ∫ᴹ {ListQ Y} (layer (mapM {X} {Y} h μ) n) F ≈ ∫ᴹ {ListQ X} (layer μ n) (_∘H_ S F (mapL h))
  layer-map {X} {Y} h μ F n = begin
    ∫ᴹ {ListQ Y} (layer (mapM {X} {Y} h μ) n) F                     ≈⟨ layer-∫ (mapM {X} {Y} h μ) n F ⟩
    fact⁻¹ n * ∫ᴹ {Pow Y n} (powᴹ (mapM {X} {Y} h μ) n) (at F n)   ≈⟨ *-cong refl (sym (mapM-prodⁿ h μ n (at F n))) ⟩
    fact⁻¹ n * ∫ᴹ {Pow Y n} (mapM {Pow X n} {Pow Y n} (fⁿ h n) (powᴹ μ n)) (at F n)
      ≈⟨ *-cong refl (∫ᴹ-map {Pow X n} {Pow Y n} (fⁿ h n) (powᴹ μ n) (at F n)) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (_∘H_ S (at F n) (fⁿ h n))
      ≈⟨ *-cong refl (∫ᴹ-cong {Pow X n} (powᴹ μ n) {_∘H_ S (at F n) (fⁿ h n)} {at Fh n} (λ _ → refl)) ⟩
    fact⁻¹ n * ∫ᴹ {Pow X n} (powᴹ μ n) (at Fh n)                   ≈⟨ sym (layer-∫ μ n Fh) ⟩
    ∫ᴹ {ListQ X} (layer μ n) Fh ∎
    where Fh = _∘H_ S F (mapL h)

  ExpM-map : ∀ {X Y} (h : Hom S X Y) (μ : C.Pre (XW X)) →
    _≈ᴹ_ {ListQ Y} (ExpM (mapM {X} {Y} h μ)) (mapM {ListQ X} {ListQ Y} (mapL h) (ExpM μ))
  ExpM-map {X} {Y} h μ F = begin
    ∫ᴹ {ListQ Y} (ExpM (mapM {X} {Y} h μ)) F                  ≈⟨ ∫ᴹ-sum {ListQ Y} (layer (mapM {X} {Y} h μ)) F ⟩
    ∑ᶠ (λ n → ∫ᴹ {ListQ Y} (layer (mapM {X} {Y} h μ) n) F)    ≈⟨ ∑ᶠ-cong (layer-map h μ F) ⟩
    ∑ᶠ (λ n → ∫ᴹ {ListQ X} (layer μ n) (_∘H_ S F (mapL h)))    ≈⟨ sym (∫ᴹ-sum {ListQ X} (layer μ) (_∘H_ S F (mapL h))) ⟩
    ∫ᴹ {ListQ X} (ExpM μ) (_∘H_ S F (mapL h))                 ≈⟨ sym (∫ᴹ-map {ListQ X} {ListQ Y} (mapL h) (ExpM μ) F) ⟩
    ∫ᴹ {ListQ Y} (mapM {ListQ X} {ListQ Y} (mapL h) (ExpM μ)) F ∎
