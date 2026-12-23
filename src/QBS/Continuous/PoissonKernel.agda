{-# OPTIONS --safe --without-K #-}

-- The exponential measure and the Poisson process as kernels in a parameter (plan 08, item 70).  For a kernel
-- K : Θ ⇒ T X of s-finite measures:
--   * `massK K : Θ ⇒ WQ`, the mass θ ↦ (K θ)(X);
--   * `ExpK K : Θ ⇒ T (ListQ X)`, with `ExpK-at : ExpK K θ ≈ᴹ ExpM (K θ)`;
--   * `PPPK K : Θ ⇒ T (ListQ X)`, with `PPPK-at : PPPK K θ ≈ᴹ PPP (K θ)` (also at infinite mass, where both vanish);
--   * `PPP-cong`: PPP respects ≈ᴹ.
-- Route: `ExpK` is the countable sum (`SFiniteSum.sumK`) of the powers `CondIID.kpow n K`, pushed to sequences and scaled
-- by 1/n! (`KernelScale.scaleK`); term by term it integrates as `ExpMeasure.layer` (`kpow-iid`, `layer-∫`).  `PPPK` scales
-- `ExpK` by `HalfLineNegExp.negExpH` of the mass.
module QBS.Continuous.PoissonKernel where

open import Data.Nat.Base using (ℕ)
open import Function.Bundles using (_⟨$⟩_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.HalfLineNegExp using (module HalfLineNegExp)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.KernelScale using (module KernelScale)
open import QBS.Inference.CondIID using (module CondIID)

module PoissonKernel (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; *-cong; setoid)
  open SetoidReasoning setoid
  open Series A using (∑ᶠ; ∑ᶠ-cong)
  open NegExp (lemOf lem₁) using (negExp; negExp-cong)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; TQ; TH; ∫ᴹ; ∫ᶠ; ∫ᴹ-map; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (sumK; ∫ᴹ-sumK; ∫ᴹ-sum)
  open HalfLineNegExp lem₁ using (negExpH)
  open FinProd lem₁ using (prodⁿ)
  open ListQ lem₁ using (Pow; ListQ; inj)
  open ExpMeasure lem₁ using (ExpM; layer; layer-∫; fact⁻¹; ExpM-cong)
  open PoissonProcess lem₁ using (PPP; PPP-∫)
  open KernelScale lem₁ using (scaleK; ∫ᴹ-scaleK)
  open CondIID lem₁ using (kpow; kpow-iid)
  open QBS
  open Hom

  massK : ∀ {Θ X : QBS S} → Hom S Θ (TQ X) → Hom S Θ WQ
  massK {Θ} {X} K = _∘H_ S (∫ᶠ {X} (constW {X} 1#)) K

  private
    -- the n-th term (1/n!) (K θ)ⁿ
    layerK : ∀ {Θ X : QBS S} → Hom S Θ (TQ X) → ℕ → Hom S Θ (TQ (ListQ X))
    layerK {Θ} {X} K n = scaleK (constW {Θ} (fact⁻¹ n)) (_∘H_ S (TH (inj {X} n)) (kpow n K))

    layerK-at : ∀ {Θ X : QBS S} (K : Hom S Θ (TQ X)) θ (F : Hom S (ListQ X) WQ) n →
      ∫ᴹ {ListQ X} (map (layerK K n) ⟨$⟩ θ) F ≈ ∫ᴹ {ListQ X} (layer (map K ⟨$⟩ θ) n) F
    layerK-at {Θ} {X} K θ F n = begin
      ∫ᴹ {ListQ X} (map (layerK K n) ⟨$⟩ θ) F
        ≈⟨ ∫ᴹ-scaleK (constW {Θ} (fact⁻¹ n)) (_∘H_ S (TH (inj {X} n)) (kpow n K)) θ F ⟩
      fact⁻¹ n * ∫ᴹ {ListQ X} (mapM {Pow X n} {ListQ X} (inj n) p) F
        ≈⟨ *-cong refl (∫ᴹ-map {Pow X n} {ListQ X} (inj n) p F) ⟩
      fact⁻¹ n * ∫ᴹ {Pow X n} p Fn                                       ≈⟨ *-cong refl (kpow-iid K n θ Fn) ⟩
      fact⁻¹ n * ∫ᴹ {Pow X n} (prodⁿ n (λ _ → X) (λ _ → map K ⟨$⟩ θ)) Fn  ≈⟨ sym (layer-∫ (map K ⟨$⟩ θ) n F) ⟩
      ∫ᴹ {ListQ X} (layer (map K ⟨$⟩ θ) n) F ∎
      where
        p = map (kpow n K) ⟨$⟩ θ
        Fn = _∘H_ S F (inj {X} n)

  ExpK : ∀ {Θ X : QBS S} → Hom S Θ (TQ X) → Hom S Θ (TQ (ListQ X))
  ExpK K = sumK (layerK K)

  ExpK-at : ∀ {Θ X : QBS S} (K : Hom S Θ (TQ X)) θ → _≈ᴹ_ {ListQ X} (map (ExpK K) ⟨$⟩ θ) (ExpM (map K ⟨$⟩ θ))
  ExpK-at {Θ} {X} K θ F = begin
    ∫ᴹ {ListQ X} (map (ExpK K) ⟨$⟩ θ) F                          ≈⟨ ∫ᴹ-sumK (layerK K) θ F ⟩
    ∑ᶠ (λ n → ∫ᴹ {ListQ X} (map (layerK K n) ⟨$⟩ θ) F)           ≈⟨ ∑ᶠ-cong (layerK-at K θ F) ⟩
    ∑ᶠ (λ n → ∫ᴹ {ListQ X} (layer (map K ⟨$⟩ θ) n) F)           ≈⟨ sym (∫ᴹ-sum {ListQ X} (layer (map K ⟨$⟩ θ)) F) ⟩
    ∫ᴹ {ListQ X} (ExpM (map K ⟨$⟩ θ)) F ∎

  PPPK : ∀ {Θ X : QBS S} → Hom S Θ (TQ X) → Hom S Θ (TQ (ListQ X))
  PPPK K = scaleK (_∘H_ S negExpH (massK K)) (ExpK K)

  PPPK-at : ∀ {Θ X : QBS S} (K : Hom S Θ (TQ X)) θ → _≈ᴹ_ {ListQ X} (map (PPPK K) ⟨$⟩ θ) (PPP (map K ⟨$⟩ θ))
  PPPK-at {Θ} {X} K θ F = begin
    ∫ᴹ {ListQ X} (map (PPPK K) ⟨$⟩ θ) F    ≈⟨ ∫ᴹ-scaleK (_∘H_ S negExpH (massK K)) (ExpK K) θ F ⟩
    c * ∫ᴹ {ListQ X} (map (ExpK K) ⟨$⟩ θ) F  ≈⟨ *-cong refl (ExpK-at K θ F) ⟩
    c * ∫ᴹ {ListQ X} (ExpM (map K ⟨$⟩ θ)) F  ≈⟨ sym (PPP-∫ (map K ⟨$⟩ θ) F) ⟩
    ∫ᴹ {ListQ X} (PPP (map K ⟨$⟩ θ)) F ∎
    where c = negExp (∫ᴹ {X} (map K ⟨$⟩ θ) (constW {X} 1#))

  PPP-cong : ∀ {X : QBS S} {μ ν : C.Pre (XW X)} → _≈ᴹ_ {X} μ ν → _≈ᴹ_ {ListQ X} (PPP μ) (PPP ν)
  PPP-cong {X} {μ} {ν} e F = begin
    ∫ᴹ {ListQ X} (PPP μ) F                               ≈⟨ PPP-∫ μ F ⟩
    negExp (∫ᴹ {X} μ (constW {X} 1#)) * ∫ᴹ {ListQ X} (ExpM μ) F
      ≈⟨ *-cong (negExp-cong (e (constW {X} 1#))) (ExpM-cong e F) ⟩
    negExp (∫ᴹ {X} ν (constW {X} 1#)) * ∫ᴹ {ListQ X} (ExpM ν) F   ≈⟨ sym (PPP-∫ ν F) ⟩
    ∫ᴹ {ListQ X} (PPP ν) F ∎
