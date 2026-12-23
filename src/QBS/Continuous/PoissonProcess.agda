{-# OPTIONS --safe --without-K #-}

-- The Poisson process with intensity μ, an s-finite measure on X, as a measure on the finite sequences `ListQ X`, and
-- its likelihood (plan 08, item 69):
--   * `PPP μ = e^{−μ(X)} · ExpM μ`, with its integrals `PPP-∫`;
--   * `PPP-prob`: for μ of bounded mass, `PPP μ` has mass 1; `PPPᵖ` is the process as a probability `C.Pre (ListQ X)`,
--     with the integrals of `PPP` (`∫-PPPᵖ`);
--   * `PPP-map`: PPP (h₊ μ) ≈ᴹ (mapL h)₊ (PPP μ);
--   * `PPP-likelihood`: PPP (g · ρ) ≈ᴹ L · ExpM ρ, with `L g ρ (x₁ … xₙ) = e^{−∫ g dρ} ∏ᵢ g(xᵢ)`.
-- Route: `PPP-prob` from `ExpMeasure.∫-ExpM` at the test 1 and `NegExp.negExp-expC-nat`; `PPPᵖ` by
-- `SFiniteNorm.normPre` with n = 1; `PPP-map` from `ExpMeasure.ExpM-map` and the mass of h₊ μ; `PPP-likelihood` from
-- `ExpMeasure.ExpM-density`.
module QBS.Continuous.PoissonProcess where

open import Data.Nat.Base using (ℕ)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)

module PoissonProcess (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong; *-assoc; *-identityˡ; *-identityʳ; setoid)
    renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Exp A using (natE)
  open EL using (expC)
  open NegExp (lemOf lem₁) using (negExp; negExp-cong; negExp-expC-nat)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open SFiniteNorm (lemOf lem₁) using (massP; normPre; ∫-normPre)
  open Product (lemOf lem₁) using (cmul)
  open ListQ lem₁ using (ListQ; mapL; prodL; prodL-1)
  open ExpMeasure lem₁ using (ExpM; ∫-ExpM; ExpM-density; ExpM-map)
  open QBS
  open Hom

  PPP : ∀ {X} → C.Pre (XW X) → C.Pre (XW (ListQ X))
  PPP {X} μ = scalePre {ListQ X} (negExp (massP {X} μ)) (ExpM μ)

  PPP-∫ : ∀ {X} (μ : C.Pre (XW X)) (F : Hom S (ListQ X) WQ) →
    ∫ᴹ {ListQ X} (PPP μ) F ≈ negExp (massP {X} μ) * ∫ᴹ {ListQ X} (ExpM μ) F
  PPP-∫ {X} μ F = ∫ᴹ-scale {ListQ X} (negExp (massP {X} μ)) (ExpM μ) F

  ----------------------------------------------------------------------------
  -- a probability, when the mass is bounded

  ∫-ExpM-1 : ∀ {X} (μ : C.Pre (XW X)) →
    ∫ᴹ {ListQ X} (ExpM μ) (constW {ListQ X} 1#) ≈ expC (lemOf lem₁) (massP {X} μ)
  ∫-ExpM-1 {X} μ = begin
    ∫ᴹ {ListQ X} (ExpM μ) (constW {ListQ X} 1#)
      ≈⟨ ∫ᴹ-cong {ListQ X} (ExpM μ) {constW {ListQ X} 1#} {prodL (constW {X} 1#)} (λ xs → sym (prodL-1 {X} xs)) ⟩
    ∫ᴹ {ListQ X} (ExpM μ) (prodL (constW {X} 1#))   ≈⟨ ∫-ExpM μ (constW {X} 1#) ⟩
    expC (lemOf lem₁) (massP {X} μ) ∎

  PPP-prob : ∀ {X} (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → massP {ListQ X} (PPP μ) ≈ 1#
  PPP-prob {X} μ N b = begin
    massP {ListQ X} (PPP μ)                                  ≈⟨ PPP-∫ μ (constW {ListQ X} 1#) ⟩
    negExp (massP {X} μ) * ∫ᴹ {ListQ X} (ExpM μ) (constW {ListQ X} 1#)  ≈⟨ *-cong refl (∫-ExpM-1 μ) ⟩
    negExp (massP {X} μ) * expC (lemOf lem₁) (massP {X} μ)   ≈⟨ negExp-expC-nat (massP {X} μ) N b ⟩
    1# ∎

  private
    PPP-unit : ∀ {X} (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → massP {ListQ X} (PPP μ) * 1# ≈ 1#
    PPP-unit μ N b = trans (*-identityʳ _) (PPP-prob μ N b)

  PPPᵖ : ∀ {X} (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → C.Pre (ListQ X)
  PPPᵖ {X} μ N b = normPre {ListQ X} (PPP μ) 1# (PPP-unit μ N b)

  ∫-PPPᵖ : ∀ {X} (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) (F : Hom S (ListQ X) WQ) →
    ∫ᴹ {ListQ X} (ιPre {ListQ X} (PPPᵖ μ N b)) F ≈ ∫ᴹ {ListQ X} (PPP μ) F
  ∫-PPPᵖ {X} μ N b F = trans (∫-normPre {ListQ X} (PPP μ) 1# (PPP-unit μ N b) F) (*-identityˡ _)

  ----------------------------------------------------------------------------
  -- push-forward along a map of the points

  massP-map : ∀ {X Y} (h : Hom S X Y) (μ : C.Pre (XW X)) → massP {Y} (mapM {X} {Y} h μ) ≈ massP {X} μ
  massP-map {X} {Y} h μ = begin
    massP {Y} (mapM {X} {Y} h μ)           ≈⟨ ∫ᴹ-map {X} {Y} h μ (constW {Y} 1#) ⟩
    ∫ᴹ {X} μ (_∘H_ S (constW {Y} 1#) h)
      ≈⟨ ∫ᴹ-cong {X} μ {_∘H_ S (constW {Y} 1#) h} {constW {X} 1#} (λ _ → refl) ⟩
    massP {X} μ ∎

  PPP-map : ∀ {X Y} (h : Hom S X Y) (μ : C.Pre (XW X)) →
    _≈ᴹ_ {ListQ Y} (PPP (mapM {X} {Y} h μ)) (mapM {ListQ X} {ListQ Y} (mapL h) (PPP μ))
  PPP-map {X} {Y} h μ F = begin
    ∫ᴹ {ListQ Y} (PPP (mapM {X} {Y} h μ)) F                    ≈⟨ PPP-∫ (mapM {X} {Y} h μ) F ⟩
    negExp (massP {Y} (mapM {X} {Y} h μ)) * ∫ᴹ {ListQ Y} (ExpM (mapM {X} {Y} h μ)) F
      ≈⟨ *-cong (negExp-cong (massP-map h μ)) (ExpM-map h μ F) ⟩
    c * ∫ᴹ {ListQ Y} (mapM {ListQ X} {ListQ Y} (mapL h) (ExpM μ)) F
      ≈⟨ *-cong refl (∫ᴹ-map {ListQ X} {ListQ Y} (mapL h) (ExpM μ) F) ⟩
    c * ∫ᴹ {ListQ X} (ExpM μ) (_∘H_ S F (mapL h))              ≈⟨ sym (PPP-∫ μ (_∘H_ S F (mapL h))) ⟩
    ∫ᴹ {ListQ X} (PPP μ) (_∘H_ S F (mapL h))                   ≈⟨ sym (∫ᴹ-map {ListQ X} {ListQ Y} (mapL h) (PPP μ) F) ⟩
    ∫ᴹ {ListQ Y} (mapM {ListQ X} {ListQ Y} (mapL h) (PPP μ)) F ∎
    where c = negExp (massP {X} μ)

  ----------------------------------------------------------------------------
  -- the likelihood

  -- e^{-ν} ∏ g(xᵢ), with ν = ∫ g dρ the expected number of points
  L : ∀ {X} → Hom S X WQ → C.Pre (XW X) → Hom S (ListQ X) WQ
  L {X} g ρ = mulH {ListQ X} (constW {ListQ X} (negExp (massP {X} (reweightPre {X} g ρ)))) (prodL g)

  private
    scale-density : ∀ {X} (g : Hom S X WQ) (ρ : C.Pre (XW X)) (c : ∣A∣) (F : Hom S (ListQ X) WQ) →
      c * ∫ᴹ {ListQ X} (ExpM ρ) (mulH {ListQ X} (prodL g) F) ≈
      ∫ᴹ {ListQ X} (ExpM ρ) (mulH {ListQ X} (mulH {ListQ X} (constW {ListQ X} c) (prodL g)) F)
    scale-density {X} g ρ c F = begin
      c * ∫ᴹ {ListQ X} (ExpM ρ) gF                          ≈⟨ sym (cmul (ExpM ρ) c gF) ⟩
      ∫ᴹ {ListQ X} (ExpM ρ) (mulH {ListQ X} (constW {ListQ X} c) gF)
        ≈⟨ ∫ᴹ-cong {ListQ X} (ExpM ρ) {mulH {ListQ X} (constW {ListQ X} c) gF} {mulH {ListQ X} cg F}
             (λ _ → sym (*-assoc c _ _)) ⟩
      ∫ᴹ {ListQ X} (ExpM ρ) (mulH {ListQ X} cg F) ∎
      where
        gF = mulH {ListQ X} (prodL g) F
        cg = mulH {ListQ X} (constW {ListQ X} c) (prodL g)

  PPP-likelihood : ∀ {X} (g : Hom S X WQ) (ρ : C.Pre (XW X)) →
    _≈ᴹ_ {ListQ X} (PPP (reweightPre {X} g ρ)) (reweightPre {ListQ X} (L g ρ) (ExpM ρ))
  PPP-likelihood {X} g ρ F = begin
    ∫ᴹ {ListQ X} (PPP (reweightPre {X} g ρ)) F               ≈⟨ PPP-∫ (reweightPre {X} g ρ) F ⟩
    c * ∫ᴹ {ListQ X} (ExpM (reweightPre {X} g ρ)) F          ≈⟨ *-cong refl (ExpM-density g ρ F) ⟩
    c * ∫ᴹ {ListQ X} (reweightPre {ListQ X} (prodL g) (ExpM ρ)) F
      ≈⟨ *-cong refl (∫ᴹ-reweight {ListQ X} (prodL g) (ExpM ρ) F) ⟩
    c * ∫ᴹ {ListQ X} (ExpM ρ) (mulH {ListQ X} (prodL g) F)   ≈⟨ scale-density g ρ c F ⟩
    ∫ᴹ {ListQ X} (ExpM ρ) (mulH {ListQ X} (L g ρ) F)         ≈⟨ sym (∫ᴹ-reweight {ListQ X} (L g ρ) (ExpM ρ) F) ⟩
    ∫ᴹ {ListQ X} (reweightPre {ListQ X} (L g ρ) (ExpM ρ)) F ∎
    where c = negExp (massP {X} (reweightPre {X} g ρ))
