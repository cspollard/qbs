{-# OPTIONS --safe --without-K #-}

-- Lemmas for binning a Poisson process (plan 08, close; helper for `Example/PoissonModel`):
--   * `massP-cells`: a family of sets that covers μ splits its mass, μ(X) ≈ ∑ᵢ μ(Pᵢ);
--   * `massP-restrict-reweight`: the mass of P under g · ρ is ∫_P g dρ; `∫-restrict-const`: γ ρ(P) if g ≡ γ on P;
--   * for a binning `c : X ⇒ FinQ k`: `binOf x`, the bin of a point, `binCount i xs`, the number of entries of xs
--     in bin i, and `prodL-bins`: ∏ⱼ h(xⱼ) ≈ ∏ᵢ γᵢ^(binCount i xs) for h constant, γᵢ, on the bins;
--   * `tupleL n x`, the sequence x₀ … x_{n−1}, with `prodL-tupleL`.
-- Route: `massP-cells` and the two integrals are linearity and pointwise identities; `prodL-bins` is an induction on
-- the length, where one point raises the count of its own bin (`PoissonRestrict.filterL-in`/`filterL-out`,
-- `PoissonPartition.cell-true`, `cell-disjoint`) and `FinProducts.∏ᵛ-bump` multiplies that factor.
module QBS.Continuous.PoissonBins where

open import Level using (lift; lower)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; cong)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.BoolQ using (module BoolOn)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.FinProducts using (module FinProducts)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.PoissonRestrict using (module PoissonRestrict)
open import QBS.Continuous.PoissonPartition using (module PoissonPartition)

module PoissonBins (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-identityʳ; zeroˡ; zeroʳ; setoid)
    renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Exp A using (pw)
  open FinProducts A using (∑ⁿ; ∏ᵛ; ∏ᵛ-1; ∏ᵛ-bump)
  open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open FatouAux lem₁ using (∫ᴹ-addX)
  open Product (lemOf lem₁) using (cmul)
  open FinProd lem₁ using (∏ⁿ)
  open ListQ lem₁ using (Pow; ListQ; consH; prodL; prodL-cons)
  open PoissonRestrict lem₁ using (ind; restrict; filterL; filterL-in; filterL-out)
  open PoissonPartition lem₁ using (sumInd; Covers; FinQ; cell; cell-true; cell-disjoint)
  open QBS
  open Hom

  -- the product of `FinProd` is that of `FinProducts`
  ∏ⁿ≈∏ᵛ : ∀ k (a : Fin k → ∣A∣) → ∏ⁿ k a ≈ ∏ᵛ k a
  ∏ⁿ≈∏ᵛ zero a = refl
  ∏ⁿ≈∏ᵛ (suc k) a = *-cong refl (∏ⁿ≈∏ᵛ k (λ i → a (suc i)))

  module _ {X : QBS S} where

    ----------------------------------------------------------------------------
    -- masses of the cells

    private
      -- the mass of a restriction is the integral of the indicator
      massP-restrict-∫ : ∀ (P : Hom S X BoolQ) (μ : C.Pre (XW X)) → massP {X} (restrict P μ) ≈ ∫ᴹ {X} μ (ind P)
      massP-restrict-∫ P μ = begin
        massP {X} (restrict P μ)               ≈⟨ ∫ᴹ-reweight {X} (ind P) μ (constW 1#) ⟩
        ∫ᴹ {X} μ (mulH {X} (ind P) (constW 1#))
          ≈⟨ ∫ᴹ-cong {X} μ {mulH {X} (ind P) (constW 1#)} {ind P} (λ x → *-identityʳ _) ⟩
        ∫ᴹ {X} μ (ind P) ∎

      ∫-sumInd : ∀ k (P : Fin k → Hom S X BoolQ) (μ : C.Pre (XW X)) →
        ∫ᴹ {X} μ (sumInd k P) ≈ ∑ⁿ k (λ i → massP {X} (restrict (P i) μ))
      ∫-sumInd zero P μ = begin
        ∫ᴹ {X} μ (constW 0#)
          ≈⟨ ∫ᴹ-cong {X} μ {constW 0#} {mulH {X} (constW 0#) (constW 1#)} (λ _ → sym (zeroˡ _)) ⟩
        ∫ᴹ {X} μ (mulH {X} (constW 0#) (constW 1#))   ≈⟨ trans (cmul μ 0# (constW 1#)) (zeroˡ _) ⟩
        0# ∎
      ∫-sumInd (suc k) P μ = trans (∫ᴹ-addX {X} μ (ind (P zero)) (sumInd k (λ i → P (suc i))))
        (+-cong (sym (massP-restrict-∫ (P zero) μ)) (∫-sumInd k (λ i → P (suc i)) μ))

    massP-cells : ∀ k (P : Fin k → Hom S X BoolQ) (μ : C.Pre (XW X)) → Covers μ P →
      massP {X} μ ≈ ∑ⁿ k (λ i → massP {X} (restrict (P i) μ))
    massP-cells k P μ cov = begin
      massP {X} μ                                    ≈⟨ sym (cov (constW 1#)) ⟩
      massP {X} (reweightPre {X} (sumInd k P) μ)     ≈⟨ ∫ᴹ-reweight {X} (sumInd k P) μ (constW 1#) ⟩
      ∫ᴹ {X} μ (mulH {X} (sumInd k P) (constW 1#))
        ≈⟨ ∫ᴹ-cong {X} μ {mulH {X} (sumInd k P) (constW 1#)} {sumInd k P} (λ x → *-identityʳ _) ⟩
      ∫ᴹ {X} μ (sumInd k P)                          ≈⟨ ∫-sumInd k P μ ⟩
      ∑ⁿ k (λ i → massP {X} (restrict (P i) μ)) ∎

    massP-restrict-reweight : ∀ (P : Hom S X BoolQ) (g : Hom S X WQ) (ρ : C.Pre (XW X)) →
      massP {X} (restrict P (reweightPre {X} g ρ)) ≈ ∫ᴹ {X} (restrict P ρ) g
    massP-restrict-reweight P g ρ = begin
      massP {X} (restrict P (reweightPre {X} g ρ))   ≈⟨ massP-restrict-∫ P (reweightPre {X} g ρ) ⟩
      ∫ᴹ {X} (reweightPre {X} g ρ) (ind P)           ≈⟨ ∫ᴹ-reweight {X} g ρ (ind P) ⟩
      ∫ᴹ {X} ρ (mulH {X} g (ind P))
        ≈⟨ ∫ᴹ-cong {X} ρ {mulH {X} g (ind P)} {mulH {X} (ind P) g} (λ x → *-comm _ _) ⟩
      ∫ᴹ {X} ρ (mulH {X} (ind P) g)                  ≈⟨ sym (∫ᴹ-reweight {X} (ind P) ρ g) ⟩
      ∫ᴹ {X} (restrict P ρ) g ∎

    private
      at-const : ∀ (b : ∣ BoolQ ∣) (v γ : ∣A∣) → (Setoid._≈_ (Carrier BoolQ) b trueQ → v ≈ γ) →
        ∀ (P : Hom S X BoolQ) x → Setoid._≈_ (Carrier BoolQ) (map P ⟨$⟩ x) b →
        (map (ind P) ⟨$⟩ x) * v ≈ γ * (map (ind P) ⟨$⟩ x)
      at-const (inj₁ _) v γ h P x e = trans
        (*-cong refl (h (Setoid.refl (Carrier BoolQ)))) (*-comm _ _)
      at-const (inj₂ _) v γ h P x e = trans (*-cong ind0 refl) (trans (zeroˡ _) (sym (trans (*-cong refl ind0) (zeroʳ _))))
        where
          ind0 : map (ind P) ⟨$⟩ x ≈ 0#
          ind0 = Func.cong (map (ifQ {WQ} 1# 0#)) e

    ∫-restrict-const : ∀ (P : Hom S X BoolQ) (g : Hom S X WQ) γ →
      (∀ x → Setoid._≈_ (Carrier BoolQ) (map P ⟨$⟩ x) trueQ → map g ⟨$⟩ x ≈ γ) →
      (ρ : C.Pre (XW X)) → ∫ᴹ {X} (restrict P ρ) g ≈ γ * massP {X} (restrict P ρ)
    ∫-restrict-const P g γ h ρ = begin
      ∫ᴹ {X} (restrict P ρ) g                         ≈⟨ ∫ᴹ-reweight {X} (ind P) ρ g ⟩
      ∫ᴹ {X} ρ (mulH {X} (ind P) g)
        ≈⟨ ∫ᴹ-cong {X} ρ {mulH {X} (ind P) g} {mulH {X} (constW γ) (ind P)}
             (λ x → at-const (map P ⟨$⟩ x) (map g ⟨$⟩ x) γ (h x) P x (Setoid.refl (Carrier BoolQ))) ⟩
      ∫ᴹ {X} ρ (mulH {X} (constW γ) (ind P))          ≈⟨ cmul ρ γ (ind P) ⟩
      γ * ∫ᴹ {X} ρ (ind P)                            ≈⟨ *-cong refl (sym (massP-restrict-∫ P ρ)) ⟩
      γ * massP {X} (restrict P ρ) ∎

    ----------------------------------------------------------------------------
    -- sequences from tuples

    tupleP : ∀ n → (Fin n → ∣ X ∣) → ∣ Pow X n ∣
    tupleP zero x = tt
    tupleP (suc n) x = x zero , tupleP n (λ i → x (suc i))

    tupleL : ∀ n → (Fin n → ∣ X ∣) → ∣ ListQ X ∣
    tupleL n x = lift n , tupleP n x

    prodL-tupleL : ∀ (h : Hom S X WQ) n (x : Fin n → ∣ X ∣) →
      map (prodL h) ⟨$⟩ tupleL n x ≈ ∏ⁿ n (λ i → map h ⟨$⟩ x i)
    prodL-tupleL h zero x = refl
    prodL-tupleL h (suc n) x = *-cong refl (prodL-tupleL h n (λ i → x (suc i)))

  ------------------------------------------------------------------------------
  -- the counts of a sequence in the bins

  module _ {X : QBS S} {k : ℕ} (c : Hom S X (FinQ k)) where

    binOf : ∣ X ∣ → Fin k
    binOf x = lower (proj₁ (map c ⟨$⟩ x))

    binCount : Fin k → ∣ ListQ X ∣ → ℕ
    binCount i xs = lower (proj₁ (map (filterL (cell c i)) ⟨$⟩ xs))

    private
      not-in : ∀ i x → i ≢ binOf x → Setoid._≈_ (Carrier BoolQ) (map (cell c i) ⟨$⟩ x) falseQ
      not-in i x ne with map (cell c i) ⟨$⟩ x in eq
      ... | inj₂ _ = Setoid.refl (Carrier BoolQ)
      ... | inj₁ _ = ⊥-elim (ne (cell-disjoint c x i (binOf x)
        (Setoid.reflexive (Carrier BoolQ) eq) (cell-true c x)))

      count-own : ∀ x xs → binCount (binOf x) (map consH ⟨$⟩ (x , xs)) ≡ suc (binCount (binOf x) xs)
      count-own x xs = cong lower (proj₁ (filterL-in (cell c (binOf x)) x xs (cell-true c x)))

      count-other : ∀ i x xs → i ≢ binOf x → binCount i (map consH ⟨$⟩ (x , xs)) ≡ binCount i xs
      count-other i x xs ne = cong lower (proj₁ (filterL-out (cell c i) x xs (not-in i x ne)))

    module _ (h : Hom S X WQ) (γ : Fin k → ∣A∣) (const : ∀ x → map h ⟨$⟩ x ≈ γ (binOf x)) where

      private
        rhs : ∣ ListQ X ∣ → ∣A∣
        rhs xs = ∏ᵛ k (λ i → pw (γ i) (binCount i xs))

        step : ∀ x xs → (map h ⟨$⟩ x) * rhs xs ≈ rhs (map consH ⟨$⟩ (x , xs))
        step x xs = begin
          (map h ⟨$⟩ x) * rhs xs     ≈⟨ *-cong (const x) refl ⟩
          γ (binOf x) * rhs xs       ≈⟨ sym (∏ᵛ-bump k _ (λ i → pw (γ i) (binCount i xs)) (γ (binOf x)) (binOf x)
                                          own other) ⟩
          rhs (map consH ⟨$⟩ (x , xs)) ∎
          where
            own = Setoid.reflexive setoid (cong (pw (γ (binOf x))) (count-own x xs))
            other = λ i ne → Setoid.reflexive setoid (cong (pw (γ i)) (count-other i x xs ne))

      prodL-bins : ∀ xs → map (prodL h) ⟨$⟩ xs ≈ ∏ᵛ k (λ i → pw (γ i) (binCount i xs))
      prodL-bins (n , p) = go (lower n) p
        where
          go : ∀ n (p : ∣ Pow X n ∣) → map (prodL h) ⟨$⟩ (lift n , p) ≈ rhs (lift n , p)
          go zero p = sym (∏ᵛ-1 k)
          go (suc n) (x , p) = trans (prodL-cons h x (lift n , p))
            (trans (*-cong refl (go n p)) (step x (lift n , p)))
