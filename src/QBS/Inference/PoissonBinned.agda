{-# OPTIONS --safe --without-K #-}

-- The counts of a Poisson process in the bins of a map `c : X ⇒ FinQ k` (plan 08, close): the results of `PoissonDist`
-- on families of sets, for the cells of c, where disjointness and covering hold for every measure.  For s-finite μ:
--   * `binCounts c : ListQ X ⇒ ℕᵏ`, the vector of counts, and `binMean c μ i = μ(bin i)`, with `binMean-sum`,
--     μ(X) ≈ ∑ᵢ μ(bin i), and `binMean-reweight`, the mean ∫_{bin i} g dρ for μ = g · ρ;
--   * `countEvent c ns`, the indicator of "nᵢ points in bin i, for every i"; `countEvent-own`: it is 1 at a sequence
--     with those counts (`PoissonBins.binCount`);
--   * `counts-law-bins`, `counts-joint-bins`: P(n₀, …, n_{k−1}) = ∏ᵢ e^{−lᵢ} lᵢ^{nᵢ}/nᵢ! with lᵢ = `binMean c μ i`;
--     `counts-Indep-bins`, for μ of bounded mass;
--   * `count-lengthL`: `PoissonDist.count` is the length of the sequence.
-- Route: `PoissonDist.{counts-law, counts-joint, counts-Indep}` at `PoissonPartition.{cell, cell-disjoint, cell-covers}`;
-- `countEvent-own` is an induction on the number of bins from `PoissonDist.atQ-same`.
module QBS.Inference.PoissonBinned where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.FinProducts using (module FinProducts)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Independence using (module Independence)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ListEntries using (module ListEntries)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.PoissonRestrict using (module PoissonRestrict)
open import QBS.Continuous.PoissonPartition using (module PoissonPartition)
open import QBS.Continuous.PoissonBins using (module PoissonBins)
open import QBS.Inference.PoissonDist using (module PoissonDist)

module PoissonBinned (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; 1#; refl; trans; *-cong; *-identityˡ) renaming (Carrier to ∣A∣)
  open Exp A using (natE)
  open FinProducts A using (∑ⁿ)
  open Weights (lemOf lem₁) using (WQ)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; _≈ᴹ_; mapM; module C)
  open SFiniteReweight (lemOf lem₁) using (reweightPre)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open FinProd lem₁ using (ΠQ; tupleQ; prodⁿ; prodT; ∏ⁿ)
  open Independence lem₁ using (Indep)
  open ListQ lem₁ using (ListQ)
  open ListEntries lem₁ using (lengthL)
  open PoissonProcess lem₁ using (PPP; PPPᵖ)
  open PoissonRestrict lem₁ using (restrict; filterL)
  open PoissonPartition lem₁ using (FinQ; cell; cell-disjoint; cell-covers)
  open PoissonBins lem₁ using (binCount; massP-cells; massP-restrict-reweight)
  open PoissonDist lem₁
    using (ℕQ; numQ; count; atQ; atQ-same; poissonW; PoissonM; counts; counts-law; counts-joint; counts-Indep)
  open QBS
  open Hom

  count-lengthL : ∀ {X : QBS S} xs → Setoid._≈_ (Carrier ℕQ) (map (count {X}) ⟨$⟩ xs) (numQ (lengthL {X} xs))
  count-lengthL xs = Setoid.refl (Carrier ℕQ)

  private
    -- a product of tests that are all 1 at the point
    prodT-one : ∀ {Z : QBS S} k (f : Fin k → Hom S Z ℕQ) (h : Fin k → Hom S ℕQ WQ) z →
      (∀ i → map (h i) ⟨$⟩ (map (f i) ⟨$⟩ z) ≈ 1#) →
      map (prodT k (λ _ → ℕQ) h) ⟨$⟩ (map (tupleQ k (λ _ → ℕQ) f) ⟨$⟩ z) ≈ 1#
    prodT-one zero f h z e = refl
    prodT-one (suc k) f h z e = trans
      (*-cong (e zero) (prodT-one k (λ i → f (suc i)) (λ i → h (suc i)) z (λ i → e (suc i)))) (*-identityˡ _)

  module _ {X : QBS S} {k : ℕ} (c : Hom S X (FinQ k)) where

    binCounts : Hom S (ListQ X) (ΠQ k (λ _ → ℕQ))
    binCounts = counts k (cell c)

    -- the expected count in bin i
    binMean : C.Pre (XW X) → Fin k → ∣A∣
    binMean μ i = massP {X} (restrict (cell c i) μ)

    binMean-sum : ∀ μ → massP {X} μ ≈ ∑ⁿ k (binMean μ)
    binMean-sum μ = massP-cells k (cell c) μ (cell-covers c μ)

    binMean-reweight : ∀ (g : Hom S X WQ) (ρ : C.Pre (XW X)) i →
      binMean (reweightPre {X} g ρ) i ≈ ∫ᴹ {X} (restrict (cell c i) ρ) g
    binMean-reweight g ρ i = massP-restrict-reweight (cell c i) g ρ

    -- the indicator of "nᵢ points in bin i, for every i"
    countEvent : (Fin k → ℕ) → Hom S (ListQ X) WQ
    countEvent ns = _∘H_ S (prodT k (λ _ → ℕQ) (λ i → atQ (ns i))) binCounts

    countEvent-own : ∀ xs → map (countEvent (λ i → binCount c i xs)) ⟨$⟩ xs ≈ 1#
    countEvent-own xs = prodT-one k (λ i → _∘H_ S count (filterL (cell c i))) (λ i → atQ (binCount c i xs)) xs
      (λ i → atQ-same (binCount c i xs))

    counts-law-bins : ∀ μ → _≈ᴹ_ {ΠQ k (λ _ → ℕQ)} (mapM {ListQ X} {ΠQ k (λ _ → ℕQ)} binCounts (PPP μ))
      (prodⁿ k (λ _ → ℕQ) (λ i → PoissonM (binMean μ i)))
    counts-law-bins μ = counts-law k (cell c) μ (cell-disjoint c) (cell-covers c μ)

    counts-joint-bins : ∀ μ (ns : Fin k → ℕ) →
      ∫ᴹ {ListQ X} (PPP μ) (countEvent ns) ≈ ∏ⁿ k (λ i → poissonW (binMean μ i) (ns i))
    counts-joint-bins μ = counts-joint k (cell c) μ (cell-disjoint c) (cell-covers c μ)

    counts-Indep-bins : ∀ μ N (b : massP {X} μ ⊑ natE N) →
      Indep (PPPᵖ μ N b) k (λ _ → ℕQ) (λ i → _∘H_ S count (filterL (cell c i)))
    counts-Indep-bins μ N b = counts-Indep k (cell c) μ N b (cell-disjoint c) (cell-covers c μ)
