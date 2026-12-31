{-# OPTIONS --safe --without-K #-}

-- Series of tests (`plans/09-bh-weight.md`, item M1).  For h : ℕ → (X ⇒ WQ):
--   * `psumH h n`, the test x ↦ Σ_{i<n} hᵢ(x), and `serH h`, x ↦ Σᵢ hᵢ(x) (`psumH-pt`, `serH-pt` against
--     `Series.psum` and `∑ᶠ`);
--   * `∫-serH`: ∫ (Σᵢ hᵢ) dp = Σᵢ ∫ hᵢ dp for any s-finite p.
-- Route: partial sums by `FatouAux.addX`, the series as their supremum (`SupTest.supH`), and `SupTest.∫ᴹ-sup`.
module QBS.Continuous.TestSeries where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest; union-cong)
open import QBS.Continuous.FinSum using (module FinSum)

module TestSeries (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; 0#; refl; trans; +-cong; ≤-+ʳ)
  open Series A using (psum; ∑ᶠ)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open SupTest (lemOf lem₁) using (supH; supH-pt; ∫ᴹ-sup)
  open FinSum lem₁ using (∫-sumH)
  open Hom

  module _ {X : QBS S} (h : ℕ → Hom S X WQ) where

    psumH : ℕ → Hom S X WQ
    psumH zero = constW {X} 0#
    psumH (suc n) = addX (psumH n) (h n)

    serH : Hom S X WQ
    serH = supH psumH

    psumH-pt : ∀ n x → map (psumH n) ⟨$⟩ x ≈ psum (λ i → map (h i) ⟨$⟩ x) n
    psumH-pt zero x = refl
    psumH-pt (suc n) x = +-cong (psumH-pt n x) refl

    serH-pt : ∀ x → map serH ⟨$⟩ x ≈ ∑ᶠ (λ i → map (h i) ⟨$⟩ x)
    serH-pt x = trans (supH-pt psumH x) (union-cong (λ n → psumH-pt n x))

    ∫-psumH : ∀ (p : C.Pre (XW X)) n → ∫ᴹ {X} p (psumH n) ≈ psum (λ i → ∫ᴹ {X} p (h i)) n
    ∫-psumH p zero = ∫-sumH {X} p zero (λ ())
    ∫-psumH p (suc n) = trans (∫ᴹ-addX {X} p (psumH n) (h n)) (+-cong (∫-psumH p n) refl)

    ∫-serH : ∀ (p : C.Pre (XW X)) → ∫ᴹ {X} p serH ≈ ∑ᶠ (λ i → ∫ᴹ {X} p (h i))
    ∫-serH p = trans (∫ᴹ-sup p psumH (λ n x → ≤-+ʳ)) (union-cong (λ n → ∫-psumH p n))
