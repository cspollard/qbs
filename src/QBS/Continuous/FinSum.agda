{-# OPTIONS --safe --without-K #-}

-- Finite sums of tests (helper for `Continuous/SymmetricInt`).
-- For F : Fin m → (X ⇒ WQ):
--   * `sumH m F`, the test x ↦ Σᵢ Fᵢ(x) (`sumH-pt` against the standard library's `sum`);
--   * `∫-sumH`: its integral is the sum of the integrals.
-- Route: induction on m, with `FatouAux.addX` and `∫ᴹ-addX`.
module QBS.Continuous.FinSum where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (zero; suc)
open import Algebra.Bundles using (CommutativeSemiring)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)

module FinSum (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; 0#; refl; sym; trans; +-cong; zeroˡ; commutativeSemiring) renaming (Carrier to ∣A∣)
  open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring commutativeSemiring) using (sum)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open Product (lemOf lem₁) using (cmul)
  open Hom

  sumH : ∀ {X : QBS S} m → (Fin m → Hom S X WQ) → Hom S X WQ
  sumH {X} zero F = constW {X} 0#
  sumH {X} (suc m) F = addX (F zero) (sumH m (λ i → F (suc i)))

  sumH-pt : ∀ {X : QBS S} m (F : Fin m → Hom S X WQ) x → map (sumH m F) ⟨$⟩ x ≈ sum (λ i → map (F i) ⟨$⟩ x)
  sumH-pt zero F x = refl
  sumH-pt (suc m) F x = +-cong refl (sumH-pt m (λ i → F (suc i)) x)

  ∫-sumH : ∀ {X : QBS S} (p : C.Pre (XW X)) m (F : Fin m → Hom S X WQ) → ∫ᴹ {X} p (sumH m F) ≈ sum (λ i → ∫ᴹ {X} p (F i))
  ∫-sumH {X} p zero F = trans (∫ᴹ-cong {X} p {constW {X} 0#} {mulH {X} (constW {X} 0#) (constW {X} 0#)} (λ _ → sym (zeroˡ 0#)))
    (trans (cmul p 0# (constW {X} 0#)) (zeroˡ _))
  ∫-sumH {X} p (suc m) F = trans (∫ᴹ-addX {X} p (F zero) (sumH m (λ i → F (suc i)))) (+-cong refl (∫-sumH p m (λ i → F (suc i))))
