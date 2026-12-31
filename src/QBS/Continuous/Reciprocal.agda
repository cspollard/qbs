{-# OPTIONS --safe --without-K #-}

-- The reciprocal on [0, ∞] as a test (`plans/09-bh-weight.md`, item M3; used for weights n / Σᵢ r(xᵢ)).
--   * `recipH : WQ ⇒ WQ`, `a ↦ 1/a` with 1/0 = ∞ and 1/∞ = 0 (`LogRecip.recC`; `recipH-pt`);
--   * `recip-mul≤1`: a · (1/a) ≤ 1 for every a;
--   * `recip-mul`: a · (1/a) ≈ 1 when a is finite and not 0;
--   * `recip-bnd`: 1/a is finite when a is not 0.
-- Route: `recipH` is `MonoTest.antiH recC`, since `recC` is decreasing.  A non-zero a has a positive rational member
-- (excluded middle); then the product is `LogRecip.recC-mul≤1` and `recC-mul` with `LebesgueShiftAlg.bnd-rat`, and
-- `recip-bnd` is `recC-bndQ` with `MonusAlg.rat-bnd`.
module QBS.Continuous.Reciprocal where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ) renaming (_<_ to _<ℚ_; _*_ to _*ℚ_; _≃_ to _≃ℚ_)
open import Data.Rational.Unnormalised.Properties using (≤-<-trans)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.LowerReals using (module Cut; mk⊑)
open import QBS.Analysis.RationalLemmas using (neg-or-nonneg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.MonoTest using (module MonoTest)
open import QBS.Continuous.LogRecip using (recC; recC-cong; recC-anti; recC-bndQ; module LogRecip)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.MonusAlg using (module MonusAlg)

open Cut using (mem; open′)

module Reciprocal (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _*_; 0#; 1#; trans; *-comm; ≤-reflexive; ≤-trans) renaming (Carrier to ∣A∣)
  open Bounded A using (Bnd)
  open Weights (lemOf lem₁) using (WQ)
  open MonoTest lem₁ using (antiH)
  open LogRecip (lemOf lem₁) using (recC-mul≤1; recC-mul)
  open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
  open MonusAlg lem₁ using (rat-bnd)
  open Hom

  recipH : Hom S WQ WQ
  recipH = antiH recC recC-cong recC-anti

  recipH-pt : ∀ a → map recipH ⟨$⟩ a ≈ recC a
  recipH-pt a = OmegaSemiring.refl A

  recip-mul≤1 : ∀ a → a * recC a ≤ 1#
  recip-mul≤1 a = ≤-trans (≤-reflexive (*-comm a (recC a))) (recC-mul≤1 a)

  -- a lower real other than 0 has a positive rational member
  posMem : ∀ a → (a ≈ 0# → ⊥) → Σ ℚᵘ (λ s → 0ℚᵘ <ℚ s × mem a s)
  posMem a nz with lemOf lem₁ (Σ ℚᵘ (λ s → 0ℚᵘ <ℚ s × mem a s))
  ... | inj₁ w = w
  ... | inj₂ none = ⊥-elim (nz (mk⊑ below , mk⊑ (λ q lt → Cut.neg a lt)))
    where
      below : ∀ q → mem a q → q <ℚ 0ℚᵘ
      below q m with neg-or-nonneg q
      ... | inj₁ lt = lt
      ... | inj₂ 0≤q = let s , q<s , ms = open′ a m in ⊥-elim (none (s , ≤-<-trans 0≤q q<s , ms))

  recip-mul : ∀ a → (a ≈ 0# → ⊥) → Bnd a → a * recC a ≈ 1#
  recip-mul a nz fa = trans (*-comm a (recC a)) (recC-mul a (proj₁ bd) (proj₂ bd) (proj₁ (proj₂ p)) (proj₂ (proj₂ p)))
    where
      bd = bnd-rat a fa
      p = posMem a nz

  recip-bnd : ∀ a → (a ≈ 0# → ⊥) → Bnd (recC a)
  recip-bnd a nz = rat-bnd (recC a) (recC-bndQ (posMem a nz))
