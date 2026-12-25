{-# OPTIONS --safe --without-K #-}

-- Uniform continuity of a finite signed test on the unit interval, with dyadic tolerances ½ⁿ (`ExpFamilyDense.tol`):
--   * `Close ε a b` : a ≤ b + ε and b ≤ a + ε, that is, |a − b| ≤ ε;
--   * `UniformlyContinuous f ff` : there is a modulus ω : ℕ → ℕ with, for all n and points x, y of [0, 1],
--     |x − y| ≤ ½^(ω n) → |f x − f y| ≤ ½ⁿ;
--   * `uc-const`: constant tests are uniformly continuous;
--   * `tol-zero`, `tol-double`: ½⁰ ≃ 1 and ½ⁿ⁺¹ + ½ⁿ⁺¹ ≃ ½ⁿ;
--   * `monomial-value`: the statistic `ExpFamilyPoly.powers k j` at x is x^(j+1), in the ring of signed values.
-- Route: `tol-double` from `Arch.half+half`, as in `ExpFamilyDense`; the powers by induction on the exponent with `ι-*`.
-- Plan 07, item 66 (b).
module QBS.Continuous.UniformTest where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Algebra.Bundles using (CommutativeRing; Semiring)
import Algebra.Definitions.RawSemiring as RawSemiringDefs
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (module UnitInterval)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPoly using (module ExpFamilyPoly)
open import QBS.Continuous.ExpFamilyDense using (module ExpFamilyDense)
open import QBS.Continuous.UnitPoint using (module UnitPoint)

module UniformTest (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _*_; _+_; 0#; refl; sym; trans; +-cong; *-cong; *-identityˡ; +-identityʳ;
    distribʳ;
    +-mono; 0-least; ≤-refl; ≤-trans)
  open Arch (lowerRealsArch lem) using (half; hp) renaming (half+half to halves)
  open Bounded A using (finite; Bnd; Sg; _≃_; mk≃; ≃-refl; ≃-trans; _+S_; 0S; 1S; ι; ι-*; *S-cong; signedRing)
  open CommutativeRing signedRing using () renaming (+-identityʳ to +S-identityʳ)
  open SubSemiring finite using (Is-0; Is-1; Is-*)
  open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-refl; ≤S-resp; +S-mono-≤)
  open UnitInterval A using (AQ)
  open SignedTest lem₁ using (SgT; FinT; constT; FinT-constT)
  open ExpWeight lem₁ using (atSg)
  open ExpFamilyPoly lem₁ using (monomial; powers)
  open ExpFamilyDense lem₁ using (tol)
  open UnitPoint lem₁ using (emb)
  open RawSemiringDefs (Semiring.rawSemiring (CommutativeRing.semiring signedRing)) using (_^_)
  open QBS AQ using (∣_∣)
  open Hom

  -- |a − b| ≤ ε
  Close : Sg → Sg → Sg → Set₁
  Close ε a b = (a ≤S b +S ε) × (b ≤S a +S ε)

  -- |x − y| ≤ ½^(ω n) → |f x − f y| ≤ ½ⁿ on [0, 1]
  UniformlyContinuous : (f : SgT AQ) → FinT f → Set₁
  UniformlyContinuous f ff = Σ[ ω ∈ (ℕ → ℕ) ] (∀ n x y →
    Close (tol (ω n)) (emb x) (emb y) → Close (tol n) (atSg f ff x) (atSg f ff y))

  tol-zero : tol 0 ≃ 1S
  tol-zero = mk≃ 0# Is-0 refl

  tol-double : ∀ m → tol (suc m) +S tol (suc m) ≃ tol m
  tol-double m = mk≃ 0# Is-0 (+-cong (+-cong twice (sym (+-identityʳ 0#))) refl)
    where
      twice : hp (suc m) + hp (suc m) ≈ hp m
      twice = trans (sym (distribʳ (hp m) half half)) (trans (*-cong halves refl) (*-identityˡ (hp m)))

  private
    pt-bnd : (x : ∣_∣) → Bnd (proj₁ x)
    pt-bnd x = proj₁ Is-1 , ≤-trans (proj₂ x) (proj₂ Is-1)

    mono-bnd : ∀ n (x : ∣_∣) → Σ[ b ∈ Bnd (map (monomial n) ⟨$⟩ x) ] ι b ≃ emb x ^ n
    mono-bnd zero x = Is-1 , mk≃ 0# Is-0 refl
    mono-bnd (suc n) x = let (b , e) = mono-bnd n x in
      Is-* (pt-bnd x) b ,
      ≃-trans {ι (Is-* (pt-bnd x) b)} (ι-* (pt-bnd x) b)
        (*S-cong {ι (pt-bnd x)} {emb x} {ι b} {emb x ^ n} (mk≃ 0# Is-0 refl) e)

  monomial-value : ∀ k (j : Fin k) (ff : FinT (powers k j)) x → atSg (powers k j) ff x ≃ emb x ^ suc (toℕ j)
  monomial-value k j ff x = let (b , e) = mono-bnd (suc (toℕ j)) x in
    ≃-trans {atSg (powers k j) ff x} {ι b} {emb x ^ suc (toℕ j)} (mk≃ 0# Is-0 refl) e

  private
    0≤tol : ∀ n → 0S ≤S tol n
    0≤tol n = ≤S-intro (+-mono 0-least ≤-refl)

    close-self : ∀ n c → Close (tol n) c c
    close-self n c = le , le
      where
        le : c ≤S c +S tol n
        le = ≤S-resp {c +S 0S} {c} {c +S tol n} {c +S tol n} (+S-identityʳ c) (≃-refl {c +S tol n})
          (+S-mono-≤ (≤S-refl {c}) (0≤tol n))

  uc-const : ∀ c → UniformlyContinuous (constT c) (FinT-constT c)
  uc-const c = (λ _ → 0) , λ n x y _ → close-self n c
