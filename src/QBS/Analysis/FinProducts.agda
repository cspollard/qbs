{-# OPTIONS --safe --without-K #-}

-- Finite sums and products over `Fin k` in an ω-semiring, and the regrouping of a product of Poisson weights
-- (plan 08, close; helper for `Example/PoissonModel`):
--   * `∑ⁿ`, `∏ᵛ`, with `∑ⁿ-cong`, `∏ᵛ-cong`, `∏ᵛ-1`, `∏ᵛ-*`, and `∏ᵛ-bump`, one factor multiplied by c;
--   * `pw-*`: (x y)ⁿ ≈ xⁿ yⁿ;  `∏ᵛ-exp`: ∏ᵢ E(aᵢ) ≈ E(∑ᵢ aᵢ) for E with E 0 ≈ 1 and E(x + y) ≈ E x · E y;
--   * `poisson-regroup`: for lᵢ ≈ γᵢ rᵢ, ∏ᵢ E(lᵢ) fᵢ lᵢ^nᵢ ≈ (E(∑ l) ∏ᵢ γᵢ^nᵢ) ∏ᵢ rᵢ^nᵢ fᵢ.
-- Route: inductions on k; no subtraction or cancellation, so everything holds at 0 and ∞.
module QBS.Analysis.FinProducts where

import Level as L
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (suc-injective)
open import Relation.Binary.PropositionalEquality.Core using (_≢_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Analysis.Omega
open import QBS.Analysis.Exp using (module Exp)

module FinProducts (A : OmegaSemiring (L.suc L.zero)) where
  open OmegaSemiring A
    using (_≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-assoc; *-identityˡ; setoid; commutativeSemiring)
    renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Exp A using (pw)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:*_; _:=_)

  ∑ⁿ : ∀ k → (Fin k → ∣A∣) → ∣A∣
  ∑ⁿ zero a = 0#
  ∑ⁿ (suc k) a = a zero + ∑ⁿ k (λ i → a (suc i))

  ∏ᵛ : ∀ k → (Fin k → ∣A∣) → ∣A∣
  ∏ᵛ zero a = 1#
  ∏ᵛ (suc k) a = a zero * ∏ᵛ k (λ i → a (suc i))

  ∑ⁿ-cong : ∀ k {a b : Fin k → ∣A∣} → (∀ i → a i ≈ b i) → ∑ⁿ k a ≈ ∑ⁿ k b
  ∑ⁿ-cong zero e = refl
  ∑ⁿ-cong (suc k) e = +-cong (e zero) (∑ⁿ-cong k (λ i → e (suc i)))

  ∏ᵛ-cong : ∀ k {a b : Fin k → ∣A∣} → (∀ i → a i ≈ b i) → ∏ᵛ k a ≈ ∏ᵛ k b
  ∏ᵛ-cong zero e = refl
  ∏ᵛ-cong (suc k) e = *-cong (e zero) (∏ᵛ-cong k (λ i → e (suc i)))

  ∏ᵛ-1 : ∀ k → ∏ᵛ k (λ _ → 1#) ≈ 1#
  ∏ᵛ-1 zero = refl
  ∏ᵛ-1 (suc k) = trans (*-identityˡ _) (∏ᵛ-1 k)

  private
    interchange : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
    interchange = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl

  ∏ᵛ-* : ∀ k (a b : Fin k → ∣A∣) → ∏ᵛ k (λ i → a i * b i) ≈ ∏ᵛ k a * ∏ᵛ k b
  ∏ᵛ-* zero a b = sym (*-identityˡ _)
  ∏ᵛ-* (suc k) a b = trans (*-cong refl (∏ᵛ-* k (λ i → a (suc i)) (λ i → b (suc i)))) (interchange _ _ _ _)

  -- multiplying the factor at j by c multiplies the product by c
  ∏ᵛ-bump : ∀ k (a b : Fin k → ∣A∣) c j → a j ≈ c * b j → (∀ i → i ≢ j → a i ≈ b i) → ∏ᵛ k a ≈ c * ∏ᵛ k b
  ∏ᵛ-bump (suc k) a b c zero at away =
    trans (*-cong at (∏ᵛ-cong k (λ i → away (suc i) (λ ())))) (*-assoc _ _ _)
  ∏ᵛ-bump (suc k) a b c (suc j) at away = begin
    a zero * ∏ᵛ k (λ i → a (suc i))        ≈⟨ *-cong (away zero (λ ())) rest ⟩
    b zero * (c * ∏ᵛ k (λ i → b (suc i)))
      ≈⟨ solve 3 (λ x c y → x :* (c :* y) := c :* (x :* y)) refl (b zero) c _ ⟩
    c * (b zero * ∏ᵛ k (λ i → b (suc i))) ∎
    where
      rest = ∏ᵛ-bump k (λ i → a (suc i)) (λ i → b (suc i)) c j at
        (λ i ne → away (suc i) (λ e → ne (suc-injective e)))

  pw-cong : ∀ {x y} n → x ≈ y → pw x n ≈ pw y n
  pw-cong zero e = refl
  pw-cong (suc n) e = *-cong e (pw-cong n e)

  pw-* : ∀ x y n → pw (x * y) n ≈ pw x n * pw y n
  pw-* x y zero = sym (*-identityˡ _)
  pw-* x y (suc n) = trans (*-cong refl (pw-* x y n)) (interchange _ _ _ _)

  module _ (E : ∣A∣ → ∣A∣) (E-cong : ∀ {x y} → x ≈ y → E x ≈ E y) (E-0 : E 0# ≈ 1#)
           (E-+ : ∀ x y → E (x + y) ≈ E x * E y) where

    ∏ᵛ-exp : ∀ k (a : Fin k → ∣A∣) → ∏ᵛ k (λ i → E (a i)) ≈ E (∑ⁿ k a)
    ∏ᵛ-exp zero a = sym E-0
    ∏ᵛ-exp (suc k) a = trans (*-cong refl (∏ᵛ-exp k (λ i → a (suc i)))) (sym (E-+ _ _))

    private
      one-bin : ∀ l γ r f n → l ≈ γ * r → E l * (f * pw l n) ≈ (E l * pw γ n) * (pw r n * f)
      one-bin l γ r f n e = begin
        E l * (f * pw l n)              ≈⟨ *-cong refl (*-cong refl (trans (pw-cong n e) (pw-* γ r n))) ⟩
        E l * (f * (pw γ n * pw r n))
          ≈⟨ solve 4 (λ a f g w → a :* (f :* (g :* w)) := (a :* g) :* (w :* f)) refl (E l) f _ _ ⟩
        (E l * pw γ n) * (pw r n * f) ∎

    poisson-regroup : ∀ k (l γ r f : Fin k → ∣A∣) (n : Fin k → ℕ) → (∀ i → l i ≈ γ i * r i) →
      ∏ᵛ k (λ i → E (l i) * (f i * pw (l i) (n i)))
        ≈ (E (∑ⁿ k l) * ∏ᵛ k (λ i → pw (γ i) (n i))) * ∏ᵛ k (λ i → pw (r i) (n i) * f i)
    poisson-regroup k l γ r f n e = begin
      ∏ᵛ k (λ i → E (l i) * (f i * pw (l i) (n i)))
        ≈⟨ ∏ᵛ-cong k (λ i → one-bin (l i) (γ i) (r i) (f i) (n i) (e i)) ⟩
      ∏ᵛ k (λ i → (E (l i) * G i) * W i)            ≈⟨ ∏ᵛ-* k (λ i → E (l i) * G i) W ⟩
      ∏ᵛ k (λ i → E (l i) * G i) * ∏ᵛ k W           ≈⟨ *-cong (∏ᵛ-* k (λ i → E (l i)) G) refl ⟩
      (∏ᵛ k (λ i → E (l i)) * ∏ᵛ k G) * ∏ᵛ k W      ≈⟨ *-cong (*-cong (∏ᵛ-exp k l) refl) refl ⟩
      (E (∑ⁿ k l) * ∏ᵛ k G) * ∏ᵛ k W ∎
      where
        G = λ i → pw (γ i) (n i)
        W = λ i → pw (r i) (n i) * f i
