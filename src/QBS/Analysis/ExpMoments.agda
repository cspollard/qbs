{-# OPTIONS --safe --without-K #-}

-- The sums of the recurrences behind the first two moments of the exponential measure (plan 08, item 76), over any
-- `OmegaSemiring` with reciprocals of the positive integers.  With `tₙ = xⁿ/n!`:
--   * `nat-cancel`: n+1 cancels;  `ι-nat`: (n+1) · 1/(n+1)! ≈ 1/n!;
--   * `First`: if a₀ ≈ 0 and (n+1) aₙ₊₁ ≈ F tₙ + x aₙ, then aₙ₊₁ ≈ F tₙ (`a-suc`) and ∑ aₙ ≈ exp x · F (`a-sum`);
--   * `Second`: if moreover c is such an array for G, b₀ ≈ 0 and (n+1) bₙ₊₁ ≈ H tₙ + (G aₙ + F cₙ) + x bₙ, then
--     bₙ₊₂ ≈ H tₙ₊₁ + F G tₙ (`b-suc`) and ∑ bₙ ≈ exp x · (H + F G) (`b-sum`).
-- Route: induction on n, with `Exp.WithInv.Add.tx` for x tₙ ≈ (n+1) tₙ₊₁ and `nat-cancel`; the sums by
-- `Series.∑ᶠ-shift`, `∑ᶠ-scale` and `∑ᶠ-+`.  Everything holds at x = ∞ with no case split.
module QBS.Analysis.ExpMoments where

open import Data.Nat.Base using (ℕ; zero; suc)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Analysis.Omega using (OmegaSemiring)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Exp using (module Exp)

module ExpMoments {ℓ} (A : OmegaSemiring ℓ)
  (inv : ℕ → OmegaSemiring.Carrier A)
  (inv-ok : ∀ n → OmegaSemiring._≈_ A (OmegaSemiring._*_ A (inv n) (Exp.natE A (suc n))) (OmegaSemiring.1# A))
  where
  open OmegaSemiring A renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Series A using (∑ᶠ; ∑ᶠ-cong; ∑ᶠ-shift; ∑ᶠ-scale; ∑ᶠ-+)
  open Exp A using (natE; module WithInv)
  open WithInv inv inv-ok using (ι; term; exp; module Add)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
    using (solve; _:+_; _:*_; _:=_; con)

  term-suc : ∀ x n → natE (suc n) * term x (suc n) ≈ x * term x n
  term-suc x n = Add.tx x x x n

  inv-cancel : ∀ n a → inv n * (natE (suc n) * a) ≈ a
  inv-cancel n a = begin
    inv n * (natE (suc n) * a)  ≈⟨ sym (*-assoc _ _ _) ⟩
    (inv n * natE (suc n)) * a  ≈⟨ *-cong (inv-ok n) refl ⟩
    1# * a                      ≈⟨ *-identityˡ a ⟩
    a ∎

  nat-cancel : ∀ n {a b} → natE (suc n) * a ≈ natE (suc n) * b → a ≈ b
  nat-cancel n {a} {b} e = begin
    a                           ≈⟨ sym (inv-cancel n a) ⟩
    inv n * (natE (suc n) * a)  ≈⟨ *-cong refl e ⟩
    inv n * (natE (suc n) * b)  ≈⟨ inv-cancel n b ⟩
    b ∎

  ι-nat : ∀ n → natE (suc n) * ι (suc n) ≈ ι n
  ι-nat n = begin
    natE (suc n) * (inv n * ι n)  ≈⟨ solve 3 (λ N I L → N :* (I :* L) := (I :* N) :* L) refl (natE (suc n)) (inv n) (ι n) ⟩
    (inv n * natE (suc n)) * ι n  ≈⟨ *-cong (inv-ok n) refl ⟩
    1# * ι n                      ≈⟨ *-identityˡ _ ⟩
    ι n ∎

  ----------------------------------------------------------------------------
  -- the first moment

  module First (x F : ∣A∣) (a : ℕ → ∣A∣) (a0 : a 0 ≈ 0#)
    (rec : ∀ n → natE (suc n) * a (suc n) ≈ F * term x n + x * a n) where

    private
      step : ∀ n → a (suc n) ≈ F * term x n → natE (suc (suc n)) * a (suc (suc n)) ≈
             natE (suc (suc n)) * (F * term x (suc n))
      step n ih = begin
        natE (suc (suc n)) * a (suc (suc n))        ≈⟨ rec (suc n) ⟩
        F * term x (suc n) + x * a (suc n)          ≈⟨ +-cong refl (*-cong refl ih) ⟩
        F * term x (suc n) + x * (F * term x n)
          ≈⟨ solve 4 (λ F T X S → F :* T :+ X :* (F :* S) := F :* T :+ F :* (X :* S)) refl F (term x (suc n)) x (term x n) ⟩
        F * term x (suc n) + F * (x * term x n)     ≈⟨ +-cong refl (*-cong refl (sym (term-suc x n))) ⟩
        F * term x (suc n) + F * (natE (suc n) * term x (suc n))
          ≈⟨ solve 3 (λ F T N → F :* T :+ F :* (N :* T) := (N :+ con 1) :* (F :* T)) refl F (term x (suc n)) (natE (suc n)) ⟩
        natE (suc (suc n)) * (F * term x (suc n)) ∎

    a-suc : ∀ n → a (suc n) ≈ F * term x n
    a-suc zero = nat-cancel 0 (begin
      natE 1 * a 1                ≈⟨ rec 0 ⟩
      F * term x 0 + x * a 0      ≈⟨ +-cong refl (trans (*-cong refl a0) (zeroʳ x)) ⟩
      F * term x 0 + 0#           ≈⟨ +-identityʳ _ ⟩
      F * term x 0                ≈⟨ sym (trans (*-cong (+-identityˡ 1#) refl) (*-identityˡ _)) ⟩
      natE 1 * (F * term x 0) ∎)
    a-suc (suc n) = nat-cancel (suc n) (step n (a-suc n))

    a-sum : ∑ᶠ a ≈ exp x * F
    a-sum = begin
      ∑ᶠ a                             ≈⟨ ∑ᶠ-shift a ⟩
      a 0 + ∑ᶠ (λ n → a (suc n))       ≈⟨ +-cong a0 (∑ᶠ-cong a-suc) ⟩
      0# + ∑ᶠ (λ n → F * term x n)     ≈⟨ +-identityˡ _ ⟩
      ∑ᶠ (λ n → F * term x n)          ≈⟨ sym (∑ᶠ-scale F (term x)) ⟩
      F * exp x                        ≈⟨ *-comm _ _ ⟩
      exp x * F ∎

  ----------------------------------------------------------------------------
  -- the second moment

  module Second (x F G H : ∣A∣) (a c b : ℕ → ∣A∣) (a0 : a 0 ≈ 0#) (c0 : c 0 ≈ 0#) (b0 : b 0 ≈ 0#)
    (a-suc : ∀ n → a (suc n) ≈ F * term x n) (c-suc : ∀ n → c (suc n) ≈ G * term x n)
    (rec : ∀ n → natE (suc n) * b (suc n) ≈ (H * term x n + (G * a n + F * c n)) + x * b n) where

    b1 : b 1 ≈ H * term x 0
    b1 = nat-cancel 0 (begin
      natE 1 * b 1                                    ≈⟨ rec 0 ⟩
      (H * term x 0 + (G * a 0 + F * c 0)) + x * b 0
        ≈⟨ +-cong (+-cong refl (+-cong (*-cong refl a0) (*-cong refl c0))) (*-cong refl b0) ⟩
      (H * term x 0 + (G * 0# + F * 0#)) + x * 0#
        ≈⟨ solve 4 (λ S G F X → (S :+ (G :* con 0 :+ F :* con 0)) :+ X :* con 0 := S) refl (H * term x 0) G F x ⟩
      H * term x 0                                    ≈⟨ sym (trans (*-cong (+-identityˡ 1#) refl) (*-identityˡ _)) ⟩
      natE 1 * (H * term x 0) ∎)

    -- G aₙ₊₁ + F cₙ₊₁
    private
      cross : ∀ n → G * a (suc n) + F * c (suc n) ≈ (F * G) * term x n + (F * G) * term x n
      cross n = trans (+-cong (*-cong refl (a-suc n)) (*-cong refl (c-suc n)))
        (solve 3 (λ F G T → G :* (F :* T) :+ F :* (G :* T) := (F :* G) :* T :+ (F :* G) :* T) refl F G (term x n))

      base : natE 2 * b 2 ≈ natE 2 * (H * term x 1 + (F * G) * term x 0)
      base = begin
        natE 2 * b 2                                        ≈⟨ rec 1 ⟩
        (H * term x 1 + (G * a 1 + F * c 1)) + x * b 1      ≈⟨ +-cong (+-cong refl (cross 0)) (*-cong refl b1) ⟩
        (H * term x 1 + (P + P)) + x * (H * term x 0)
          ≈⟨ +-cong refl (solve 3 (λ X H T → X :* (H :* T) := H :* (X :* T)) refl x H (term x 0)) ⟩
        (H * term x 1 + (P + P)) + H * (x * term x 0)       ≈⟨ +-cong refl (*-cong refl (sym (term-suc x 0))) ⟩
        (H * term x 1 + (P + P)) + H * (natE 1 * term x 1)
          ≈⟨ solve 3 (λ H T P → (H :* T :+ (P :+ P)) :+ H :* ((con 0 :+ con 1) :* T)
                := ((con 0 :+ con 1) :+ con 1) :* (H :* T :+ P)) refl H (term x 1) P ⟩
        natE 2 * (H * term x 1 + P) ∎
        where P = (F * G) * term x 0

      -- x · bₙ₊₂ raises the index of its two terms
      collect : ∀ n Q →
        (H * term x (suc (suc n)) + (Q * term x (suc n) + Q * term x (suc n))) + x * (H * term x (suc n) + Q * term x n)
          ≈ natE (suc (suc (suc n))) * (H * term x (suc (suc n)) + Q * term x (suc n))
      collect n Q = begin
        (H * T2 + (Q * T1 + Q * T1)) + x * (H * T1 + Q * T0)
          ≈⟨ +-cong refl (solve 5 (λ X H T Q S → X :* (H :* T :+ Q :* S) := H :* (X :* T) :+ Q :* (X :* S)) refl x H T1 Q T0) ⟩
        (H * T2 + (Q * T1 + Q * T1)) + (H * (x * T1) + Q * (x * T0))
          ≈⟨ +-cong refl (+-cong (*-cong refl (sym (term-suc x (suc n)))) (*-cong refl (sym (term-suc x n)))) ⟩
        (H * T2 + (Q * T1 + Q * T1)) + (H * (natE (suc (suc n)) * T2) + Q * (natE (suc n) * T1))
          ≈⟨ solve 5 (λ H T2 Q T1 N → (H :* T2 :+ (Q :* T1 :+ Q :* T1)) :+ (H :* ((N :+ con 1) :* T2) :+ Q :* (N :* T1))
                := ((N :+ con 1) :+ con 1) :* (H :* T2 :+ Q :* T1)) refl H T2 Q T1 (natE (suc n)) ⟩
        natE (suc (suc (suc n))) * (H * T2 + Q * T1) ∎
        where
          T0 = term x n
          T1 = term x (suc n)
          T2 = term x (suc (suc n))

      step : ∀ n → b (suc (suc n)) ≈ H * term x (suc n) + (F * G) * term x n →
             natE (suc (suc (suc n))) * b (suc (suc (suc n))) ≈
             natE (suc (suc (suc n))) * (H * term x (suc (suc n)) + (F * G) * term x (suc n))
      step n ih = begin
        natE (suc (suc (suc n))) * b (suc (suc (suc n)))    ≈⟨ rec (suc (suc n)) ⟩
        (H * T2 + (G * a (suc (suc n)) + F * c (suc (suc n)))) + x * b (suc (suc n))
          ≈⟨ +-cong (+-cong refl (cross (suc n))) (*-cong refl ih) ⟩
        (H * T2 + ((F * G) * T1 + (F * G) * T1)) + x * (H * T1 + (F * G) * term x n)
          ≈⟨ collect n (F * G) ⟩
        natE (suc (suc (suc n))) * (H * T2 + (F * G) * T1) ∎
        where
          T1 = term x (suc n)
          T2 = term x (suc (suc n))

    b-suc : ∀ n → b (suc (suc n)) ≈ H * term x (suc n) + (F * G) * term x n
    b-suc zero = nat-cancel 1 base
    b-suc (suc n) = nat-cancel (suc (suc n)) (step n (b-suc n))

    private
      tails : ∑ᶠ (λ n → b (suc (suc n))) ≈ H * ∑ᶠ (λ n → term x (suc n)) + (F * G) * exp x
      tails = begin
        ∑ᶠ (λ n → b (suc (suc n)))                                  ≈⟨ ∑ᶠ-cong b-suc ⟩
        ∑ᶠ (λ n → H * term x (suc n) + (F * G) * term x n)          ≈⟨ ∑ᶠ-+ _ _ ⟩
        ∑ᶠ (λ n → H * term x (suc n)) + ∑ᶠ (λ n → (F * G) * term x n)
          ≈⟨ +-cong (sym (∑ᶠ-scale H _)) (sym (∑ᶠ-scale (F * G) _)) ⟩
        H * ∑ᶠ (λ n → term x (suc n)) + (F * G) * exp x ∎

    b-sum : ∑ᶠ b ≈ exp x * (H + F * G)
    b-sum = begin
      ∑ᶠ b                                                      ≈⟨ ∑ᶠ-shift b ⟩
      b 0 + ∑ᶠ (λ n → b (suc n))                                ≈⟨ +-cong b0 (∑ᶠ-shift (λ n → b (suc n))) ⟩
      0# + (b 1 + ∑ᶠ (λ n → b (suc (suc n))))                   ≈⟨ trans (+-identityˡ _) (+-cong b1 tails) ⟩
      H * term x 0 + (H * T′ + (F * G) * exp x)
        ≈⟨ solve 4 (λ H T S U → H :* T :+ (H :* S :+ U) := H :* (T :+ S) :+ U) refl H (term x 0) T′ ((F * G) * exp x) ⟩
      H * (term x 0 + T′) + (F * G) * exp x
        ≈⟨ +-cong (*-cong refl (sym (∑ᶠ-shift (term x)))) refl ⟩
      H * exp x + (F * G) * exp x
        ≈⟨ solve 3 (λ H P E → H :* E :+ P :* E := E :* (H :+ P)) refl H (F * G) (exp x) ⟩
      exp x * (H + F * G) ∎
      where T′ = ∑ᶠ (λ n → term x (suc n))
