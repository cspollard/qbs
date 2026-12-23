{-# OPTIONS --safe --without-K #-}

-- The recurrence behind splitting the exponential measure (plan 08, item 72), over any `OmegaSemiring` with reciprocals
-- of the positive integers.  Arrays `a : T → ℕ → ℕ → A` and sequences `S : T → ℕ → A` are indexed by a set `T` of tests:
--   * `∑-diag`: ∑ₙ ∑_{i+j=n} a i j ≈ ∑ᵢ ∑ⱼ a i j;
--   * `diag-weighted`: (n+1) · ∑_{i+j=n+1} a i j ≈ ∑_{i+j=n} (i+1) a (i+1) j + ∑_{i+j=n} (j+1) a i (j+1);
--   * `split`: if S F 0 ≈ a F 0 0 and, whenever S F n ≈ ∑_{i+j=n} a F i j for every test F,
--       (n+1) · S F (n+1) ≈ ∑_{i+j=n} (i+1) a F (i+1) j + ∑_{i+j=n} (j+1) a F i (j+1)   for every F,
--     then S F n ≈ ∑_{i+j=n} a F i j; and `split-sum`: ∑ₙ S F n ≈ ∑ᵢ ∑ⱼ a F i j.
-- The induction hypothesis is over all tests, since taking off the first point changes the test.
-- Route: `∑_{i+j=n}` is `Cauchy.diag`; `∑-diag` by its triangle/rectangle bounds (`tri≤rect`, `rect≤tri`) and
-- `Series.psum2-flip`; `diag-weighted` from (i + j) a = i a + j a on the antidiagonal and peeling off the end where the
-- weight vanishes; `split` by induction on n, cancelling n+1 with `ExpMoments.nat-cancel`.  Nothing is subtracted.
module QBS.Analysis.ExpSplit where

import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕ
open import Data.Nat.Base using (ℕ; zero; suc)
import Relation.Binary.PropositionalEquality.Core as ≡
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Analysis.Omega using (OmegaSemiring)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Cauchy using (module Cauchy)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.ExpMoments using (module ExpMoments)

module ExpSplit {ℓ} (A : OmegaSemiring ℓ)
  (inv : ℕ → OmegaSemiring.Carrier A)
  (inv-ok : ∀ n → OmegaSemiring._≈_ A (OmegaSemiring._*_ A (inv n) (Exp.natE A (suc n))) (OmegaSemiring.1# A))
  where
  open OmegaSemiring A renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Series A using (psum; ∑ᶠ; ∑ᶠ-lub; psum≤∑ᶠ; psum2; psum2-incM; psum2-flip; psum-⨆)
  open Cauchy A using (diag; tri; rect; tri≤rect; rect≤tri; col-idx)
  open Exp A using (natE)
  open ExpMoments A inv inv-ok using (nat-cancel)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:=_)

  private
    rect-psum2 : ∀ a K N → rect a K N 0 ≈ psum2 a K N
    rect-psum2 a K N = trans
      (Series.psum-cong A (λ l → col-idx a K (ℕ.+-identityʳ l)) N)
      (psum2-flip a N K)

    tri-bound : ∀ a M → psum (λ n → diag a n 0) M ≤ ∑ᶠ (λ i → ∑ᶠ (a i))
    tri-bound a M = ≤-trans (tri≤rect a M M 0 ℕ.≤-refl)
      (≤-trans (≤-reflexive (rect-psum2 a M M))
        (≤-trans (Series.psum-mono A (λ i → psum≤∑ᶠ (a i) M) M) (psum≤∑ᶠ (λ i → ∑ᶠ (a i)) M)))

    rows-bound : ∀ a K → psum (λ i → ∑ᶠ (a i)) K ≤ ∑ᶠ (λ n → diag a n 0)
    rows-bound a K = ≤-trans (≤-reflexive (psum-⨆ a K))
      (⨆-lub (psum2 a K) (psum2-incM a K) (λ N →
        ≤-trans (≤-reflexive (sym (rect-psum2 a K N)))
          (≤-trans (rect≤tri a K N 0) (psum≤∑ᶠ (λ n → diag a n 0) (N ℕ.+ K)))))

  -- the sum over the antidiagonals is the iterated sum
  ∑-diag : ∀ a → ∑ᶠ (λ n → diag a n 0) ≈ ∑ᶠ (λ i → ∑ᶠ (a i))
  ∑-diag a = ≤-antisym (∑ᶠ-lub (tri-bound a)) (∑ᶠ-lub (rows-bound a))

  ----------------------------------------------------------------------------
  -- congruence and additivity on an antidiagonal

  diag-cong : ∀ {g h : ℕ → ℕ → ∣A∣} n m → (∀ i j → i ℕ.+ j ≡.≡ n ℕ.+ m → g i j ≈ h i j) → diag g n m ≈ diag h n m
  diag-cong zero m e = e 0 m ≡.refl
  diag-cong (suc n) m e = +-cong (e (suc n) m ≡.refl) (diag-cong n (suc m) (λ i j p → e i j (≡.trans p (ℕ.+-suc n m))))

  diag-+ : ∀ g h n m → diag (λ i j → g i j + h i j) n m ≈ diag g n m + diag h n m
  diag-+ g h zero m = refl
  diag-+ g h (suc n) m = trans (+-cong refl (diag-+ g h n (suc m)))
    (solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl
      (g (suc n) m) (h (suc n) m) (diag g n (suc m)) (diag h n (suc m)))

  diag-scale : ∀ c g n m → diag (λ i j → c * g i j) n m ≈ c * diag g n m
  diag-scale c g zero m = refl
  diag-scale c g (suc n) m = trans (+-cong refl (diag-scale c g n (suc m))) (sym (distribˡ _ _ _))

  -- peeling off the term with first index 0
  diag-first : ∀ g n m → diag g (suc n) m ≈ g 0 (suc (n ℕ.+ m)) + diag (λ i j → g (suc i) j) n m
  diag-first g zero m = +-comm _ _
  diag-first g (suc n) m = begin
    g (suc (suc n)) m + diag g (suc n) (suc m)    ≈⟨ +-cong refl (diag-first g n (suc m)) ⟩
    g (suc (suc n)) m + (g 0 (suc (n ℕ.+ suc m)) + D)
      ≈⟨ +-cong refl (+-cong (reflexive (≡.cong (λ k → g 0 (suc k)) (ℕ.+-suc n m))) refl) ⟩
    g (suc (suc n)) m + (g 0 (suc (suc n ℕ.+ m)) + D)
      ≈⟨ solve 3 (λ a b c → a :+ (b :+ c) := b :+ (a :+ c)) refl (g (suc (suc n)) m) (g 0 (suc (suc n ℕ.+ m))) D ⟩
    g 0 (suc (suc n ℕ.+ m)) + (g (suc (suc n)) m + D) ∎
    where D = diag (λ i j → g (suc i) j) n (suc m)

  -- peeling off the term with second index m
  diag-last : ∀ g n m → diag g (suc n) m ≈ g (suc n) m + diag (λ i j → g i (suc j)) n m
  diag-last g zero m = refl
  diag-last g (suc n) m = +-cong refl (diag-last g n (suc m))

  ----------------------------------------------------------------------------
  -- the weighted antidiagonal

  natE-+ : ∀ i j → natE (i ℕ.+ j) ≈ natE i + natE j
  natE-+ zero j = sym (+-identityˡ _)
  natE-+ (suc i) j = trans (+-cong (natE-+ i j) refl)
    (solve 3 (λ a b o → (a :+ b) :+ o := (a :+ o) :+ b) refl (natE i) (natE j) 1#)

  module _ (a : ℕ → ℕ → ∣A∣) where
    private
      a₁ a₂ : ℕ → ℕ → ∣A∣
      a₁ i j = natE i * a i j
      a₂ i j = natE j * a i j

      split-weight : ∀ n m → natE (n ℕ.+ m) * diag a n m ≈ diag a₁ n m + diag a₂ n m
      split-weight n m = begin
        natE (n ℕ.+ m) * diag a n m                 ≈⟨ sym (diag-scale _ a n m) ⟩
        diag (λ i j → natE (n ℕ.+ m) * a i j) n m
          ≈⟨ diag-cong n m (λ i j p → trans (*-cong (reflexive (≡.cong natE (≡.sym p))) refl)
                                        (trans (*-cong (natE-+ i j) refl) (distribʳ _ _ _))) ⟩
        diag (λ i j → a₁ i j + a₂ i j) n m          ≈⟨ diag-+ a₁ a₂ n m ⟩
        diag a₁ n m + diag a₂ n m ∎

      first : ∀ n → diag a₁ (suc n) 0 ≈ diag (λ i j → natE (suc i) * a (suc i) j) n 0
      first n = trans (diag-first a₁ n 0) (trans (+-cong (zeroˡ _) refl) (+-identityˡ _))

      last : ∀ n → diag a₂ (suc n) 0 ≈ diag (λ i j → natE (suc j) * a i (suc j)) n 0
      last n = trans (diag-last a₂ n 0) (trans (+-cong (zeroˡ _) refl) (+-identityˡ _))

    diag-weighted : ∀ n → natE (suc n) * diag a (suc n) 0 ≈
      diag (λ i j → natE (suc i) * a (suc i) j) n 0 + diag (λ i j → natE (suc j) * a i (suc j)) n 0
    diag-weighted n = begin
      natE (suc n) * diag a (suc n) 0
        ≈⟨ *-cong (reflexive (≡.cong (λ k → natE (suc k)) (≡.sym (ℕ.+-identityʳ n)))) refl ⟩
      natE (suc n ℕ.+ 0) * diag a (suc n) 0        ≈⟨ split-weight (suc n) 0 ⟩
      diag a₁ (suc n) 0 + diag a₂ (suc n) 0        ≈⟨ +-cong (first n) (last n) ⟩
      diag (λ i j → natE (suc i) * a (suc i) j) n 0 + diag (λ i j → natE (suc j) * a i (suc j)) n 0 ∎

  ----------------------------------------------------------------------------
  -- the induction over tests

  module _ {t} {T : Set t} (S : T → ℕ → ∣A∣) (a : T → ℕ → ℕ → ∣A∣)
    (zero-ok : ∀ F → S F 0 ≈ a F 0 0)
    (step : ∀ n → (∀ F → S F n ≈ diag (a F) n 0) → ∀ F → natE (suc n) * S F (suc n) ≈
      diag (λ i j → natE (suc i) * a F (suc i) j) n 0 + diag (λ i j → natE (suc j) * a F i (suc j)) n 0)
    where

    split : ∀ n F → S F n ≈ diag (a F) n 0
    split zero F = zero-ok F
    split (suc n) F = nat-cancel n (trans (step n (split n) F) (sym (diag-weighted (a F) n)))

    split-sum : ∀ F → ∑ᶠ (S F) ≈ ∑ᶠ (λ i → ∑ᶠ (a F i))
    split-sum F = trans (Series.∑ᶠ-cong A (λ n → split n F)) (∑-diag (a F))
