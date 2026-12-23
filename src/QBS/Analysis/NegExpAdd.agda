{-# OPTIONS --safe --without-K #-}

-- `e^{−(x+y)} = e^{−x} e^{−y}` for all x and y in [0, ∞], with no bound (helper for plan 08, item 73):
--   * `negExp-zero-or-bounded`: either `negExp x ≋ 0` or x is finite (`Small x`: bounded by a rational);
--   * `negExp-⊕`: `negExp (x ⊕ y) ≋ negExp x ⊗ negExp y`.
-- Route: with excluded middle on `Small x`.  A member q ≥ 0 of `negExp x` bounds `expC x`, hence x (`1+≤expC` and the
-- Archimedean property).  A small x is at most a natural number; then `negExp-expC-nat` at x, y and x ⊕ y and
-- `Add.exp-add` give the identity without cancellation.
module QBS.Analysis.NegExpAdd where

open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Relation.Binary.PropositionalEquality.Core as ≡
open import Relation.Binary.Bundles using (module Setoid)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base as ℕ
import Data.Nat.Properties as ℕₚ
open import Data.Rational.Unnormalised.Base using (_+_; _*_; _<_; _≤_; _≃_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Analysis.RationalLemmas
  using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; 0<1; dense; inv; arch; nat; nat-mono; neg-or-nonneg; ≃-sym; ≃-trans; ≤-refl; ≤-trans; ≤-<-trans;
         <-≤-trans; ≤-≃; <-≤; ≃-<ʳ; ≃-<ˡ; +-mono-<-≤; +-identityˡ; *-comm; *-identityˡ; *-cancel-<ʳ)
open import QBS.Analysis.LowerReals
open Cut
open _⊑_
open import QBS.Analysis.Omega
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.ExpLower using (expC; 1+≤expC; natE≋; module Add)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Classical using (LEM₀)

module NegExpAdd (lem : LEM₀) where
  private
    A = LowerRealsOmega lem
  open OmegaSemiring A using () renaming (_≈_ to _≈ᴬ_; _+_ to _+ᴬ_; _*_ to _*ᴬ_; 0# to 0ᴬ; 1# to 1ᴬ;
    refl to reflᴬ; sym to symᴬ; trans to transᴬ; +-cong to +-congᴬ; *-cong to *-congᴬ; setoid to setoidᴬ)
  open OmegaSemiring A using (commutativeSemiring; +-assoc; +-identityʳ; *-identityʳ; zeroˡ; zeroʳ)
  open Exp A using (natE)
  open NegExp lem
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:*_; _:=_)

  -- x is finite: its elements are bounded by a rational
  Small : Cut → Set
  Small x = Σ ℚᵘ (λ t → ∀ r → mem x r → r < t)

  private
    -- a finite cut is at most a natural number
    below-nat : ∀ x → Small x → Σ ℕ (λ N → x ⊑ natE N)
    below-nat x (t , f) = suc k , mk⊑ λ r m → ap (proj₂ (natE≋ lem k)) r (<-≤-trans (f r m) t≤k)
      where
        k = proj₁ (arch t 0<1)
        t≤k : t ≤ nat (suc k)
        t≤k = ≤-trans (proj₂ (arch t 0<1)) (≤-trans (≤-≃ (≃-trans (*-comm (nat k) 1ℚᵘ) (*-identityˡ (nat k))))
          (nat-mono (ℕₚ.n≤1+n k)))

    -- a nonnegative element of `negExp x` bounds x
    bounds : ∀ x {q} → 0ℚᵘ ≤ q → mem (negExp x) q → Small x
    bounds x {q} 0≤q (p , q<p , f) = t , below
      where
        0<p = ≤-<-trans 0≤q q<p
        t = proj₁ (inv 0<p)
        ht = proj₂ (inv 0<p)
        da = dense (0<1)
        a = proj₁ da
        0<a = proj₁ (proj₂ da)
        a<1 = proj₂ (proj₂ da)
        below : ∀ r → mem x r → r < t
        below r m = ≤-<-trans (≤-≃ (≃-sym (+-identityˡ r))) (<-≤-trans (+-mono-<-≤ 0<a (≤-refl {r}))
          (<-≤ (*-cancel-<ʳ 0<p (≃-<ʳ (≃-sym ht) (≃-<ˡ (*-comm p (a + r)) (f (a + r) ms))))))
          where
            ms : mem (expC lem x) (a + r)
            ms = ap (1+≤expC lem x) (a + r) (a , r , a<1 , m , ≤-refl)

  private
    zero-above : ∀ x z → x ⊑ z → negExp x ≈ᴬ 0ᴬ → negExp z ≈ᴬ 0ᴬ
    zero-above x z le e = ⊑-trans (negExp-anti le) (proj₁ e) , mk⊑ (λ q q<0 → neg (negExp z) q<0)

  negExp-zero-or-bounded : ∀ x → (negExp x ≈ᴬ 0ᴬ) ⊎ Small x
  negExp-zero-or-bounded x with lem (Small x)
  ... | inj₁ s = inj₂ s
  ... | inj₂ no = inj₁ (mk⊑ go , mk⊑ (λ q q<0 → neg (negExp x) q<0))
    where
      go : ∀ q → mem (negExp x) q → q < 0ℚᵘ
      go q m with neg-or-nonneg q
      ... | inj₁ q<0 = q<0
      ... | inj₂ 0≤q = ⊥-elim (no (bounds x 0≤q m))

  ----------------------------------------------------------------------------
  -- the identity

  private
    natE-⊕ : ∀ N M → natE N +ᴬ natE M ≈ᴬ natE (N ℕ.+ M)
    natE-⊕ N zero = transᴬ (+-identityʳ _) (Setoid.reflexive setoidᴬ (≡.cong natE (≡.sym (ℕₚ.+-identityʳ N))))
    natE-⊕ N (suc M) = transᴬ (symᴬ (+-assoc _ _ _)) (transᴬ (+-congᴬ (natE-⊕ N M) reflᴬ)
      (Setoid.reflexive setoidᴬ (≡.cong natE (≡.sym (ℕₚ.+-suc N M)))))

    sum-nat : ∀ {x y N M} → x ⊑ natE N → y ⊑ natE M → (x +ᴬ y) ⊑ natE (N ℕ.+ M)
    sum-nat {N = N} {M} bx by = ⊑-trans (⊕-mono bx by) (proj₁ (natE-⊕ N M))

    -- the algebra of e^{−x} E_x = 1: no cancellation, the two identities are multiplied against e^{−(x+y)}
    split-one : ∀ {P nx ny Ex Ey Exy} → nx *ᴬ Ex ≈ᴬ 1ᴬ → ny *ᴬ Ey ≈ᴬ 1ᴬ → Exy ≈ᴬ Ex *ᴬ Ey → P *ᴬ Exy ≈ᴬ 1ᴬ →
      P ≈ᴬ nx *ᴬ ny
    split-one {P} {nx} {ny} {Ex} {Ey} {Exy} hx hy e hp = begin
      P                                          ≈⟨ symᴬ (*-identityʳ P) ⟩
      P *ᴬ 1ᴬ                                    ≈⟨ *-congᴬ reflᴬ (symᴬ (transᴬ (*-congᴬ hx hy) (*-identityʳ 1ᴬ))) ⟩
      P *ᴬ ((nx *ᴬ Ex) *ᴬ (ny *ᴬ Ey))
        ≈⟨ solve 5 (λ P a b c d → P :* ((a :* b) :* (c :* d)) := (a :* c) :* (P :* (b :* d))) reflᴬ P nx Ex ny Ey ⟩
      (nx *ᴬ ny) *ᴬ (P *ᴬ (Ex *ᴬ Ey))             ≈⟨ *-congᴬ reflᴬ (transᴬ (*-congᴬ reflᴬ (symᴬ e)) hp) ⟩
      (nx *ᴬ ny) *ᴬ 1ᴬ                           ≈⟨ *-identityʳ _ ⟩
      nx *ᴬ ny ∎
      where open SetoidReasoning setoidᴬ

    bounded-case : ∀ x y → Small x → Small y → negExp (x +ᴬ y) ≈ᴬ negExp x *ᴬ negExp y
    bounded-case x y bx by =
      split-one (negExp-expC-nat x N hx) (negExp-expC-nat y M hy) (Add.exp-add lem x y)
        (negExp-expC-nat (x +ᴬ y) (N ℕ.+ M) (sum-nat {x} {y} {N} {M} hx hy))
      where
        N = proj₁ (below-nat x bx)
        hx = proj₂ (below-nat x bx)
        M = proj₁ (below-nat y by)
        hy = proj₂ (below-nat y by)

  negExp-⊕ : ∀ x y → negExp (x +ᴬ y) ≈ᴬ negExp x *ᴬ negExp y
  negExp-⊕ x y with negExp-zero-or-bounded x | negExp-zero-or-bounded y
  ... | inj₂ bx | inj₂ by = bounded-case x y bx by
  ... | inj₁ zx | _ = transᴬ (zero-above x (x +ᴬ y) (⊕-inl x y) zx) (symᴬ (transᴬ (*-congᴬ zx reflᴬ) (zeroˡ _)))
  ... | inj₂ _ | inj₁ zy = transᴬ (zero-above y (x +ᴬ y) (⊕-inr x y) zy) (symᴬ (transᴬ (*-congᴬ reflᴬ zy) (zeroʳ _)))
