{-# OPTIONS --safe --without-K #-}

-- The logarithm of a product with an exponential weight, with no condition on the other factor (plan 07, item 62;
-- used by `Continuous/ExpFamilyProj`).  For every x ∈ [0, ∞] and every signed value s, `log-expW-mul` is
-- log (x e^{s}) = log x + s on the parts, cross-added:
-- log⁺(x e^{s}) + (log⁻ x + s⁻) ≈ (log⁺ x + s⁺) + log⁻(x e^{s}).
-- So it holds where x = 0 (both sides ∞) and where x = ∞ (both sides ∞), as a density may be.
-- Route: three cases.  x ≈ 0 (`XLog.nonpos`): log⁻ 0 = log⁺ (1/0) = ∞.  x ≈ ∞: log⁺ ∞ = ∞, and ∞ e^{s} = ∞ since
-- e^{s} is positive (`InfAlg.TopMulPos.top-pos`).  Otherwise `SignedLog.log-mul` and `ExpWeight.log-expW`, cancelling
-- the finite witness.
module QBS.Continuous.ExpFamilyProjAux where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Rational.Unnormalised.Base using () renaming (_+_ to _+ℚ_; _*_ to _*ℚ_; _<_ to _<ℚ_)

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.RationalLemmas using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; 0<1; lt-add; neg-or-nonneg; <-trans; ≤-<-trans;
  ≤-trans; <-≤; ≤-≃; <-irrefl; ≃-refl; *-comm; *-zeroˡ; *-mono-≤-nn)
  renaming (≃-trans to ≃ℚ-trans)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑; _≋_; oneC; zeroC; infC)
open import QBS.Analysis.LowerRealsMin using () renaming (_⊓_ to _⊓ᵐ_)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Continuous.LogRat using (rc)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.XLog using (module XLog)
open import QBS.Continuous.InfAlg using (module InfAlg; module TopMulPos)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)

module ExpFamilyProjAux (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _+_; _*_; 0#; refl; sym; trans; +-cong; *-cong; +-comm; zeroˡ; ≤-antisym; 0-least;
    ≤-reflexive)
  open Bounded A using (Sg; _≃_; mk≃; ≃-trans; +S-cong; _+S_; Bnd; finite)
  open Sg
  open SubSemiring finite using (Is-0)
  open SignedLog lem₁ using (PosQ; logS; logP; logN; logP-cong; logN-cong; logP-mono; log-mul; PosQ-mul; BndQ-mul)
  open ExpWeight lem₁ using (expW; expW-pos; expW-bnd; expC-bnd; log-expW)
  open XLog lem₁ using (nonpos)
  open InfAlg lem₁ using (cancel-bnd; not-bnd-top; top-sum)
  open TopMulPos using (top-pos)
  open MonusAlg lem₁ using (rat-bnd)
  open LebesgueShiftAlg lem using (bnd-rat)
  open _⊑_ using (ap)
  open Cut using (mem)

  -- log⁺ ∞ = ∞: for q ≥ 0, e^{q+1} is a bounded cut, so it lies below a rational
  logP-top : infC ⊑ logP infC
  logP-top = mk⊑ (λ q _ → body q (neg-or-nonneg q))
    where
      body : ∀ q → _ → mem (logP infC) q
      body q (inj₁ q<0) = inj₁ q<0
      body q (inj₂ 0≤q) = inj₂ (p , lt-add 0<1 , M , tt , bound)
        where
          p = q +ℚ 1ℚᵘ
          bp : Bnd (rc p)
          bp = rat-bnd (rc p) (p , λ { t (inj₁ lt) → lt ; t (inj₂ lt) → <-trans lt (≤-<-trans 0≤q (lt-add 0<1)) })
          B = expC-bnd {rc p} bp
          M = proj₁ B
          bound = proj₂ B

  -- log⁻ 0 = ∞
  rec-zero : infC ⊑ recC (zeroC ⊓ᵐ oneC)
  rec-zero = mk⊑ (λ q _ → body q (neg-or-nonneg q))
    where
      body : ∀ q → _ → mem (recC (zeroC ⊓ᵐ oneC)) q
      body q (inj₁ q<0) = Cut.neg (recC (zeroC ⊓ᵐ oneC)) q<0
      body q (inj₂ 0≤q) = p , lt-add 0<1 , λ s (s<0 , _) →
        ≤-<-trans (≤-trans (*-mono-≤-nn (<-≤ (≤-<-trans 0≤q (lt-add 0<1))) (<-≤ s<0))
          (≤-≃ (≃ℚ-trans (*-comm p 0ℚᵘ) (*-zeroˡ p)))) 0<1
        where p = q +ℚ 1ℚᵘ

  logP-∞ : ∀ x → x ≈ infC → logP x ≈ infC
  logP-∞ x e = ≤-antisym {logP x} {infC} (mk⊑ (λ _ _ → tt)) (ge (logP-cong e))
    where
      ge : logP x ≋ logP infC → infC ⊑ logP x
      ge (_ , b) = mk⊑ (λ q m → ap b q (ap logP-top q m))

  logN-0 : ∀ x → x ≈ 0# → logN x ≈ infC
  logN-0 x e = trans (logN-cong e) (≤-antisym {logN 0#} {infC} (mk⊑ (λ _ _ → tt)) ge)
    where
      ge : infC ⊑ logN 0#
      ge = mk⊑ (λ q m → ap (logP-mono rec-zero) q (ap logP-top q m))

  ----------------------------------------------------------------------------
  -- log (x e^{s}) = log x + s

  private
    Goal : Cut → Sg → Set₁
    Goal x s = logP (x * expW s) + (logN x + neg s) ≈ (logP x + pos s) + logN (x * expW s)

    -- both sides are ∞
    both : ∀ {a b c d} → a ≈ infC → c ≈ infC → a + b ≈ c + d
    both {a} {b} {c} {d} a∞ c∞ = trans (top-sum a∞ b) (sym (top-sum c∞ d))

    zero-case : ∀ x s → x ≈ 0# → Goal x s
    zero-case x s x0 = trans (+-comm (logP (x * expW s)) _) (trans (both (top-sum (logN-0 x x0) (neg s))
      (logN-0 (x * expW s) (trans (*-cong x0 refl) (zeroˡ (expW s))))) (+-comm _ (logP x + pos s)))

    top-case : ∀ x s → x ≈ infC → Goal x s
    top-case x s x∞ = both (logP-∞ (x * expW s) (trans (*-cong x∞ refl) (top-pos lem (expW s) nz)))
      (top-sum (logP-∞ x x∞) (pos s))
      where
        nz : expW s ≋ zeroC → ⊥
        nz (f , _) = no (expW-pos s)
          where
            no : PosQ (expW s) → ⊥
            no (q , 0<q , m) = <-irrefl ≃-refl (<-trans 0<q (ap f q m))

    fin-case : ∀ x s → PosQ x → BndQ x → Goal x s
    fin-case x s px bx = cancel-bnd (_≃_.k-fin eq) (trans (+-comm (_≃_.k eq) _) (trans (_≃_.eq eq) (+-comm _ (_≃_.k eq))))
      where
        pe = expW-pos s
        be = expW-bnd s
        eq : logS (x * expW s) (PosQ-mul {x} {expW s} px pe) (BndQ-mul {x} {expW s} bx be) ≃ logS x px bx +S s
        eq = ≃-trans (log-mul x (expW s) px pe bx be) (+S-cong (mk≃ 0# Is-0 refl) (log-expW s))

  private
    pos-case : ∀ x s → PosQ x → BndQ x ⊎ (BndQ x → ⊥) → Goal x s
    pos-case x s px (inj₁ bx) = fin-case x s px bx
    pos-case x s px (inj₂ nb) = top-case x s (not-bnd-top x (λ b → nb (bnd-rat x b)))

    any-case : ∀ x s → PosQ x ⊎ (PosQ x → ⊥) → Goal x s
    any-case x s (inj₂ np) = zero-case x s (≤-antisym {x} {0#} (nonpos x np) 0-least)
    any-case x s (inj₁ px) = pos-case x s px (lem (BndQ x))

  log-expW-mul : ∀ x s → logP (x * expW s) + (logN x + neg s) ≈ (logP x + pos s) + logN (x * expW s)
  log-expW-mul x s = any-case x s (lem (PosQ x))
