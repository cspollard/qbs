{-# OPTIONS --safe --without-K #-}

-- Weierstrass' theorem on [0, 1] at the signed values over the lower reals: a function F that is uniformly continuous
-- with dyadic tolerances is, for every m, within ½ᵐ of a polynomial on [0, 1].
--   * `poly d c s` = c 0 + Σⱼ<d c (j+1) s^(j+1);
--   * `weierstrass`: the statement uses `qbs` only (`UniformTest.Close`, `ExpFamilyDense.tol`, `poly`).
-- Route: `DyadicWeierstrass.Dyadic` at `SignedInstance`, with h = tol (`UniformTest.tol-zero`, `tol-double`); the order
-- of `agda-reals` is ¬ (y <S x), converted by `≤S⇒≯S` and `≤S-stable`, and |x − y| ≤ c by `Field.Abs`.  The sum
-- and power of `agda-reals` are identified with those of `qbs` by recursion (`Σ-same`, `^-same`): leaving Agda to
-- compare them in the main theorem did not finish in 100 s.
-- Plan 07, item 66 (b).  Outside `src/`, so that `qbs` itself does not need `agda-reals`.
module QBS.Reals.Weierstrass where

open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_)
open import Algebra.Bundles using (CommutativeRing; Semiring)
import Algebra.Definitions.RawSemiring as RawSemiringDefs
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; cong₂; subst) renaming (sym to ≡-sym)

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.ExpFamilyDense using (module ExpFamilyDense)
open import QBS.Continuous.UniformTest using (module UniformTest)
open import QBS.Reals.SignedInstance using (module SignedInstance)
import QBS.Reals.DyadicWeierstrass as DyadicWeierstrass

module Weierstrass (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
  open SignedOrderTotal lem₁ using (_≤S_; ≤S⇒≯S; ≤S-stable)
  open ExpFamilyDense lem₁ using (tol)
  open UniformTest lem₁ using (Close; tol-zero; tol-double)
  open SignedInstance lem₁ using (isOrderedHeytingField; isPseudoOrderedLattice; isArchimedean)
  open SgLinAlg signedRing using (_·_)
  open RawSemiringDefs (Semiring.rawSemiring (CommutativeRing.semiring signedRing)) using (_^_)

  private
    module W = DyadicWeierstrass isOrderedHeytingField isPseudoOrderedLattice
    module D = W.Dyadic tol tol-zero tol-double

  open import Data.Real.Abstract.Field.Abs isOrderedHeytingField isPseudoOrderedLattice
    using (∣_∣; ∣x-y∣≤⇐; ≤-shift; ∣x-y∣≈∣y-x∣)
  open import Data.Real.Abstract.Derivative.Base isOrderedHeytingField isPseudoOrderedLattice using (_∈[_,_]; mk∈)
  open import Data.Real.Abstract.Field.Structures _≃_ using (IsOrderedHeytingField)
  open IsOrderedHeytingField isOrderedHeytingField using (_≤_; ≤-respˡ-≈)

  private
    to≤ : ∀ {a b} → a ≤S b → a ≤ b
    to≤ {a} {b} p b<a = ≤S⇒≯S {a} {b} p b<a

    from≤ : ∀ {a b} → a ≤ b → a ≤S b
    from≤ {a} {b} p = ≤S-stable {a} {b} p

    abs-close : ∀ {a b c} → Close c a b → ∣ a +S (Bounded.-S_ A b) ∣ ≤ c
    abs-close {a} {b} {c} (p , q) = ∣x-y∣≤⇐ {a} {b} {c} (to≤ {a} {b +S c} p) (to≤ {b} {a +S c} q)

    close-abs : ∀ {a b c} → ∣ a +S (Bounded.-S_ A b) ∣ ≤ c → Close c a b
    close-abs {a} {b} {c} h = from≤ {a} {b +S c} (≤-shift {a} {b} {c} h) ,
      from≤ {b} {a +S c} (≤-shift {b} {a} {c} (≤-respˡ-≈ (∣x-y∣≈∣y-x∣ a b) h))

    in01 : ∀ {s} → 0S ≤S s → s ≤S 1S → s ∈[ 0S , 1S ]
    in01 {s} lo hi = mk∈ (to≤ {0S} {s} lo) (to≤ {s} {1S} hi)

  private
    est′ : (F : Sg → Sg) (ω : ℕ → ℕ) →
      (∀ n s t → 0S ≤S s → s ≤S 1S → 0S ≤S t → t ≤S 1S → Close (tol (ω n)) s t → Close (tol n) (F s) (F t)) →
      ∀ n s t → s ∈[ 0S , 1S ] → t ∈[ 0S , 1S ] → ∣ s +S (Bounded.-S_ A t) ∣ ≤ tol (ω n) →
      ∣ F s +S (Bounded.-S_ A (F t)) ∣ ≤ tol n
    est′ F ω uc n s t (mk∈ sl sh) (mk∈ tl th) h = abs-close {F s} {F t} {tol n} (uc n s t
      (from≤ {0S} {s} sl) (from≤ {s} {1S} sh) (from≤ {0S} {t} tl) (from≤ {t} {1S} th)
      (close-abs {s} {t} {tol (ω n)} h))

  -- c 0 + Σⱼ<d c (j+1) s^(j+1)
  poly : (d : ℕ) (c : ℕ → Sg) → Sg → Sg
  poly d c s = c 0 +S ((λ (j : Fin d) → c (suc (toℕ j))) · (λ j → s ^ suc (toℕ j)))

  -- the sum and the power of `agda-reals` at `Sg` are those of `qbs`, proved by recursion so that no cut unfolds
  open SgLinAlg signedRing using (Σ)
  open import Data.Real.Abstract.Root.Structures isOrderedHeytingField isPseudoOrderedLattice
    using () renaming (_^_ to _^′_)

  private
    ^-same : ∀ x n → x ^ n ≡ x ^′ n
    ^-same x zero = refl
    ^-same x (suc n) = cong (x *S_) (^-same x n)

    Σ-same : ∀ d {g g′ : Fin d → Sg} → (∀ j → g j ≡ g′ j) → Σ d g ≡ W.Σᶠ d g′
    Σ-same zero e = refl
    Σ-same (suc d) e = cong₂ _+S_ (e zero) (Σ-same d (λ i → e (suc i)))

    poly-same : ∀ d c s → poly d c s ≡ W.polyᶠ d c s
    poly-same d c s = cong (c 0 +S_) (Σ-same d (λ j → cong (c (suc (toℕ j)) *S_) (^-same s (suc (toℕ j)))))

    finish : (F : Sg → Sg) (s : Sg) (d : ℕ) (c : ℕ → Sg) (m : ℕ) →
      ∣ F s +S (Bounded.-S_ A (W.polyᶠ d c s)) ∣ ≤ tol m → Close (tol m) (F s) (poly d c s)
    finish F s d c m h = subst (Close (tol m) (F s)) (≡-sym (poly-same d c s))
      (close-abs {F s} {W.polyᶠ d c s} {tol m} h)

  private
    core : (F : Sg → Sg) (ω : ℕ → ℕ) →
      (∀ n s t → 0S ≤S s → s ≤S 1S → 0S ≤S t → t ≤S 1S → Close (tol (ω n)) s t → Close (tol n) (F s) (F t)) →
      (m : ℕ) → Σ[ d ∈ ℕ ] Σ[ c ∈ (ℕ → Sg) ] (∀ s → s ∈[ 0S , 1S ] →
        ∣ F s +S (Bounded.-S_ A (W.polyᶠ d c s)) ∣ ≤ tol m)
    core F ω uc m = D.dyadic-weierstrass isArchimedean F ω (est′ F ω uc) m

  weierstrass : (F : Sg → Sg) (ω : ℕ → ℕ) →
    (∀ n s t → 0S ≤S s → s ≤S 1S → 0S ≤S t → t ≤S 1S → Close (tol (ω n)) s t → Close (tol n) (F s) (F t)) →
    ∀ m → Σ[ d ∈ ℕ ] Σ[ c ∈ (ℕ → Sg) ] (∀ s → 0S ≤S s → s ≤S 1S → Close (tol m) (F s) (poly d c s))
  weierstrass F ω uc m =
    let (d , c , within) = core F ω uc m
    in d , c , λ s lo hi → finish F s d c m (within s (in01 {s} lo hi))
