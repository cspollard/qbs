{-# OPTIONS --safe --without-K #-}

-- The lower bound 1 + s ≤ e^{s} for a signed value s (`1+≤expW`), with `posS a` the value of a finite a ∈ [0, ∞], and
-- e^{s} e^{−s} ≈ 1 (`expW-inverse`).
-- `ExpWeight.expW` is e^{s⁺} e^{−s⁻}, so this does not follow from `ExpLower.1+≤expC` alone.  Used by
-- `Continuous/ExpSieveQuad` and, outside `src/`, to make `expW` a natural exponential of `agda-reals`.
-- Route: `KLDiv.gibbs-pt`, x + x log⁻ x ≤ x log⁺ x + 1, at x = e^{−s}, where log x = −s (`ExpWeight.log-expW-eq`);
-- cancel x log⁻ x, which is at most 1 (`KLDiv.xlogN-le`), and multiply by e^{s}.
module QBS.Continuous.ExpWeightLower where

open import Data.Product.Base using (_,_)

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)

module ExpWeightLower (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; +-mono;
    ≤-refl; ≤-trans; ≤-reflexive; commutativeSemiring)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open Bounded A using (Sg; _−_[_,_]; Bnd; finite; _+S_; -S_; 0S; 1S; +S-inverseʳ)
  open Sg
  open SubSemiring finite using (Is-0; Is-1)
  open SignedOrder A using (_≤S_; mk≤S)
  open ExpWeight lem₁ using (expW; expW-+; expW-0; expW-cong; log-expW-eq; expW-fin)
  open KLDiv lem₁ using (gibbs-pt; xlogN-le)
  open SignedLog lem₁ using (logP; logN)
  open SignedLimitsAlg lem₁ using (cancel-le)

  -- the signed value of a finite a
  posS : (a : Cut) → Bnd a → Sg
  posS a fa = a − 0# [ fa , Is-0 ]

  private
    bnd-1 : Bnd 1#
    bnd-1 = Is-1

  -- x (1 + s⁺) ≤ x s⁻ + 1 for x = e^{−s}
  below : ∀ s → let x = expW (-S s) in x + x * pos s ≤ x * neg s + 1#
  below s = cancel-le {x * logN x} fin (≤-trans (≤-reflexive left)
    (≤-trans (+-mono (gibbs-pt x) (≤-refl {x * pos s})) (≤-reflexive right)))
    where
      x = expW (-S s)
      fin : Bnd (x * logN x)
      fin = let n , le = bnd-1 in n , ≤-trans (xlogN-le x) le
      left : x * logN x + (x + x * pos s) ≈ (x + x * logN x) + x * pos s
      left = solve 3 (λ x n p → x :* n :+ (x :+ x :* p) := (x :+ x :* n) :+ x :* p) refl x (logN x) (pos s)
      right : (x * logP x + 1#) + x * pos s ≈ x * logN x + (x * neg s + 1#)
      right = trans (solve 3 (λ x l p → (x :* l :+ con 1) :+ x :* p := x :* (l :+ p) :+ con 1) refl x (logP x) (pos s))
        (trans (+-cong (*-cong refl (log-expW-eq (-S s))) refl)
          (solve 3 (λ x m n → x :* (m :+ n) :+ con 1 := x :* n :+ (x :* m :+ con 1)) refl x (neg s) (logN x)))

  expW-inverse : ∀ s → expW s * expW (-S s) ≈ 1#
  expW-inverse s = trans (sym (expW-+ s (-S s))) (trans (expW-cong {s +S (-S s)} {0S} (+S-inverseʳ s)) expW-0)

  1+pos≤ : ∀ s → 1# + pos s ≤ expW s + neg s
  1+pos≤ s = ≤-trans (≤-reflexive (sym left)) (≤-trans (≤-reflexive (*-comm _ y))
    (≤-trans (OmegaSemiring.*-mono A y (below s)) (≤-reflexive right)))
    where
      y = expW s
      x = expW (-S s)
      left : (x + x * pos s) * y ≈ 1# + pos s
      left = trans (solve 3 (λ x p y → (x :+ x :* p) :* y := (y :* x) :* (con 1 :+ p)) refl x (pos s) y)
        (trans (*-cong (expW-inverse s) refl) (OmegaSemiring.*-identityˡ A _))
      right : y * (x * neg s + 1#) ≈ y + neg s
      right = trans (solve 3 (λ x n y → y :* (x :* n :+ con 1) := (y :* x) :* n :+ y) refl x (neg s) y)
        (trans (+-cong (trans (*-cong (expW-inverse s) refl) (OmegaSemiring.*-identityˡ A _)) refl)
          (OmegaSemiring.+-comm A _ _))

  1+≤expW : ∀ s → 1S +S s ≤S posS (expW s) (expW-fin s)
  1+≤expW s = mk≤S 0# Is-0 (+-mono (≤-trans (≤-reflexive (OmegaSemiring.+-identityʳ A _))
    (≤-trans (1+pos≤ s) (≤-reflexive (+-cong refl (sym (OmegaSemiring.+-identityˡ A _)))))) (≤-refl {0#}))
