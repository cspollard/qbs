{-# OPTIONS --safe --without-K #-}

-- Ring identities for the grid (plan 07, items 87 and 96; used by `Inference/Grid`), over any commutative ring:
--   * `scaleA-×`: n copies of h added up are (n × 1) h;
--   * `scaleA-scale`: n copies of l h add up to l if n copies of h add up to 1;
--   * `lt-sum`: (n + m i) e is n e + m when i e = 1.
-- Route: induction on n for the first; the ring solver for the others.
module QBS.Inference.GridAlg where

open import Algebra.Bundles using (CommutativeRing; RawSemiring)
import Algebra.Definitions.RawSemiring as RawSemiringDefs
open import Data.Nat.Base using (zero; suc)

open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)

module GridAlg {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R
  open ExpFamAlg R using (scaleA)
  open RawSemiringDefs (record { Carrier = Carrier ; _≈_ = _≈_ ; _+_ = _+_ ; _*_ = _*_ ; 0# = 0# ; 1# = 1# })
    using (_×_)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open import Relation.Binary.Reasoning.Setoid setoid

  scaleA-× : ∀ n h → scaleA n h ≈ (n × 1#) * h
  scaleA-× zero h = sym (zeroˡ h)
  scaleA-× (suc n) h = begin
    h + scaleA n h         ≈⟨ +-cong (sym (*-identityˡ h)) (scaleA-× n h) ⟩
    1# * h + (n × 1#) * h  ≈⟨ sym (distribʳ h 1# (n × 1#)) ⟩
    (1# + (n × 1#)) * h    ∎

  scaleA-scale : ∀ n l h → scaleA n h ≈ 1# → scaleA n (l * h) ≈ l
  scaleA-scale n l h one = begin
    scaleA n (l * h)     ≈⟨ scaleA-× n (l * h) ⟩
    (n × 1#) * (l * h)   ≈⟨ solve 3 (λ n l h → n :* (l :* h) := l :* (n :* h)) refl (n × 1#) l h ⟩
    l * ((n × 1#) * h)   ≈⟨ *-cong refl (trans (sym (scaleA-× n h)) one) ⟩
    l * 1#               ≈⟨ *-identityʳ l ⟩
    l                    ∎

  -- (n + m i) e is n e + m when i e = 1
  lt-sum : ∀ n m e i → i * e ≈ 1# → (n + m * i) * e ≈ n * e + m
  lt-sum n m e i inv = begin
    (n + m * i) * e     ≈⟨ solve 4 (λ n m e i → (n :+ m :* i) :* e := n :* e :+ m :* (i :* e)) refl n m e i ⟩
    n * e + m * (i * e) ≈⟨ +-cong refl (trans (*-cong refl inv) (*-identityʳ m)) ⟩
    n * e + m           ∎
