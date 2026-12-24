{-# OPTIONS --safe --without-K #-}

-- The ring identity of `Continuous/ExpFamilyDense`, over an abstract commutative ring.
open import Algebra.Bundles using (CommutativeRing)

module QBS.Continuous.ExpFamilyDenseAlg {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R hiding (zero)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open import Relation.Binary.Reasoning.Setoid setoid

  -- the bound (a + u + e) on f, plus −u, plus the bound −a + e on the log-partition
  dense-bound : ∀ a u e → ((a + u) + e) + (- u + (- a + e)) ≈ e + e
  dense-bound a u e = begin
    ((a + u) + e) + (- u + (- a + e))
      ≈⟨ solve 5 (λ a u e v b → ((a :+ u) :+ e) :+ (v :+ (b :+ e)) := (e :+ e) :+ ((a :+ b) :+ (u :+ v))) refl
           a u e (- u) (- a) ⟩
    (e + e) + ((a + - a) + (u + - u)) ≈⟨ +-cong refl (+-cong (-‿inverseʳ a) (-‿inverseʳ u)) ⟩
    (e + e) + (0# + 0#)               ≈⟨ +-cong refl (+-identityʳ 0#) ⟩
    (e + e) + 0#                      ≈⟨ +-identityʳ (e + e) ⟩
    e + e                             ∎
