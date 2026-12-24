{-# OPTIONS --safe --without-K #-}

-- Ring algebra for the KL divergence from a sup-norm error (plan 07, item 66 (a); used by `Continuous/ExpSieve`).
-- Over any commutative ring:
--   * `add-diff`: t + (s − t) ≈ s, the exponents of a density against e^{t};  `neg-cancel`: −t + (t + e) ≈ e;
--   * `ratio-split`: (a − A) − (b − B) ≈ (a + B) − (A + b), and `ratio-bound`: ((b + e) + (A + e)) − (A + b) ≈ e + e,
--     so a ≤ b + e and B ≤ A + e bound the exponent of the normalised ratio by e + e.
-- Route: negatives are treated as variables of the commutative semiring solver, then cancelled.
module QBS.Continuous.ExpSieveAlg where

open import Algebra.Bundles using (CommutativeRing)

module ExpSieveAlg {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R hiding (zero)
  open import Algebra.Properties.Ring ring using (-‿+-comm; -‿involutive)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open import Relation.Binary.Reasoning.Setoid setoid

  add-diff : ∀ s t → t + (s + - t) ≈ s
  add-diff s t = begin
    t + (s + - t)  ≈⟨ solve 3 (λ t s u → t :+ (s :+ u) := s :+ (t :+ u)) refl t s (- t) ⟩
    s + (t + - t)  ≈⟨ +-cong refl (-‿inverseʳ t) ⟩
    s + 0#         ≈⟨ +-identityʳ s ⟩
    s              ∎

  neg-cancel : ∀ t e → - t + (t + e) ≈ e
  neg-cancel t e = trans (sym (+-assoc (- t) t e)) (trans (+-cong (-‿inverseˡ t) refl) (+-identityˡ e))

  ratio-split : ∀ a b A B → (a + - A) + - (b + - B) ≈ (a + B) + - (A + b)
  ratio-split a b A B = begin
    (a + - A) + - (b + - B)    ≈⟨ +-cong refl (trans (sym (-‿+-comm b (- B))) (+-cong refl (-‿involutive B))) ⟩
    (a + - A) + (- b + B)      ≈⟨ solve 4 (λ a u v B → (a :+ u) :+ (v :+ B) := (a :+ B) :+ (u :+ v)) refl a (- A) (- b) B ⟩
    (a + B) + (- A + - b)      ≈⟨ +-cong refl (-‿+-comm A b) ⟩
    (a + B) + - (A + b)        ∎

  ratio-bound : ∀ b A e → ((b + e) + (A + e)) + - (A + b) ≈ e + e
  ratio-bound b A e = begin
    ((b + e) + (A + e)) + - (A + b)
      ≈⟨ solve 4 (λ b A e u → ((b :+ e) :+ (A :+ e)) :+ u := (e :+ e) :+ ((A :+ b) :+ u)) refl b A e (- (A + b)) ⟩
    (e + e) + ((A + b) + - (A + b))   ≈⟨ +-cong refl (-‿inverseʳ (A + b)) ⟩
    (e + e) + 0#                      ≈⟨ +-identityʳ (e + e) ⟩
    e + e                             ∎
