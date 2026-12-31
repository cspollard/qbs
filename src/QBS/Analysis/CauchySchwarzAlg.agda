{-# OPTIONS --safe --without-K #-}

-- Cauchy–Schwarz for finite weighted sums in an ordered semiring (helper for `Continuous/CauchySchwarz`).
-- Over an ordered semiring with ½ in which 2 a b ≤ a² + b²:
--   * `half-cancel`: x + x ≤ y + y gives x ≤ y;
--   * `sum-mono`: finite sums are monotone;
--   * `term`: 2 (x u) (y v) ≤ x² u v + u y² v;
--   * `sum-cs`: (Σ aᵢ bᵢ)² ≤ (Σ aᵢ² bᵢ) (Σ bᵢ).
-- Route: write the square as a double sum, apply 2 aᵢ aⱼ ≤ aᵢ² + aⱼ² termwise, and halve.
open import QBS.Analysis.Omega using (OrderedSemiring)

module QBS.Analysis.CauchySchwarzAlg where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (zero; suc)
open import Algebra.Bundles using (CommutativeSemiring)

module CauchySchwarzAlg {ℓ} (R : OrderedSemiring ℓ)
  (half : OrderedSemiring.Carrier R)
  (half+half : OrderedSemiring._≈_ R (OrderedSemiring._+_ R half half) (OrderedSemiring.1# R))
  (two-le : ∀ a b → OrderedSemiring._≤_ R
    (OrderedSemiring._+_ R (OrderedSemiring._*_ R a b) (OrderedSemiring._*_ R a b))
    (OrderedSemiring._+_ R (OrderedSemiring._*_ R a a) (OrderedSemiring._*_ R b b)))
  where
  open OrderedSemiring R hiding (zero)
  open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring commutativeSemiring)
    using (sum; sum-cong-≋; ∑-distrib-+; *-distribˡ-sum; *-distribʳ-sum)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:=_; _:+_; _:*_)

  half-cancel : ∀ {x y} → x + x ≤ y + y → x ≤ y
  half-cancel {x} {y} le = ≤-trans (≤-reflexive (sym (halve x))) (≤-trans (*-mono half le) (≤-reflexive (halve y)))
    where
      halve : ∀ z → half * (z + z) ≈ z
      halve z = trans (distribˡ half z z) (trans (sym (distribʳ z half half)) (trans (*-cong half+half refl) (*-identityˡ z)))

  sum-mono : ∀ {m} {f g : Fin m → Carrier} → (∀ i → f i ≤ g i) → sum f ≤ sum g
  sum-mono {zero} le = ≤-refl
  sum-mono {suc m} le = +-mono (le zero) (sum-mono (λ i → le (suc i)))

  -- double sums
  sum² : ∀ {m} → (Fin m → Fin m → Carrier) → Carrier
  sum² F = sum (λ i → sum (F i))

  sum²-+ : ∀ {m} (F G : Fin m → Fin m → Carrier) → sum² (λ i j → F i j + G i j) ≈ sum² F + sum² G
  sum²-+ F G = trans (sum-cong-≋ (λ i → ∑-distrib-+ (F i) (G i))) (∑-distrib-+ (λ i → sum (F i)) (λ i → sum (G i)))

  sum-* : ∀ {m} (u v : Fin m → Carrier) → sum u * sum v ≈ sum² (λ i j → u i * v j)
  sum-* u v = trans (*-distribʳ-sum (sum v) u) (sum-cong-≋ (λ i → *-distribˡ-sum (u i) v))

  private
    pair : ∀ x y u v → (x * u) * (y * v) + (x * u) * (y * v) ≈ (u * v) * (x * y + x * y)
    pair = solve 4 (λ x y u v → (x :* u) :* (y :* v) :+ (x :* u) :* (y :* v)
      := (u :* v) :* (x :* y :+ x :* y)) refl

    unpair : ∀ x y u v → (u * v) * (x * x + y * y) ≈ ((x * x) * u) * v + u * ((y * y) * v)
    unpair = solve 4 (λ x y u v → (u :* v) :* (x :* x :+ y :* y) := ((x :* x) :* u) :* v :+ u :* ((y :* y) :* v)) refl

  -- the termwise inequality
  term : ∀ x y u v → (x * u) * (y * v) + (x * u) * (y * v) ≤ ((x * x) * u) * v + u * ((y * y) * v)
  term x y u v = ≤-trans (≤-reflexive (pair x y u v))
    (≤-trans (*-mono (u * v) (two-le x y)) (≤-reflexive (unpair x y u v)))

  sum-cs : ∀ {m} (a b : Fin m → Carrier) →
    sum (λ i → a i * b i) * sum (λ i → a i * b i) ≤ sum (λ i → (a i * a i) * b i) * sum b
  sum-cs {m} a b = half-cancel (≤-trans (≤-reflexive (trans (+-cong II II) (sym (sum²-+ cc cc))))
    (≤-trans (sum-mono (λ i → sum-mono (λ j → term (a i) (a j) (b i) (b j))))
      (≤-reflexive (trans (sum²-+ (λ i j → s i * b j) (λ i j → b i * s j))
        (+-cong (sym (sum-* s b)) (trans (sym (sum-* b s)) (*-comm (sum b) (sum s))))))))
    where
      c s : Fin m → Carrier
      c i = a i * b i
      s i = (a i * a i) * b i
      cc : Fin m → Fin m → Carrier
      cc i j = c i * c j
      II : sum c * sum c ≈ sum² cc
      II = sum-* c c
