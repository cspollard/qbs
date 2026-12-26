{-# OPTIONS --safe --without-K #-}

-- Algebra, cuts and rationals for the profile likelihood (plan 07, "Nuisance parameters"; used by `NuisanceProfile`):
--   * `SwapAlg R`, over a commutative semiring: (K c)(K d) = (K K)(d c);
--   * `Below x X`: every rational of the cut x is below X; it is closed under ⊗ and powers (`below-mul`, `below-pow`);
--   * `mem-scaled`: u₀ aᵐ lies in u ⊗ xᵐ when u₀, a are positive rationals of u, x;
--   * `no-geometric`: w tᵐ < N Bᵐ cannot hold for infinitely many m if 0 < w and 0 < B < t.
-- Route: `no-geometric` writes t = B (1 + d) with d > 0; Bernoulli's inequality 1 + m d ≤ (1 + d)ᵐ (`bernoulli`) then
-- gives w (1 + m d) < N, against the Archimedean property (`RationalLemmas.arch`).
module QBS.Inference.NuisanceProfileAlg where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (_+_; _*_; -_; _<_; _≤_; _≃_)
import Data.Rational.Unnormalised.Properties as P
open import Data.Rational.Unnormalised.Solver using (module +-*-Solver)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Algebra.Bundles using (CommutativeSemiring; CommutativeRing)
import Algebra.Properties.CommutativeSemiring.Exp as Exp

open import QBS.Analysis.LowerReals
open import QBS.Analysis.RationalLemmas
open Cut
open _⊑_

module SwapAlg {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R renaming (_≈_ to _≈R_; _*_ to _·_)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default R using (solve; _:*_; _:=_)

  square-out : ∀ k c d → (k · c) · (k · d) ≈R (k · k) · (d · c)
  square-out = solve 3 (λ k c d → (k :* c) :* (k :* d) := (k :* k) :* (d :* c)) refl

----------------------------------------------------------------------------
-- cuts below a rational

open Exp cutSemiring public using () renaming (_^_ to powC; ^-distrib-* to powC-mul)

open Exp (CommutativeRing.commutativeSemiring P.+-*-commutativeRing) public using ()
  renaming (_^_ to powQ; ^-distrib-* to powQ-mul)

powQ-pos : ∀ {B} → 0ℚᵘ < B → ∀ m → 0ℚᵘ < powQ B m
powQ-pos 0<B zero = 0<1
powQ-pos 0<B (suc m) = *-pos 0<B (powQ-pos 0<B m)

powC-mono : ∀ {x y} → x ⊑ y → ∀ m → powC x m ⊑ powC y m
powC-mono le zero = ⊑-refl
powC-mono le (suc m) = ⊗-mono le (powC-mono le m)

Below : Cut → ℚᵘ → Set
Below x X = ∀ q → mem x q → q < X

below-⊑ : ∀ {x y X} → x ⊑ y → Below y X → Below x X
below-⊑ le h q mq = h q (ap le q mq)

below-mul : ∀ {x y X Y} → 0ℚᵘ < X → 0ℚᵘ < Y → Below x X → Below y Y → Below (x ⊗ y) (X * Y)
below-mul 0<X 0<Y hx hy q (inj₁ q<0) = <-trans q<0 (*-pos 0<X 0<Y)
below-mul {X = X} 0<X 0<Y hx hy q (inj₂ (r , s , 0<r , 0<s , mr , ms , le)) = ≤-<-trans le (<-trans
  (≃-<ˡ (*-comm s r) (≃-<ʳ (*-comm s X) (*-mono-<-pos 0<s (hx r mr))))
  (*-mono-<-pos 0<X (hy s ms)))

below-pow : ∀ {y Y} → 0ℚᵘ < Y → Below y Y → ∀ m → Below (powC y m) (powQ Y m)
below-pow 0<Y h zero q mq = mq
below-pow {y} {Y} 0<Y h (suc m) = below-mul {y} {powC y m} 0<Y (powQ-pos 0<Y m) h (below-pow 0<Y h m)

mem-mul : ∀ {x y r s} → 0ℚᵘ < r → 0ℚᵘ < s → mem x r → mem y s → mem (x ⊗ y) (r * s)
mem-mul 0<r 0<s mr ms = inj₂ (_ , _ , 0<r , 0<s , mr , ms , ≤-refl)

mem-scaled : ∀ {u x u₀ a} → 0ℚᵘ < u₀ → mem u u₀ → 0ℚᵘ < a → mem x a → ∀ m → mem (u ⊗ powC x m) (u₀ * powQ a m)
mem-scaled {u} {x} {u₀} 0<u₀ mu 0<a ma zero = down (u ⊗ oneC) (≤-≃ (P.*-identityʳ u₀))
  (ap (proj₁ (≋-trans (≋-sym (⊗-identityˡ u)) (⊗-comm oneC u))) u₀ mu)
mem-scaled {u} {x} {u₀} {a} 0<u₀ mu 0<a ma (suc m) = down (u ⊗ (x ⊗ powC x m)) (≤-≃ swapℚ) (ap (proj₁ swapC) _
  (mem-mul {x} {u ⊗ powC x m} 0<a (*-pos 0<u₀ (powQ-pos 0<a m)) ma (mem-scaled {u} {x} 0<u₀ mu 0<a ma m)))
  where
    open +-*-Solver using (solve; _:*_; _:=_)
    swapℚ : u₀ * (a * powQ a m) ≃ a * (u₀ * powQ a m)
    swapℚ = solve 3 (λ u a p → u :* (a :* p) := a :* (u :* p)) ≃-refl u₀ a (powQ a m)
    swapC : x ⊗ (u ⊗ powC x m) ≋ u ⊗ (x ⊗ powC x m)
    swapC = ≋-trans (≋-sym (⊗-assoc x u (powC x m)))
      (≋-trans (⊗-cong (⊗-comm x u) ≋-refl) (⊗-assoc u x (powC x m)))

----------------------------------------------------------------------------
-- a geometric sequence eventually beats a constant multiple of a smaller one

private
  open +-*-Solver using (solve; _:+_; _:*_; _:=_; con)

  step-eq : ∀ d n → (1ℚᵘ + d) * (1ℚᵘ + n * d) ≃ (1ℚᵘ + (n + 1ℚᵘ) * d) + n * (d * d)
  step-eq = solve 2 (λ d n → (con 1ℚᵘ :+ d) :* (con 1ℚᵘ :+ n :* d)
    := (con 1ℚᵘ :+ (n :+ con 1ℚᵘ) :* d) :+ n :* (d :* d)) ≃-refl

bernoulli : ∀ {d} → 0ℚᵘ < d → ∀ m → 1ℚᵘ + nat m * d ≤ powQ (1ℚᵘ + d) m
bernoulli {d} 0<d zero = ≤-≃ (≃-trans (+-cong (≃-refl {1ℚᵘ}) (*-zeroˡ d)) (+-identityʳ 1ℚᵘ))
bernoulli {d} 0<d (suc m) = ≤-trans
  (≤-≃ (+-cong (≃-refl {1ℚᵘ}) (*-cong (nat-suc m) (≃-refl {d}))))
  (≤-trans (≤-+ʳ _ _ 0≤rest) (≤-trans (≤-≃ (≃-sym (step-eq d (nat m))))
    (*-mono-≤-nn (<-≤ 0<1+d) (bernoulli 0<d m))))
  where
    0<1+d : 0ℚᵘ < 1ℚᵘ + d
    0<1+d = +-pos 0<1 0<d
    0≤rest : 0ℚᵘ ≤ nat m * (d * d)
    0≤rest = ≤-trans (≤-≃ (≃-sym (*-zeroˡ (d * d))))
      (≤-trans (≤-≃ (*-comm 0ℚᵘ (d * d))) (≤-trans (*-mono-≤-nn (<-≤ (*-pos 0<d 0<d)) (nat-nonneg m))
        (≤-≃ (*-comm (d * d) (nat m)))))

private
  -- t = B (1 + d) with d > 0
  split-ratio : ∀ {B t} → 0ℚᵘ < B → B < t → Σ ℚᵘ (λ d → 0ℚᵘ < d × t ≃ B * (1ℚᵘ + d))
  split-ratio {B} {t} 0<B B<t = d , 0<d , t-eq
    where
      Bi = proj₁ (inv 0<B)
      d = t * Bi + - 1ℚᵘ
      t-eq : t ≃ B * (1ℚᵘ + d)
      t-eq = ≃-sym (≃-trans (*-cong (≃-refl {B}) (add-sub 1ℚᵘ (t * Bi)))
        (≃-trans (solve 3 (λ B t i → B :* (t :* i) := t :* (i :* B)) ≃-refl B t Bi)
          (≃-trans (*-cong (≃-refl {t}) (proj₂ (inv 0<B))) (P.*-identityʳ t))))
      below-one : d ≤ 0ℚᵘ → B * (1ℚᵘ + d) ≤ B
      below-one d≤0 = ≤-trans (*-mono-≤-nn (<-≤ 0<B) (+-mono-≤ (≤-refl {1ℚᵘ}) d≤0))
        (≤-≃ (≃-trans (*-cong (≃-refl {B}) (+-identityʳ 1ℚᵘ)) (P.*-identityʳ B)))
      positive-d : 0ℚᵘ < d ⊎ d ≤ 0ℚᵘ → 0ℚᵘ < d
      positive-d (inj₁ 0<d) = 0<d
      positive-d (inj₂ d≤0) = ⊥-elim (<-irrefl ≃-refl (<-≤-trans B<t (≤-trans (≤-≃ t-eq) (below-one d≤0))))
      0<d : 0ℚᵘ < d
      0<d = positive-d (pos-or-nonpos d)

  cancel-< : ∀ {a b c} → 0ℚᵘ < c → a * c < b * c → a < b
  cancel-< {a} {b} {c} 0<c h = pick (≤-or-> b a)
    where
      pick : b ≤ a ⊎ a < b → a < b
      pick (inj₂ a<b) = a<b
      pick (inj₁ b≤a) = ⊥-elim (<-irrefl ≃-refl (<-≤-trans h (≤-trans (≤-≃ (*-comm b c))
        (≤-trans (*-mono-≤-nn (<-≤ 0<c) b≤a) (≤-≃ (*-comm c a))))))

  -- after dividing by Bᵐ
  linear : ∀ {w N B d t} → 0ℚᵘ < w → 0ℚᵘ < B → 0ℚᵘ < d → t ≃ B * (1ℚᵘ + d) → ∀ m →
    w * powQ t m < N * powQ B m → nat m * (w * d) < N
  linear {w} {N} {B} {d} {t} 0<w 0<B 0<d e m h = ≤-<-trans lower (cancel-< (powQ-pos 0<B m) (≃-<ˡ split h))
    where
      k = 1ℚᵘ + d
      pow-cong : ∀ n → powQ t n ≃ powQ (B * k) n
      pow-cong zero = ≃-refl
      pow-cong (suc n) = *-cong e (pow-cong n)
      split : w * powQ t m ≃ (w * powQ k m) * powQ B m
      split = ≃-trans (*-cong (≃-refl {w}) (≃-trans (pow-cong m) (powQ-mul B k m)))
        (solve 3 (λ w b p → w :* (b :* p) := (w :* p) :* b) ≃-refl w (powQ B m) (powQ k m))
      lower : nat m * (w * d) ≤ w * powQ k m
      lower = ≤-trans (≤-≃ (solve 3 (λ n w d → n :* (w :* d) := w :* (n :* d)) ≃-refl (nat m) w d))
        (*-mono-≤-nn (<-≤ 0<w) (≤-trans (≤-trans (≤-≃ (≃-sym (+-identityˡ (nat m * d))))
          (+-mono-≤ (<-≤ 0<1) (≤-refl {nat m * d}))) (bernoulli 0<d m)))

no-geometric : ∀ {w N B t} → 0ℚᵘ < w → 0ℚᵘ < B → B < t →
  (∀ M → Σ ℕ (λ m → M ≤ℕ m × w * powQ t m < N * powQ B m)) → ⊥
no-geometric {w} {N} {B} {t} 0<w 0<B B<t h =
  let d , 0<d , e = split-ratio 0<B B<t
      M , hM = arch N (*-pos 0<w 0<d)
      m , M≤m , lt = h M
  in <-irrefl ≃-refl (≤-<-trans (≤-trans hM
       (≤-≃-mono (*-pos 0<w 0<d) M≤m)) (linear {w} {N} {B} {d} {t} 0<w 0<B 0<d e m lt))
  where
    ≤-≃-mono : ∀ {y M m} → 0ℚᵘ < y → M ≤ℕ m → nat M * y ≤ nat m * y
    ≤-≃-mono {y} {M} {m} 0<y le = ≤-trans (≤-≃ (*-comm (nat M) y))
      (≤-trans (*-mono-≤-nn (<-≤ 0<y) (nat-mono le)) (≤-≃ (*-comm y (nat m))))
