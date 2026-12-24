{-# OPTIONS --safe --without-K #-}

-- Ring algebra for the KL divergence inside an exponential family (plan 07, item 61; used by `Continuous/ExpFamilyKL`).
-- Over any commutative ring, with `_·_` the dot product of `Analysis/SgLinAlg` and `a −V b` the difference of vectors:
--   * `dot-diff-+`: ⟨a − b, v⟩ + ⟨b, v⟩ ≈ ⟨a, v⟩;  `dot-diff-swap`: ⟨a − b, v⟩ ≈ −⟨b − a, v⟩;
--   * `exponent-sum`: (⟨a − b, v⟩ + c) + ⟨b, v⟩ ≈ ⟨a, v⟩ + c, the exponent of density × member;
--   * `kl-value`: ⟨a − b, v⟩ + (B − A) ≈ (B − A) − ⟨b − a, v⟩;  `sub-sub`: (B − A) − D ≈ B − (A + D).
-- Over any commutative semiring (the weights), `Weights.change`: if p w₂ ≈ w₁ (z₂ n₁) and z₂ n₂ ≈ 1 then
-- n₂ (w₂ (p f)) ≈ n₁ (w₁ f), the change of density from the second member to the first.
-- Route: `Σ-+` and `distribʳ`; `-‿distribˡ-*` and `-‿+-comm` by induction on the length; the rest is rearrangement.
module QBS.Continuous.ExpFamilyKLAlg where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)

open import QBS.Analysis.SgLinAlg using (module SgLinAlg)

module ExpFamilyKLAlg {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R hiding (zero)
  open import Algebra.Properties.Ring ring using (-‿distribˡ-*; -‿+-comm; -‿involutive; -0#≈0#)
  open SgLinAlg R using (Vec; _·_; Σ-+; Σ-cong)
  open import Relation.Binary.Reasoning.Setoid setoid

  infixl 6 _−V_
  _−V_ : ∀ {k} → Vec k → Vec k → Vec k
  (a −V b) j = a j + - b j

  private
    cancel-add : ∀ x y → (x + - y) + y ≈ x
    cancel-add x y = trans (+-assoc x (- y) y) (trans (+-cong refl (-‿inverseˡ y)) (+-identityʳ x))

    neg-diff : ∀ x y → x + - y ≈ - (y + - x)
    neg-diff x y = trans (+-comm x (- y)) (trans (+-cong refl (sym (-‿involutive x))) (-‿+-comm y (- x)))

  dot-diff-+ : ∀ k (a b v : Vec k) → (a −V b) · v + b · v ≈ a · v
  dot-diff-+ k a b v = trans (sym (Σ-+ k (λ j → (a −V b) j * v j) (λ j → b j * v j)))
    (Σ-cong k (λ j → trans (sym (distribʳ (v j) ((a −V b) j) (b j))) (*-cong (cancel-add (a j) (b j)) refl)))

  dot-diff-swap : ∀ k (a b v : Vec k) → (a −V b) · v ≈ - ((b −V a) · v)
  dot-diff-swap zero a b v = sym -0#≈0#
  dot-diff-swap (suc k) a b v = trans (+-cong head (dot-diff-swap k (λ j → a (suc j)) (λ j → b (suc j)) (λ j → v (suc j))))
    (-‿+-comm _ _)
    where
      head : (a zero + - b zero) * v zero ≈ - ((b zero + - a zero) * v zero)
      head = trans (*-cong (neg-diff (a zero) (b zero)) refl) (sym (-‿distribˡ-* _ _))

  exponent-sum : ∀ k (a b v : Vec k) c → ((a −V b) · v + c) + b · v ≈ a · v + c
  exponent-sum k a b v c = begin
    ((a −V b) · v + c) + b · v   ≈⟨ +-assoc _ c _ ⟩
    (a −V b) · v + (c + b · v)   ≈⟨ +-cong refl (+-comm c _) ⟩
    (a −V b) · v + (b · v + c)   ≈⟨ sym (+-assoc _ _ c) ⟩
    ((a −V b) · v + b · v) + c   ≈⟨ +-cong (dot-diff-+ k a b v) refl ⟩
    a · v + c                    ∎

  kl-value : ∀ k (a b v : Vec k) c → (a −V b) · v + c ≈ c + - ((b −V a) · v)
  kl-value k a b v c = trans (+-comm _ c) (+-cong refl (dot-diff-swap k a b v))

  sub-sub : ∀ B A D → (B + - A) + - D ≈ B + - (A + D)
  sub-sub B A D = trans (+-assoc B (- A) (- D)) (+-cong refl (-‿+-comm A D))

module Weights {c ℓ} (S : CommutativeSemiring c ℓ) where
  open CommutativeSemiring S hiding (zero)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default S
  open import Relation.Binary.Reasoning.Setoid setoid

  change : ∀ n₁ n₂ z₂ w₁ w₂ p f → p * w₂ ≈ w₁ * (z₂ * n₁) → z₂ * n₂ ≈ 1# → n₂ * (w₂ * (p * f)) ≈ n₁ * (w₁ * f)
  change n₁ n₂ z₂ w₁ w₂ p f e zn = begin
    n₂ * (w₂ * (p * f))
      ≈⟨ solve 4 (λ n w p f → n :* (w :* (p :* f)) := (p :* w) :* (n :* f)) refl n₂ w₂ p f ⟩
    (p * w₂) * (n₂ * f)                ≈⟨ *-cong e refl ⟩
    (w₁ * (z₂ * n₁)) * (n₂ * f)
      ≈⟨ solve 5 (λ w z n m f → (w :* (z :* n)) :* (m :* f) := (z :* m) :* (n :* (w :* f))) refl w₁ z₂ n₁ n₂ f ⟩
    (z₂ * n₂) * (n₁ * (w₁ * f))        ≈⟨ *-cong zn refl ⟩
    1# * (n₁ * (w₁ * f))               ≈⟨ *-identityˡ _ ⟩
    n₁ * (w₁ * f)                      ∎
