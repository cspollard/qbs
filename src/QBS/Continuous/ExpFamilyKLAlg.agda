{-# OPTIONS --safe --without-K #-}

-- Ring algebra for the KL divergence inside an exponential family (plan 07, item 61; used by `Continuous/ExpFamilyKL`).
-- Over any commutative ring, with `_·_` the dot product of `Analysis/SgLinAlg` and `a −V b` the difference of vectors:
--   * `dot-diff-+`: ⟨a − b, v⟩ + ⟨b, v⟩ ≈ ⟨a, v⟩;  `dot-diff-swap`: ⟨a − b, v⟩ ≈ −⟨b − a, v⟩;
--   * `exponent-sum`: (⟨a − b, v⟩ + c) + ⟨b, v⟩ ≈ ⟨a, v⟩ + c, the exponent of density × member;
--   * `kl-value`: ⟨a − b, v⟩ + (B − A) ≈ (B − A) − ⟨b − a, v⟩;  `sub-sub`: (B − A) − D ≈ B − (A + D);
--   * `shift-exponent`: (−⟨a, v⟩ + A) + (⟨a − b, v⟩ + (B − A)) ≈ −⟨b, v⟩ + B, the exponents of a density against two
--     members (item 62), and `shift-values`, the same for values equal to them;  `dot-congʳ`.
-- Over any commutative semiring (the weights), `Weights.change`: if p w₂ ≈ w₁ (z₂ n₁) and z₂ n₂ ≈ 1 then
-- n₂ (w₂ (p f)) ≈ n₁ (w₁ f), the change of density from the second member to the first; `cancel-weight`: if w e ≈ z
-- and z n ≈ 1 then n (w ((q e) f)) ≈ q f.
-- Route: `Σ-+` and `distribʳ`; `-‿distribˡ-*` and `-‿+-comm` by induction on the length; the rest is rearrangement.
module QBS.Continuous.ExpFamilyKLAlg where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Algebra.Properties.CommutativeSemigroup using (interchange)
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

  private
    neg-add : ∀ x y d → d + y ≈ x → - x + d ≈ - y
    neg-add x y d e = begin
      - x + d               ≈⟨ +-cong (-‿cong (sym e)) refl ⟩
      - (d + y) + d         ≈⟨ +-cong (sym (-‿+-comm d y)) refl ⟩
      (- d + - y) + d       ≈⟨ +-cong (+-comm (- d) (- y)) refl ⟩
      (- y + - d) + d       ≈⟨ +-assoc (- y) (- d) d ⟩
      - y + (- d + d)       ≈⟨ +-cong refl (-‿inverseˡ d) ⟩
      - y + 0#              ≈⟨ +-identityʳ (- y) ⟩
      - y                   ∎

    add-diff : ∀ A B → A + (B + - A) ≈ B
    add-diff A B = trans (+-comm A _) (cancel-add B A)

  shift-exponent : ∀ k (a b v : Vec k) A B → (- (a · v) + A) + ((a −V b) · v + (B + - A)) ≈ - (b · v) + B
  shift-exponent k a b v A B = begin
    (- (a · v) + A) + ((a −V b) · v + (B + - A))    ≈⟨ interchange +-commutativeSemigroup _ _ _ _ ⟩
    (- (a · v) + (a −V b) · v) + (A + (B + - A))
      ≈⟨ +-cong (neg-add (a · v) (b · v) ((a −V b) · v) (dot-diff-+ k a b v)) (add-diff A B) ⟩
    - (b · v) + B                                   ∎

  -- the same for values x = −s + A, y = ⟨a − b, v⟩ + (B − A), z = −t + B with s ≈ ⟨a, v⟩ and t ≈ ⟨b, v⟩
  shift-values : ∀ k (a b v : Vec k) A B {x y z s t} → x ≈ - s + A → s ≈ a · v → y ≈ (a −V b) · v + (B + - A) →
    z ≈ - t + B → t ≈ b · v → x + y ≈ z
  shift-values k a b v A B ex es ey ez et = trans (+-cong (trans ex (+-cong (-‿cong es) refl)) ey)
    (trans (shift-exponent k a b v A B) (sym (trans ez (+-cong (-‿cong et) refl))))

  dot-congʳ : ∀ k (a : Vec k) {v w : Vec k} → (∀ j → v j ≈ w j) → a · v ≈ a · w
  dot-congʳ k a e = Σ-cong k (λ j → *-cong refl (e j))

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

  -- if w e ≈ z and z n ≈ 1, the member with weight w and normaliser n undoes the factor e
  cancel-weight : ∀ n z w e q f → w * e ≈ z → z * n ≈ 1# → n * (w * ((q * e) * f)) ≈ q * f
  cancel-weight n z w e q f we zn = begin
    n * (w * ((q * e) * f))
      ≈⟨ solve 5 (λ n w q e f → n :* (w :* ((q :* e) :* f)) := ((w :* e) :* n) :* (q :* f)) refl n w q e f ⟩
    ((w * e) * n) * (q * f)   ≈⟨ *-cong (trans (*-cong we refl) zn) refl ⟩
    1# * (q * f)              ≈⟨ *-identityˡ _ ⟩
    q * f                     ∎
