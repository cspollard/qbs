{-# OPTIONS --safe --without-K #-}

-- Weierstrass' theorem on [0, 1] with dyadic tolerances, over an abstract Archimedean ordered Heyting field with a
-- pseudo-ordered lattice.  h is any sequence with h 0 ≈ 1 and h (n+1) + h (n+1) ≈ h n, that is h n = ½ⁿ.
--   * `modulus≈` : h n ≈ 1/[1+ N n ] with 1 + N n = 2ⁿ, and `h≤` : h n ≤ 1/[1+ n ];
--   * `dyadic-weierstrass`: if |s − t| ≤ h (ω n) implies |f s − f t| ≤ h n on [0, 1], then for every m there are a degree
--     d and coefficients c with |f x − polyᶠ d c x| ≤ h m on [0, 1], where polyᶠ d c x = c 0 + Σⱼ<d c (j+1) x^(j+1).
-- Route: `agda-reals`' `polynomial-approximation` (Bernstein) at the accuracy 1/[1+ N m ], with the modulus N ∘ ω; its
-- sum is re-indexed as the constant term plus a `SgLinAlg.Σ` over `Fin d` by `Σ-split`.
-- Plan 07, item 66 (b).  Outside `src/`, so that `qbs` itself does not need `agda-reals`.
open import Algebra.Core using (Op₁; Op₂)
open import Relation.Binary.Core using (Rel)
open import Data.Real.Abstract.Field.Structures using (IsOrderedHeytingField)
open import Data.Real.Abstract.Lattice.Structures using (IsPseudoOrderedLattice)

module QBS.Reals.DyadicWeierstrass
  {a ℓ ℓ₂ ℓ₃} {A : Set a} {_≈_ : Rel A ℓ} {_#_ : Rel A ℓ₂} {_<_ : Rel A ℓ₃}
  {_+_ _*_ : Op₂ A} { -_ : Op₁ A} {0# 1# : A} {_⊔_ _⊓_ : Op₂ A}
  (F : IsOrderedHeytingField _≈_ _#_ _+_ _*_ -_ 0# 1# _<_)
  (L : IsPseudoOrderedLattice _≈_ _<_ _⊔_ _⊓_) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (toℕ)
open import Data.Nat.Base as ℕ using (ℕ; zero; suc; s≤s; z≤n)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ-syntax; _,_)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong; sym)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)

open IsOrderedHeytingField F hiding (sym) renaming (trans to ≈-trans)
open IsOrderedHeytingField F using () renaming (sym to ≈-sym)
open import Data.Real.Abstract.Archimedean F using (IsArchimedean; fromℕ; fromℕ-+)
open import Data.Real.Abstract.Complete F using (1/[1+_]; 1/[1+]-inverse)
open import Data.Real.Abstract.Field.Modulus F using (1/[1+]-anti)
open import Data.Real.Abstract.Field.Abs F L using (∣_∣)
open import Data.Real.Abstract.Series.Base F L using (Σ[<_]_; Σ-split)
open import Data.Real.Abstract.Root.Structures F L using (_^_)
open import Data.Real.Abstract.Derivative.Base F L using (_∈[_,_])
open import Data.Real.Abstract.Continuity F L using (IsUniformlyContinuous)
open import Data.Real.Abstract.Approximation.Bernstein.Coefficients F L using (polynomial-approximation)

private
  CR : CommutativeRing _ _
  CR = record { isCommutativeRing = isCommutativeRing }

  Sd : Setoid _ _
  Sd = record { isEquivalence = isEquivalence }

open SgLinAlg CR public using () renaming (Σ to Σᶠ)
open SetoidReasoning Sd

-- c 0 + Σⱼ<d c (j+1) x^(j+1)
polyᶠ : (d : ℕ) (c : ℕ → A) → A → A
polyᶠ d c x = c 0 + Σᶠ d (λ j → c (suc (toℕ j)) * (x ^ suc (toℕ j)))

-- 1 + N n = 2ⁿ
N : ℕ → ℕ
N zero = 0
N (suc n) = suc (N n ℕ.+ N n)

private
  N-suc : ∀ n → suc (N (suc n)) ≡ suc (N n) ℕ.+ suc (N n)
  N-suc n = cong suc (sym (ℕP.+-suc (N n) (N n)))

  n≤N : ∀ n → n ℕ.≤ N n
  n≤N zero = z≤n
  n≤N (suc n) = s≤s (ℕP.≤-trans (n≤N n) (ℕP.m≤m+n (N n) (N n)))

  -- the sum to degree d as the constant term and a sum over `Fin d`
  Σ-Fin : ∀ d (g : ℕ → A) → (Σ[< suc d ] g) ≈ (g 0 + Σᶠ d (λ j → g (suc (toℕ j))))
  Σ-Fin zero g = +-comm 0# (g 0)
  Σ-Fin (suc d) g = ≈-trans (Σ-split g 1 (suc d))
    (+-cong (+-identityˡ (g 0)) (Σ-Fin d (λ i → g (suc i))))

module Dyadic (h : ℕ → A) (h-zero : h 0 ≈ 1#) (h-double : ∀ n → (h (suc n) + h (suc n)) ≈ h n) where

  private
    two-pow : ∀ n → (fromℕ (suc (N n)) * h n) ≈ 1#
    two-pow zero = ≈-trans (*-cong (+-identityʳ 1#) h-zero) (*-identityˡ 1#)
    two-pow (suc n) = begin
      fromℕ (suc (N (suc n))) * h (suc n)      ≡⟨ cong (λ k → fromℕ k * h (suc n)) (N-suc n) ⟩
      fromℕ (suc (N n) ℕ.+ suc (N n)) * h (suc n)
        ≈⟨ *-cong (fromℕ-+ (suc (N n)) (suc (N n))) refl ⟩
      (M + M) * h (suc n)                      ≈⟨ distribʳ (h (suc n)) M M ⟩
      (M * h (suc n)) + (M * h (suc n))        ≈⟨ ≈-sym (distribˡ M (h (suc n)) (h (suc n))) ⟩
      M * (h (suc n) + h (suc n))              ≈⟨ *-cong refl (h-double n) ⟩
      M * h n                                  ≈⟨ two-pow n ⟩
      1# ∎
      where M = fromℕ (suc (N n))

  modulus≈ : ∀ n → h n ≈ 1/[1+ N n ]
  modulus≈ n = begin
    h n                  ≈⟨ ≈-sym (*-identityˡ (h n)) ⟩
    1# * h n             ≈⟨ *-cong (≈-sym (≈-trans (*-comm i M) (1/[1+]-inverse (N n)))) refl ⟩
    (i * M) * h n        ≈⟨ *-assoc i M (h n) ⟩
    i * (M * h n)        ≈⟨ *-cong refl (two-pow n) ⟩
    i * 1#               ≈⟨ *-identityʳ i ⟩
    i ∎
    where M = fromℕ (suc (N n))
          i = 1/[1+ N n ]

  h≤ : ∀ n → h n ≤ 1/[1+ n ]
  h≤ n = ≤-respˡ-≈ (≈-sym (modulus≈ n)) (1/[1+]-anti (n≤N n))

  dyadic⇒uc : ∀ f (ω : ℕ → ℕ) →
    (∀ n s t → s ∈[ 0# , 1# ] → t ∈[ 0# , 1# ] → ∣ s - t ∣ ≤ h (ω n) → ∣ f s - f t ∣ ≤ h n) →
    IsUniformlyContinuous 0# 1# f
  dyadic⇒uc f ω est = record
    { ω = λ n → N (ω n)
    ; est = λ n s t s∈ t∈ close → ≤-trans {∣ f s - f t ∣} {h n} {1/[1+ n ]}
        (est n s t s∈ t∈ (≤-respʳ-≈ (≈-sym (modulus≈ (ω n))) close)) (h≤ n) }

  dyadic-weierstrass : IsArchimedean → ∀ f (ω : ℕ → ℕ) →
    (∀ n s t → s ∈[ 0# , 1# ] → t ∈[ 0# , 1# ] → ∣ s - t ∣ ≤ h (ω n) → ∣ f s - f t ∣ ≤ h n) →
    ∀ m → Σ[ d ∈ ℕ ] Σ[ c ∈ (ℕ → A) ] (∀ x → x ∈[ 0# , 1# ] →
      ∣ f x - polyᶠ d c x ∣ ≤ h m)
  dyadic-weierstrass arch f ω est m =
    let (d , c , within) = polynomial-approximation arch f (dyadic⇒uc f ω est) (N m)
    in d , c , λ x x∈ → ≤-respʳ-≈ (≈-sym (modulus≈ m))
         (≤-respˡ-≈ (⊔-cong′ (+-cong refl (-‿cong (value d c x)))) (within x x∈))
    where
      ⊔-cong′ : ∀ {u v} → u ≈ v → ∣ u ∣ ≈ ∣ v ∣
      ⊔-cong′ e = IsPseudoOrderedLattice.⊔-cong L e (-‿cong e)

      value : ∀ d (c : ℕ → A) x →
        (Σ[< suc d ] (λ j → c j * (x ^ j))) ≈ polyᶠ d c x
      value d c x = ≈-trans (Σ-Fin d (λ j → c j * (x ^ j))) (+-cong (*-identityʳ (c 0)) refl)
