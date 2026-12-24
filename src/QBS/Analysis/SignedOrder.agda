{-# OPTIONS --safe --without-K #-}

-- The order on the signed values `Sg` of `SignedOmega.Bounded` over any ω-semiring (plan 08, item 78):
--   * `x ≤S y`, the cross-added inequality pos x + neg y + k ≤ pos y + neg x + k with a finite witness k (as
--     `SignedInf._≤∞_`);
--   * `≃⇒≤S`, `≤S-refl`, `≤S-trans`, `≤S-resp` (along ≃), `≤S-antisym`, bundled as `≤S-isPartialOrder`;
--   * `+S-mono-≤`: sums are monotone.
-- Route: transitivity has the witness k₁ + k₂ + pos y + neg y of `Signed.≃-trans`, finite since y is; `≤S-antisym`
-- adds the two witnesses.  The algebra is by the ring solver over the abstract semiring.
module QBS.Analysis.SignedOrder where

import Level as L
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Structures using (IsPartialOrder)

open import QBS.Analysis.Omega
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)

module SignedOrder (A : OmegaSemiring (L.suc L.zero)) where
  open OmegaSemiring A renaming (Carrier to ∣A∣)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open Bounded A using (Bnd; finite; Sg; _≃_; _+S_; mk≃; ≃-refl; ≃-sym; Sgˢ)
  open SubSemiring finite using (Is-+)
  open Sg

  infix 4 _≤S_
  record _≤S_ (x y : Sg) : Set (L.suc L.zero) where
    constructor mk≤S
    field
      k : ∣A∣
      k-fin : Bnd k
      le : pos x + neg y + k ≤ pos y + neg x + k

  ≃⇒≤S : ∀ {x y} → x ≃ y → x ≤S y
  ≃⇒≤S (mk≃ k f e) = mk≤S k f (≤-reflexive e)

  ≤S-refl : ∀ {x} → x ≤S x
  ≤S-refl = ≃⇒≤S ≃-refl

  private
    trans-le : ∀ px nx py ny pz nz k₁ k₂ → px + ny + k₁ ≤ py + nx + k₁ → py + nz + k₂ ≤ pz + ny + k₂ →
      px + nz + (k₁ + k₂ + py + ny) ≤ pz + nx + (k₁ + k₂ + py + ny)
    trans-le px nx py ny pz nz k₁ k₂ e₁ e₂ = ≤-trans (≤-reflexive (solve 6
      (λ px nz k1 k2 py ny → px :+ nz :+ (k1 :+ k2 :+ py :+ ny) := (px :+ ny :+ k1) :+ (py :+ nz :+ k2)) refl
        px nz k₁ k₂ py ny))
      (≤-trans (+-mono e₁ e₂) (≤-reflexive (solve 6
      (λ py nx k1 pz ny k2 → (py :+ nx :+ k1) :+ (pz :+ ny :+ k2) := pz :+ nx :+ (k1 :+ k2 :+ py :+ ny)) refl
        py nx k₁ pz ny k₂)))

  ≤S-trans : ∀ {x y z} → x ≤S y → y ≤S z → x ≤S z
  ≤S-trans {x} {y} {z} (mk≤S k₁ f₁ e₁) (mk≤S k₂ f₂ e₂) =
    mk≤S (k₁ + k₂ + pos y + neg y) (Is-+ (Is-+ (Is-+ f₁ f₂) (pos-fin y)) (neg-fin y))
      (trans-le (pos x) (neg x) (pos y) (neg y) (pos z) (neg z) k₁ k₂ e₁ e₂)

  ≤S-resp : ∀ {x x′ y y′} → x ≃ x′ → y ≃ y′ → x ≤S y → x′ ≤S y′
  ≤S-resp ex ey h = ≤S-trans (≃⇒≤S (≃-sym ex)) (≤S-trans h (≃⇒≤S ey))

  private
    mono-shuffle : ∀ a b c d k l → (a + c) + (b + d) + (k + l) ≈ (a + b + k) + (c + d + l)
    mono-shuffle = solve 6 (λ a b c d k l → (a :+ c) :+ (b :+ d) :+ (k :+ l) := (a :+ b :+ k) :+ (c :+ d :+ l)) refl

  -- sums are monotone, with the sum of the witnesses
  +S-mono-≤ : ∀ {x x′ y y′} → x ≤S x′ → y ≤S y′ → x +S y ≤S x′ +S y′
  +S-mono-≤ {x} {x′} {y} {y′} (mk≤S k₁ f₁ e₁) (mk≤S k₂ f₂ e₂) = mk≤S (k₁ + k₂) (Is-+ f₁ f₂)
    (≤-trans (≤-reflexive (mono-shuffle (pos x) (neg x′) (pos y) (neg y′) k₁ k₂))
      (≤-trans (+-mono e₁ e₂) (≤-reflexive (sym (mono-shuffle (pos x′) (neg x) (pos y′) (neg y) k₁ k₂)))))

  private
    -- adding a further witness on the right, or on the left
    extʳ : ∀ a b k₁ k₂ → a + k₁ ≤ b + k₁ → a + (k₁ + k₂) ≤ b + (k₁ + k₂)
    extʳ a b k₁ k₂ h = ≤-trans (≤-reflexive (sym (+-assoc a k₁ k₂)))
      (≤-trans (+-mono h ≤-refl) (≤-reflexive (+-assoc b k₁ k₂)))

    extˡ : ∀ a b k₁ k₂ → a + k₂ ≤ b + k₂ → a + (k₁ + k₂) ≤ b + (k₁ + k₂)
    extˡ a b k₁ k₂ h = ≤-trans (≤-reflexive (+-cong refl (+-comm k₁ k₂)))
      (≤-trans (extʳ a b k₂ k₁ h) (≤-reflexive (+-cong refl (+-comm k₂ k₁))))

  ≤S-antisym : ∀ {x y} → x ≤S y → y ≤S x → x ≃ y
  ≤S-antisym {x} {y} (mk≤S k₁ f₁ e₁) (mk≤S k₂ f₂ e₂) = mk≃ (k₁ + k₂) (Is-+ f₁ f₂)
    (≤-antisym (extʳ (pos x + neg y) (pos y + neg x) k₁ k₂ e₁) (extˡ (pos y + neg x) (pos x + neg y) k₁ k₂ e₂))

  ≤S-isPartialOrder : IsPartialOrder _≃_ _≤S_
  ≤S-isPartialOrder = record
    { isPreorder = record { isEquivalence = Setoid.isEquivalence Sgˢ ; reflexive = ≃⇒≤S ; trans = ≤S-trans }
    ; antisym = ≤S-antisym }
