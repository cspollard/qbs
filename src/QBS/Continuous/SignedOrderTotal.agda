{-# OPTIONS --safe --without-K #-}

-- The order on the signed values over the lower reals is total, and its strict order is that of an ordered field:
--   * `≤S-cancel`, `≤S-intro`: x ≤S y iff pos x + neg y ≤ pos y + neg x (no witness);
--   * `≤S-total`, `_≤S?_`, `_≃S?_`, `≤S-isTotalOrder`, `≤S-isDecTotalOrder`;
--   * for x <S y = ¬ y ≤S x and x #S y = x <S y ⊎ y <S x (from `Analysis/StrictFromTotal`): `≤S-stable`, `≤S⇒≯S`,
--     `<S-resp-≃`, `<S-asym`, `<S-cotrans`, `<S-tight`, `#S⇔<S⊎>`, `<S-isStrictPartialOrder`;
--   * `0<1S` and `+S-mono-<`.
-- Route: the finite witness of `≤S` cancels (`LowerRealsNear.cancel-bnd-⊑`), and then totality is `MonusAlg.cut-total`
-- on the two cross-added sums.  `0<1S`: 1 ≤ 0 puts 0 in the cut 0.  `+S-mono-<` adds −z to both sides.
-- Plan 07, item 81.
module QBS.Continuous.SignedOrderTotal where

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Algebra.Structures using (IsCommutativeRing)
open import Relation.Binary.Structures using (IsTotalOrder; IsDecTotalOrder)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.LowerReals using (module _⊑_)
open import QBS.Analysis.LowerRealsNear using (module Near)
open import QBS.Analysis.RationalLemmas using (0ℚᵘ; 0<1; <-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
import QBS.Analysis.StrictFromTotal as StrictFromTotal

open _⊑_ using (ap)

module SignedOrderTotal (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≤_; _+_; 0#; 1#; +-comm; +-identityʳ; ≤-trans; ≤-reflexive; +-mono; ≤-refl)
    renaming (sym to symᴬ; trans to transᴬ)
  open Bounded A using (Sg; _−_[_,_]; _≃_; _+S_; -S_; 0S; 1S; +S-assoc; +S-inverseʳ; +S-cong; ≃-refl; ≃-sym; ≃-trans;
    isCommutativeRing; finite)
  open SignedOrder A public using (_≤S_; mk≤S; ≃⇒≤S; ≤S-refl; ≤S-trans; ≤S-resp; ≤S-antisym; ≤S-isPartialOrder; +S-mono-≤)
  open Near (lemOf lem₁) using (cancel-bnd-⊑)
  open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
  open MonusAlg lem₁ using (cut-total)
  open Sg
  open SubSemiring finite using (Is-0)
  open IsCommutativeRing isCommutativeRing using () renaming (+-identityʳ to +S-identityʳ)

  -- the finite witness cancels
  ≤S-cancel : ∀ {x y} → x ≤S y → pos x + neg y ≤ pos y + neg x
  ≤S-cancel {x} {y} (mk≤S k fk le) = cancel-bnd-⊑ {k} (bnd-rat k fk)
    (≤-trans (≤-reflexive (+-comm k (pos x + neg y))) (≤-trans le (≤-reflexive (+-comm (pos y + neg x) k))))

  ≤S-intro : ∀ {x y} → pos x + neg y ≤ pos y + neg x → x ≤S y
  ≤S-intro le = mk≤S 0# Is-0 (+-mono le ≤-refl)

  ≤S-total : ∀ x y → x ≤S y ⊎ y ≤S x
  ≤S-total x y with cut-total (pos x + neg y) (pos y + neg x)
  ... | inj₁ le = inj₁ (≤S-intro le)
  ... | inj₂ ge = inj₂ (≤S-intro ge)

  infix 4 _≤S?_
  _≤S?_ : ∀ x y → Dec (x ≤S y)
  x ≤S? y with lem₁ (x ≤S y)
  ... | inj₁ le = yes le
  ... | inj₂ nle = no nle

  ≤S-isTotalOrder : IsTotalOrder _≃_ _≤S_
  ≤S-isTotalOrder = record { isPartialOrder = ≤S-isPartialOrder ; total = ≤S-total }

  _≃S?_ : ∀ x y → Dec (x ≃ y)
  x ≃S? y with x ≤S? y | y ≤S? x
  ... | yes p | yes q = yes (≤S-antisym p q)
  ... | no n | _ = no (λ e → n (≃⇒≤S e))
  ... | yes _ | no n = no (λ e → n (≃⇒≤S (≃-sym e)))

  ≤S-isDecTotalOrder : IsDecTotalOrder _≃_ _≤S_
  ≤S-isDecTotalOrder = record { isTotalOrder = ≤S-isTotalOrder ; _≟_ = _≃S?_ ; _≤?_ = _≤S?_ }

  open StrictFromTotal ≤S-isTotalOrder _≤S?_ public using () renaming
    (_<_ to _<S_; _#_ to _#S_; ≤-stable to ≤S-stable; ≤⇒≯ to ≤S⇒≯S; <-resp-≈ to <S-resp-≃; <-asym to <S-asym;
     <-cotrans to <S-cotrans; <-tight to <S-tight; #⇔<⊎> to #S⇔<S⊎>; <-irrefl to <S-irrefl; <-trans to <S-trans;
     ≤-<-trans to ≤S-<S-trans; <-isStrictPartialOrder to <S-isStrictPartialOrder)

  0<1S : 0S <S 1S
  0<1S le = <-irrefl ≃ℚ-refl (ap 1≤0 0ℚᵘ 0<1)
    where
      1≤0 : 1# ≤ 0#
      1≤0 = ≤-trans (≤-reflexive (symᴬ (+-identityʳ 1#))) (≤-trans (≤S-cancel le) (≤-reflexive (+-identityʳ 0#)))

  private
    add-neg : ∀ w z → (w +S z) +S (-S z) ≃ w
    add-neg w z = ≃-trans (+S-assoc w z (-S z)) (≃-trans (+S-cong (≃-refl {w}) (+S-inverseʳ z)) (+S-identityʳ w))

  +S-mono-< : ∀ {x y} z → x <S y → (x +S z) <S (y +S z)
  +S-mono-< {x} {y} z x<y le = x<y (≤S-resp (add-neg y z) (add-neg x z) (+S-mono-≤ le (≤S-refl { -S z})))
