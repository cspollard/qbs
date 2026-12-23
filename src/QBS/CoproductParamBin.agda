{-# OPTIONS --safe --without-K #-}

-- A map out of `(X +Q Y) ×Q C` by cases on the summand: the binary coproduct with a parameter (plan 08, item 73).
-- Over any random source:
--   * `casesP f g : (X + Y) × C ⇒ Z` from `f : X × C ⇒ Z` and `g : Y × C ⇒ Z`;
--   * `casesP-inl`, `casesP-inr`, its values, `casesP f g (inj₁ x , c) ≈ f (x , c)`.
-- Route: `Colimits.copair` into the function space `Z^C` (`Exponential.curryQ` of each case), then
-- `Exponential.evalQ`; the values hold by computation.
module QBS.CoproductParamBin where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Colimits using (_+Q_; copair)
open import QBS.Exponential using (evalQ; curryQ)

module _ {ℓ} (S : RandomSource ℓ) where
  open QBS
  open Hom

  module _ {X Y C Z : QBS S} (f : Hom S (_×Q_ S X C) Z) (g : Hom S (_×Q_ S Y C) Z) where

    casesP : Hom S (_×Q_ S (_+Q_ S X Y) C) Z
    casesP = _∘H_ S (evalQ S {C} {Z})
      (pairQ S (_∘H_ S (copair S (curryQ S {X} {C} {Z} f) (curryQ S {Y} {C} {Z} g)) (fstQ S)) (sndQ S))

    casesP-inl : ∀ x c → Setoid._≈_ (Carrier Z) (map casesP ⟨$⟩ (inj₁ x , c)) (map f ⟨$⟩ (x , c))
    casesP-inl x c = Setoid.refl (Carrier Z)

    casesP-inr : ∀ y c → Setoid._≈_ (Carrier Z) (map casesP ⟨$⟩ (inj₂ y , c)) (map g ⟨$⟩ (y , c))
    casesP-inr y c = Setoid.refl (Carrier Z)
