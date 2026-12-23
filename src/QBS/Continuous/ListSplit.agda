{-# OPTIONS --safe --without-K #-}

-- Separating a sequence on a coproduct by side (plan 08, item 73):
--   * `LL X Y = ListQ X × ListQ Y`, with `consX : X × LL ⇒ LL`, `consY : Y × LL ⇒ LL`, adding a point on one side;
--   * `part : ListQ (X + Y) ⇒ LL X Y`, keeping the order within each side, with its values `part-nil`, `part-cons`,
--     `part-consˡ` (part (inl x ∷ zs) ≈ (x ∷ fst, snd)) and `part-consʳ`.
-- Route: by cases on the length (`ListQ.copairΣ`), each step by cases on the summand (`CoproductParamBin.casesP`); the
-- values hold by computation.
module QBS.Continuous.ListSplit where

open import Level using (lift; lower)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ; !Q)
open import QBS.Colimits using (_+Q_)
open import QBS.Complete using (copairΣ)
open import QBS.CoproductParamBin using (casesP)
open import QBS.Classical using (LEM₁)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.ListQ using (module ListQ)

module ListSplit (lem₁ : LEM₁) where
  open ListQ lem₁ using (Pow; ListQ; nilH; consH)
  open QBS
  open Hom

  LL : QBS S → QBS S → QBS S
  LL X Y = _×Q_ S (ListQ X) (ListQ Y)

  nilLL : ∀ {Z X Y : QBS S} → Hom S Z (LL X Y)
  nilLL {Z} {X} {Y} = pairQ S (_∘H_ S (nilH {X}) (!Q S)) (_∘H_ S (nilH {Y}) (!Q S))

  module _ {X Y : QBS S} where

    consX : Hom S (_×Q_ S X (LL X Y)) (LL X Y)
    consX = pairQ S (_∘H_ S consH (pairQ S (fstQ S) (_∘H_ S (fstQ S) (sndQ S)))) (_∘H_ S (sndQ S) (sndQ S))

    consY : Hom S (_×Q_ S Y (LL X Y)) (LL X Y)
    consY = pairQ S (_∘H_ S (fstQ S) (sndQ S)) (_∘H_ S consH (pairQ S (fstQ S) (_∘H_ S (sndQ S) (sndQ S))))

    consS : Hom S (_×Q_ S (_+Q_ S X Y) (LL X Y)) (LL X Y)
    consS = casesP S {X} {Y} {LL X Y} {LL X Y} consX consY

    partⁿ : ∀ n → Hom S (Pow (_+Q_ S X Y) n) (LL X Y)
    partⁿ zero = nilLL
    partⁿ (suc n) = _∘H_ S consS (pairQ S (fstQ S) (_∘H_ S (partⁿ n) (sndQ S)))

    part : Hom S (ListQ (_+Q_ S X Y)) (LL X Y)
    part = copairΣ S (λ n → Pow (_+Q_ S X Y) (lower n)) (λ n → partⁿ (lower n))

    part-nil : ∀ u → Setoid._≈_ (Carrier (LL X Y))
      (map part ⟨$⟩ (map (nilH {_+Q_ S X Y}) ⟨$⟩ u)) (map (nilLL {ListQ X} {X} {Y}) ⟨$⟩ (map (nilH {X}) ⟨$⟩ u))
    part-nil u = Setoid.refl (Carrier (LL X Y))

    part-cons : ∀ z zs → Setoid._≈_ (Carrier (LL X Y))
      (map part ⟨$⟩ (map consH ⟨$⟩ (z , zs))) (map consS ⟨$⟩ (z , map part ⟨$⟩ zs))
    part-cons z (n , p) = Setoid.refl (Carrier (LL X Y))

    part-consˡ : ∀ x zs → Setoid._≈_ (Carrier (LL X Y))
      (map part ⟨$⟩ (map consH ⟨$⟩ (inj₁ x , zs))) (map consX ⟨$⟩ (x , map part ⟨$⟩ zs))
    part-consˡ x (n , p) = Setoid.refl (Carrier (LL X Y))

    part-consʳ : ∀ y zs → Setoid._≈_ (Carrier (LL X Y))
      (map part ⟨$⟩ (map consH ⟨$⟩ (inj₂ y , zs))) (map consY ⟨$⟩ (y , map part ⟨$⟩ zs))
    part-consʳ y (n , p) = Setoid.refl (Carrier (LL X Y))
