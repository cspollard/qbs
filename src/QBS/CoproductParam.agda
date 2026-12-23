{-# OPTIONS --safe --without-K #-}

-- A map out of `C ×Q ΣQ P` by cases on the summand: the coproduct with a parameter (plan 08, item 67).  Over any
-- random source:
--   * `copairΣ₂ f : C × Σᵢ Pᵢ ⇒ Y` from a family `f i : C × Pᵢ ⇒ Y`;
--   * `copairΣ₂-pt`, its value: `copairΣ₂ f (c , i , x) ≈ f i (c , x)`.
-- Route: `Complete.copairΣ` into the function space `Y^C` (`Exponential.curryQ` of each case, with the arguments
-- swapped), then `Exponential.evalQ`; `copairΣ₂-pt` holds by computation.
module QBS.CoproductParam where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Complete using (ΣQ; copairΣ)
open import QBS.Exponential using (evalQ; curryQ)

module _ {ℓ} (S : RandomSource ℓ) where
  open QBS
  open Hom

  module _ {I : Set ℓ} {P : I → QBS S} {C Y : QBS S} (f : ∀ i → Hom S (_×Q_ S C (P i)) Y) where

    copairΣ₂ : Hom S (_×Q_ S C (ΣQ S P)) Y
    copairΣ₂ = _∘H_ S (evalQ S {C} {Y})
      (pairQ S (_∘H_ S (copairΣ S P (λ i → curryQ S {P i} {C} {Y} (_∘H_ S (f i) (pairQ S (sndQ S) (fstQ S))))) (sndQ S))
        (fstQ S))

    copairΣ₂-pt : ∀ c i x → Setoid._≈_ (Carrier Y) (map copairΣ₂ ⟨$⟩ (c , (i , x))) (map (f i) ⟨$⟩ (c , x))
    copairΣ₂-pt c i x = Setoid.refl (Carrier Y)
