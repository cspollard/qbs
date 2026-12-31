{-# OPTIONS --safe --without-K #-}

-- Retracts of Cantor space (helper for `Continuous/CondExp`):
--   * `Retract Y`: maps code : Y ⇒ ℛ and decode : ℛ ⇒ Y with decode ∘ code = id;
--   * `WQ`, the one-point space, products and finite products of retracts are retracts.
-- Route: `WQ` by `DigitCode.decode-code`; a pair is coded by interleaving (`Sample.toH`, `fromH`); finite products by
-- induction.
module QBS.Continuous.BorelRetract where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Level using (lift)
open import Data.Bool.Base using (false)
open import Data.Product.Base using (Σ; _,_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (zero; suc)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_; 1Q; !Q; fstQ; sndQ; pairQ)
open import QBS.Classical using (LEM₁; lemOf)
import QBS.Probes as Probes
open import QBS.Continuous.Sample using (S; toH; fromH; merge-evens; merge-odds)
open import QBS.Continuous.DigitCode using (module DigitCode)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.FinProd using (module FinProd)

module BorelRetract (lem₁ : LEM₁) where
  open Weights (lemOf lem₁) using (WQ)
  open FinProd lem₁ using (ΠQ)
  open DigitCode (lemOf lem₁) using (code; decode; decode-code)
  open QBS
  open Hom

  private
    ℛ = Probes.ℛQ S
    r₀ : Setoid.Carrier (QBS.Carrier ℛ)
    r₀ = lift (λ _ → false)

  -- code : Y ⇒ ℛ with a left inverse
  Retract : QBS S → Set₁
  Retract Y = Σ (Hom S Y ℛ) (λ code → Σ (Hom S ℛ Y) (λ decode →
    ∀ y → Setoid._≈_ (Carrier Y) (map decode ⟨$⟩ (map code ⟨$⟩ y)) y))

  private
    point : Hom S (1Q S) ℛ
    point = record
      { map = record { to = λ _ → r₀ ; cong = λ _ → Setoid.refl (Carrier ℛ) }
      ; map-random = λ _ → const-random ℛ r₀ }

  retract-WQ : Retract WQ
  retract-WQ = code , decode , decode-code

  retract-1 : Retract (1Q S)
  retract-1 = point , !Q S , (λ _ → Setoid.refl (Carrier (1Q S)))

  retract-× : ∀ {Y Z : QBS S} → Retract Y → Retract Z → Retract (_×Q_ S Y Z)
  retract-× {Y} {Z} (c₁ , d₁ , h₁) (c₂ , d₂ , h₂) =
    _∘H_ S toH (pairQ S (_∘H_ S c₁ (fstQ S)) (_∘H_ S c₂ (sndQ S))) ,
    pairQ S (_∘H_ S d₁ (_∘H_ S (fstQ S) fromH)) (_∘H_ S d₂ (_∘H_ S (sndQ S) fromH)) ,
    λ (y , z) →
      Setoid.trans (Carrier Y) (Func.cong (map d₁) (merge-evens (map c₁ ⟨$⟩ y) (map c₂ ⟨$⟩ z))) (h₁ y) ,
      Setoid.trans (Carrier Z) (Func.cong (map d₂) (merge-odds (map c₁ ⟨$⟩ y) (map c₂ ⟨$⟩ z))) (h₂ z)

  retract-Π : ∀ n (Ys : Fin n → QBS S) → (∀ i → Retract (Ys i)) → Retract (ΠQ n Ys)
  retract-Π zero Ys h = retract-1
  retract-Π (suc n) Ys h = retract-× (h zero) (retract-Π n (λ i → Ys (suc i)) (λ i → h (suc i)))
