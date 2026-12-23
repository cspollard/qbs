{-# OPTIONS --safe --without-K #-}

-- Finite sequences in a quasi-Borel space: the countable coproduct of the powers Xⁿ (plan 08, item 67).  Over the
-- continuous random source:
--   * `Pow X n`, the power Xⁿ (`FinProd.ΠQ`), `ListQ X`, the sequences, and the injection `inj n : Xⁿ ⇒ ListQ X`;
--   * the constructors `nilH` and `consH`, and append `_++_ : ListQ X × ListQ X ⇒ ListQ X`;
--   * `mapL h`, the map h applied to every entry, and `prodL g = (x₁ … xₙ) ↦ ∏ᵢ g(xᵢ)`;
--   * the values of `prodL` (`prodL-nil`, `prodL-cons`, `prodL-++`, `prodL-mapL`, `prodL-1`);
--   * the unit and associativity laws of append (`++-nilˡ`, `++-consˡ`, `++-nilʳ`, `++-assoc`) and the action of
--     `mapL` (`mapL-nil`, `mapL-cons`, `mapL-++`).
-- Route: `consH` and `_++_` by cases on the length (`CoproductParam.copairΣ₂`), `mapL` and `prodL` by
-- `Complete.copairΣ`, from `IID.fⁿ` and `FinProd.prodT`.  The laws at nil and cons hold by computation; the others
-- are inductions on the length.
module QBS.Continuous.ListQ where

open import Level using (lift; lower)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning
open import Categories.Object.Coproduct.Indexed using (IndexedCoproductOf)

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ; 1Q)
open import QBS.Complete using (ΣQ; copairΣ; indexedCoproduct)
open import QBS.CoproductParam using (copairΣ₂)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.IID using (module IID)

module ListQ (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong; *-assoc; *-identityˡ; setoid)
  open Weights (lemOf lem₁) using (WQ; constW)
  open FinProd lem₁ using (ΠQ; prodT)
  open IID lem₁ using (fⁿ)
  open QBS
  open Hom

  Pow : QBS S → ℕ → QBS S
  Pow X n = ΠQ n (λ _ → X)

  ListQ : QBS S → QBS S
  ListQ X = ΣQ S (λ n → Pow X (lower n))

  inj : ∀ {X} n → Hom S (Pow X n) (ListQ X)
  inj {X} n = IndexedCoproductOf.ι (indexedCoproduct S (λ m → Pow X (lower m))) (lift n)

  nilH : ∀ {X} → Hom S (1Q S) (ListQ X)
  nilH {X} = inj {X} zero

  consH : ∀ {X} → Hom S (_×Q_ S X (ListQ X)) (ListQ X)
  consH {X} = copairΣ₂ S {P = λ n → Pow X (lower n)} {C = X} (λ n → inj {X} (suc (lower n)))

  -- append, by cases on the length of the first sequence
  appⁿ : ∀ {X} n → Hom S (_×Q_ S (Pow X n) (ListQ X)) (ListQ X)
  appⁿ zero = sndQ S
  appⁿ (suc n) = _∘H_ S consH
    (pairQ S (_∘H_ S (fstQ S) (fstQ S)) (_∘H_ S (appⁿ n) (pairQ S (_∘H_ S (sndQ S) (fstQ S)) (sndQ S))))

  _++_ : ∀ {X} → Hom S (_×Q_ S (ListQ X) (ListQ X)) (ListQ X)
  _++_ {X} = _∘H_ S
    (copairΣ₂ S {P = λ n → Pow X (lower n)} {C = ListQ X} (λ n → _∘H_ S (appⁿ (lower n)) (pairQ S (sndQ S) (fstQ S))))
    (pairQ S (sndQ S) (fstQ S))

  mapL : ∀ {X Y} → Hom S X Y → Hom S (ListQ X) (ListQ Y)
  mapL {X} {Y} h = copairΣ S (λ n → Pow X (lower n)) (λ n → _∘H_ S (inj {Y} (lower n)) (fⁿ h (lower n)))

  prodL : ∀ {X} → Hom S X WQ → Hom S (ListQ X) WQ
  prodL {X} g = copairΣ S (λ n → Pow X (lower n)) (λ n → prodT (lower n) (λ _ → X) (λ _ → g))

  ----------------------------------------------------------------------------
  -- the product of a test over a sequence

  prodL-nil : ∀ {X} (g : Hom S X WQ) u → map (prodL g) ⟨$⟩ (map (nilH {X}) ⟨$⟩ u) ≈ 1#
  prodL-nil g u = refl

  prodL-cons : ∀ {X} (g : Hom S X WQ) x xs →
    map (prodL g) ⟨$⟩ (map consH ⟨$⟩ (x , xs)) ≈ (map g ⟨$⟩ x) * (map (prodL g) ⟨$⟩ xs)
  prodL-cons g x xs = refl

  module _ {X : QBS S} (g : Hom S X WQ) where

    private
      prodL-app : ∀ n (p : ∣ Pow X n ∣) ys →
        map (prodL g) ⟨$⟩ (map (appⁿ n) ⟨$⟩ (p , ys)) ≈ (map (prodL g) ⟨$⟩ (lift n , p)) * (map (prodL g) ⟨$⟩ ys)
      prodL-app zero p ys = sym (*-identityˡ _)
      prodL-app (suc n) (x , p) ys = begin
        (map g ⟨$⟩ x) * (map (prodL g) ⟨$⟩ (map (appⁿ n) ⟨$⟩ (p , ys)))         ≈⟨ *-cong refl (prodL-app n p ys) ⟩
        (map g ⟨$⟩ x) * ((map (prodL g) ⟨$⟩ (lift n , p)) * (map (prodL g) ⟨$⟩ ys)) ≈⟨ sym (*-assoc _ _ _) ⟩
        ((map g ⟨$⟩ x) * (map (prodL g) ⟨$⟩ (lift n , p))) * (map (prodL g) ⟨$⟩ ys) ∎
        where open SetoidReasoning setoid

    prodL-++ : ∀ xs ys → map (prodL g) ⟨$⟩ (map _++_ ⟨$⟩ (xs , ys)) ≈ (map (prodL g) ⟨$⟩ xs) * (map (prodL g) ⟨$⟩ ys)
    prodL-++ (n , p) ys = prodL-app (lower n) p ys

  prodL-mapL : ∀ {X Y} (h : Hom S X Y) (g : Hom S Y WQ) xs →
    map (prodL g) ⟨$⟩ (map (mapL h) ⟨$⟩ xs) ≈ map (prodL (_∘H_ S g h)) ⟨$⟩ xs
  prodL-mapL {X} {Y} h g (n , p) = go (lower n) p
    where
      go : ∀ n (p : ∣ Pow X n ∣) →
        map (prodT n (λ _ → Y) (λ _ → g)) ⟨$⟩ (map (fⁿ h n) ⟨$⟩ p) ≈ map (prodT n (λ _ → X) (λ _ → _∘H_ S g h)) ⟨$⟩ p
      go zero p = refl
      go (suc n) (x , p) = *-cong refl (go n p)

  prodL-1 : ∀ {X} xs → map (prodL (constW {X} 1#)) ⟨$⟩ xs ≈ 1#
  prodL-1 {X} (n , p) = go (lower n) p
    where
      go : ∀ n (p : ∣ Pow X n ∣) → map (prodT n (λ _ → X) (λ _ → constW {X} 1#)) ⟨$⟩ p ≈ 1#
      go zero p = refl
      go (suc n) (x , p) = trans (*-identityˡ _) (go n p)

  ----------------------------------------------------------------------------
  -- append and map

  ++-nilˡ : ∀ {X} u (ys : ∣ ListQ X ∣) → Setoid._≈_ (Carrier (ListQ X)) (map _++_ ⟨$⟩ (map nilH ⟨$⟩ u , ys)) ys
  ++-nilˡ {X} u ys = Setoid.refl (Carrier (ListQ X))

  ++-consˡ : ∀ {X} x (xs ys : ∣ ListQ X ∣) → Setoid._≈_ (Carrier (ListQ X))
    (map _++_ ⟨$⟩ (map consH ⟨$⟩ (x , xs) , ys)) (map consH ⟨$⟩ (x , map _++_ ⟨$⟩ (xs , ys)))
  ++-consˡ {X} x xs ys = Setoid.refl (Carrier (ListQ X))

  ++-nilʳ : ∀ {X} (xs : ∣ ListQ X ∣) u → Setoid._≈_ (Carrier (ListQ X)) (map _++_ ⟨$⟩ (xs , map nilH ⟨$⟩ u)) xs
  ++-nilʳ {X} (n , p) u = go (lower n) p
    where
      go : ∀ n (p : ∣ Pow X n ∣) →
        Setoid._≈_ (Carrier (ListQ X)) (map (appⁿ n) ⟨$⟩ (p , map nilH ⟨$⟩ u)) (lift n , p)
      go zero p = Setoid.refl (Carrier (ListQ X))
      go (suc n) (x , p) = Func.cong (map consH) (Setoid.refl (Carrier X) , go n p)

  ++-assoc : ∀ {X} (xs ys zs : ∣ ListQ X ∣) → Setoid._≈_ (Carrier (ListQ X))
    (map _++_ ⟨$⟩ (map _++_ ⟨$⟩ (xs , ys) , zs)) (map _++_ ⟨$⟩ (xs , map _++_ ⟨$⟩ (ys , zs)))
  ++-assoc {X} (n , p) ys zs = go (lower n) p
    where
      go : ∀ n (p : ∣ Pow X n ∣) → Setoid._≈_ (Carrier (ListQ X))
        (map _++_ ⟨$⟩ (map (appⁿ n) ⟨$⟩ (p , ys) , zs)) (map (appⁿ n) ⟨$⟩ (p , map _++_ ⟨$⟩ (ys , zs)))
      go zero p = Setoid.refl (Carrier (ListQ X))
      go (suc n) (x , p) = Func.cong (map consH) (Setoid.refl (Carrier X) , go n p)

  mapL-nil : ∀ {X Y} (h : Hom S X Y) u →
    Setoid._≈_ (Carrier (ListQ Y)) (map (mapL h) ⟨$⟩ (map nilH ⟨$⟩ u)) (map nilH ⟨$⟩ u)
  mapL-nil {Y = Y} h u = Setoid.refl (Carrier (ListQ Y))

  mapL-cons : ∀ {X Y} (h : Hom S X Y) x xs → Setoid._≈_ (Carrier (ListQ Y))
    (map (mapL h) ⟨$⟩ (map consH ⟨$⟩ (x , xs))) (map consH ⟨$⟩ (map h ⟨$⟩ x , map (mapL h) ⟨$⟩ xs))
  mapL-cons {Y = Y} h x xs = Setoid.refl (Carrier (ListQ Y))

  mapL-++ : ∀ {X Y} (h : Hom S X Y) xs ys → Setoid._≈_ (Carrier (ListQ Y))
    (map (mapL h) ⟨$⟩ (map _++_ ⟨$⟩ (xs , ys))) (map _++_ ⟨$⟩ (map (mapL h) ⟨$⟩ xs , map (mapL h) ⟨$⟩ ys))
  mapL-++ {X} {Y} h (n , p) ys = go (lower n) p
    where
      go : ∀ n (p : ∣ Pow X n ∣) → Setoid._≈_ (Carrier (ListQ Y))
        (map (mapL h) ⟨$⟩ (map (appⁿ n) ⟨$⟩ (p , ys)))
        (map _++_ ⟨$⟩ (map (mapL h) ⟨$⟩ (lift n , p) , map (mapL h) ⟨$⟩ ys))
      go zero p = Setoid.refl (Carrier (ListQ Y))
      go (suc n) (x , p) = Setoid.trans (Carrier (ListQ Y)) (mapL-cons h x (map (appⁿ n) ⟨$⟩ (p , ys)))
        (Func.cong (map consH) (Setoid.refl (Carrier Y) , go n p))
