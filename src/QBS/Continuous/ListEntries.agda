{-# OPTIONS --safe --without-K #-}

-- Finite sequences from their entries, and their length (plan 08, close; the points of `ListQ`, for use from outside):
--   * `tupleL n x`, the sequence x₀ … x_{n−1} of a family `x : Fin n → ∣ X ∣`, with `prodL-tupleL`, ∏ⱼ h(xⱼ);
--   * `fromList`, the sequence with the entries of a list, with `prodL-fromList` and `lengthL-fromList`;
--   * `lengthL xs` and `entryL xs`, the length and the entries of a sequence: `lengthL-tupleL`, `entryL-tupleL`, and
--     `tupleL-entryL`, every sequence is the tuple of its entries;
--   * `lengthL-cong`, `lengthL-nil`, `lengthL-cons`, `lengthL-++`, `lengthL-mapL`.
-- These are functions on points.  The length as a morphism is `PoissonDist.count`.
-- Route: a point of `ListQ X` is a length and a nested tuple, so most values hold by computation; the others are
-- inductions on the length.
module QBS.Continuous.ListEntries where

open import Level using (lift; lower)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (List; []; _∷_; foldr; length)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality.Core as ≡
open ≡ using (_≡_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.ListQ using (module ListQ)

module ListEntries (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; *-cong)
  open Weights (lemOf lem₁) using (WQ)
  open FinProd lem₁ using (∏ⁿ)
  open ListQ lem₁ using (Pow; ListQ; nilH; consH; mapL; prodL) renaming (_++_ to appL)
  open QBS
  open Hom

  module _ {X : QBS S} where

    private
      infix 4 _≋_
      _≋_ : ∣ ListQ X ∣ → ∣ ListQ X ∣ → Set _
      _≋_ = Setoid._≈_ (Carrier (ListQ X))

    ----------------------------------------------------------------------------
    -- sequences from families and lists

    tupleP : ∀ n → (Fin n → ∣ X ∣) → ∣ Pow X n ∣
    tupleP zero x = tt
    tupleP (suc n) x = x zero , tupleP n (λ i → x (suc i))

    tupleL : ∀ n → (Fin n → ∣ X ∣) → ∣ ListQ X ∣
    tupleL n x = lift n , tupleP n x

    prodL-tupleL : ∀ (h : Hom S X WQ) n (x : Fin n → ∣ X ∣) →
      map (prodL h) ⟨$⟩ tupleL n x ≈ ∏ⁿ n (λ i → map h ⟨$⟩ x i)
    prodL-tupleL h zero x = refl
    prodL-tupleL h (suc n) x = *-cong refl (prodL-tupleL h n (λ i → x (suc i)))

    fromList : List ∣ X ∣ → ∣ ListQ X ∣
    fromList [] = map (nilH {X}) ⟨$⟩ tt
    fromList (x ∷ xs) = map (consH {X}) ⟨$⟩ (x , fromList xs)

    prodL-fromList : ∀ (h : Hom S X WQ) xs →
      map (prodL h) ⟨$⟩ fromList xs ≈ foldr (λ x a → (map h ⟨$⟩ x) * a) 1# xs
    prodL-fromList h [] = refl
    prodL-fromList h (x ∷ xs) = *-cong refl (prodL-fromList h xs)

    ----------------------------------------------------------------------------
    -- length and entries

    lengthL : ∣ ListQ X ∣ → ℕ
    lengthL xs = lower (proj₁ xs)

    private
      entryP : ∀ n → ∣ Pow X n ∣ → Fin n → ∣ X ∣
      entryP (suc n) (x , p) zero = x
      entryP (suc n) (x , p) (suc i) = entryP n p i

    entryL : (xs : ∣ ListQ X ∣) → Fin (lengthL xs) → ∣ X ∣
    entryL (n , p) = entryP (lower n) p

    lengthL-cong : ∀ {xs ys} → xs ≋ ys → lengthL xs ≡ lengthL ys
    lengthL-cong e = ≡.cong lower (proj₁ e)

    lengthL-tupleL : ∀ n x → lengthL (tupleL n x) ≡ n
    lengthL-tupleL n x = ≡.refl

    entryL-tupleL : ∀ n x i → entryL (tupleL n x) i ≡ x i
    entryL-tupleL (suc n) x zero = ≡.refl
    entryL-tupleL (suc n) x (suc i) = entryL-tupleL n (λ j → x (suc j)) i

    tupleL-entryL : ∀ xs → tupleL (lengthL xs) (entryL xs) ≋ xs
    tupleL-entryL (n , p) = go (lower n) p
      where
        go : ∀ n (p : ∣ Pow X n ∣) → tupleL n (entryP n p) ≋ (lift n , p)
        go zero p = Setoid.refl (Carrier (ListQ X))
        go (suc n) (x , p) = Func.cong (map (consH {X})) (Setoid.refl (Carrier X) , go n p)

    lengthL-nil : ∀ u → lengthL (map (nilH {X}) ⟨$⟩ u) ≡ 0
    lengthL-nil u = ≡.refl

    lengthL-cons : ∀ x xs → lengthL (map (consH {X}) ⟨$⟩ (x , xs)) ≡ suc (lengthL xs)
    lengthL-cons x xs = ≡.refl

    lengthL-++ : ∀ xs ys → lengthL (map (appL {X}) ⟨$⟩ (xs , ys)) ≡ lengthL xs + lengthL ys
    lengthL-++ (n , p) ys = go (lower n) p
      where
        go : ∀ n (p : ∣ Pow X n ∣) → lengthL (map (appL {X}) ⟨$⟩ ((lift n , p) , ys)) ≡ n + lengthL ys
        go zero p = ≡.refl
        go (suc n) (x , p) = ≡.cong suc (go n p)

    lengthL-fromList : ∀ xs → lengthL (fromList xs) ≡ length xs
    lengthL-fromList [] = ≡.refl
    lengthL-fromList (x ∷ xs) = ≡.cong suc (lengthL-fromList xs)

  lengthL-mapL : ∀ {X Y : QBS S} (h : Hom S X Y) xs → lengthL {Y} (map (mapL h) ⟨$⟩ xs) ≡ lengthL {X} xs
  lengthL-mapL h xs = ≡.refl
