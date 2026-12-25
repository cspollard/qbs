{-# OPTIONS --safe --without-K #-}

-- Maximum and minimum of signed values over the lower reals: with x <S y = ¬ y ≤S x they make a pseudo-ordered lattice.
--   * `maxS`, `minS`, with `maxS-cong`, `minS-cong`;
--   * `x≤maxS` : ¬ maxS x y <S x, `y≤maxS`, `maxS-<-split` : z <S maxS x y → z <S x ⊎ z <S y;
--   * `minS≤x` : ¬ x <S minS x y, `minS≤y`, `minS-<-split` : minS x y <S z → x <S z ⊎ y <S z;
--   * also `maxS-lub` and `minS-glb` for `≤S`.
-- Route: `Analysis/StrictFromTotal` at the total order of `SignedOrderTotal`.  Plan 07, item 81.
module QBS.Continuous.SignedLattice where

open import Data.Sum.Base using (_⊎_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Algebra.Definitions using (Congruent₂)

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
import QBS.Analysis.StrictFromTotal as StrictFromTotal

module SignedLattice (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open Bounded A using (Sg; _≃_)
  open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-isTotalOrder; _≤S?_)

  private
    module L = StrictFromTotal ≤S-isTotalOrder _≤S?_

  maxS minS : Sg → Sg → Sg
  maxS = L.max
  minS = L.min

  maxS-cong : Congruent₂ _≃_ maxS
  maxS-cong = L.max-cong

  minS-cong : Congruent₂ _≃_ minS
  minS-cong = L.min-cong

  x≤maxS : ∀ x y → ¬ (maxS x y) <S x
  x≤maxS x y = L.≤⇒≯ (L.x≤max x y)

  y≤maxS : ∀ x y → ¬ (maxS x y) <S y
  y≤maxS x y = L.≤⇒≯ (L.y≤max x y)

  maxS-<-split : ∀ {x y z} → z <S (maxS x y) → z <S x ⊎ z <S y
  maxS-<-split = L.max-<-split

  minS≤x : ∀ x y → ¬ x <S (minS x y)
  minS≤x x y = L.≤⇒≯ (L.min≤x x y)

  minS≤y : ∀ x y → ¬ y <S (minS x y)
  minS≤y x y = L.≤⇒≯ (L.min≤y x y)

  minS-<-split : ∀ {x y z} → (minS x y) <S z → x <S z ⊎ y <S z
  minS-<-split = L.min-<-split

  maxS-lub : ∀ {x y z} → x ≤S z → y ≤S z → maxS x y ≤S z
  maxS-lub = L.max-lub

  minS-glb : ∀ {x y z} → z ≤S x → z ≤S y → z ≤S minS x y
  minS-glb = L.min-glb
