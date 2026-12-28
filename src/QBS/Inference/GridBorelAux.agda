{-# OPTIONS --safe --without-K #-}

-- Borel sets used by the indicators of the grid cells (plan 07, items 87 and 96; used by `Inference/GridMeasurable`):
--   * `le-borel`: {c | every rational of f c is in g c}, that is f c ≤ g c, is Borel for threshold-measurable f and g;
--   * `any-borel`, `all-borel`: finite unions and intersections.
-- Route: the quantifier over rationals is countable (`Meas.all-enum`), and the implication is a union with a
-- complement, by excluded middle.  Finite unions and intersections by induction from `union₂` and `inter₂`.
module QBS.Inference.GridBorelAux where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Base using (tt)
open import Level using (lift)

open import QBS.Borel.Core using (Borel; Pred; compl; union₂; inter₂; resp; ⊤-borel; ⊥-borel)
open import QBS.Borel.Source using (R₁)
open import QBS.Classical using (LEM₀)
open import QBS.Analysis.LowerReals using (Cut; module Cut)
open import QBS.Analysis.Meas using (module Meas)

open Cut using (mem)

module GridBorelAux (lem : LEM₀) where
  open Meas lem using (Meas; all-enum)

  private
    implies-borel : ∀ {U V : Pred} → Borel U → Borel V → Borel (λ c → U c → V c)
    implies-borel {U} {V} bU bV = resp (λ c → to c , from c) (union₂ (compl bU) bV)
      where
        to : ∀ c → (U c → ⊥) ⊎ V c → U c → V c
        to c d u = [ (λ nu → ⊥-elim (nu u)) , (λ v → v) ]′ d
        from : ∀ c → (U c → V c) → (U c → ⊥) ⊎ V c
        from c f = [ (λ u → inj₂ (f u)) , inj₁ ]′ (lem (U c))

  le-borel : ∀ {f g : R₁ → Cut} → Meas f → Meas g → Borel (λ c → ∀ q → mem (f (lift c)) q → mem (g (lift c)) q)
  le-borel {f} {g} mf mg =
    all-enum (λ q c → mem (f (lift c)) q → mem (g (lift c)) q) (λ q → implies-borel (mf q) (mg q))

  any-borel : ∀ n (U : Fin n → Pred) → (∀ i → Borel (U i)) → Borel (λ c → Σ (Fin n) (λ i → U i c))
  any-borel zero U bU = resp (λ c → (λ ()) , (λ { (() , _) })) ⊥-borel
  any-borel (suc n) U bU = resp (λ c → to c , from c)
    (union₂ (bU zero) (any-borel n (λ i → U (suc i)) (λ i → bU (suc i))))
    where
      to : ∀ c → U zero c ⊎ Σ (Fin n) (λ i → U (suc i) c) → Σ (Fin (suc n)) (λ i → U i c)
      to c = [ (λ u → zero , u) , (λ { (i , u) → suc i , u }) ]′
      from : ∀ c → Σ (Fin (suc n)) (λ i → U i c) → U zero c ⊎ Σ (Fin n) (λ i → U (suc i) c)
      from c (zero , u) = inj₁ u
      from c (suc i , u) = inj₂ (i , u)

  all-borel : ∀ n (U : Fin n → Pred) → (∀ i → Borel (U i)) → Borel (λ c → ∀ i → U i c)
  all-borel zero U bU = resp (λ c → (λ _ ()) , (λ _ → tt)) ⊤-borel
  all-borel (suc n) U bU = resp (λ c → to c , from c)
    (inter₂ (bU zero) (all-borel n (λ i → U (suc i)) (λ i → bU (suc i))))
    where
      to : ∀ c → U zero c × (∀ i → U (suc i) c) → ∀ i → U i c
      to c (u , us) zero = u
      to c (u , us) (suc i) = us i
      from : ∀ c → (∀ i → U i c) → U zero c × (∀ i → U (suc i) c)
      from c h = h zero , λ i → h (suc i)
