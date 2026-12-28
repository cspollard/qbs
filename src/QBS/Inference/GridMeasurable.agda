{-# OPTIONS --safe --without-K #-}

-- The grid cells on a space, for measurable coordinates, with measurable indicators (plan 07, items 87 and 96; the
-- statements are in `Inference/GridStatements`):
--   * `idx-borel`: the points where `GridCells.idx` of a measurable value is k form a Borel set;
--   * `grid-measurable : GridMeasurable`: the cells of `GridCells.gridCell`, with `Fine` and `Indicators`.
-- Route: by induction on the number of steps, the set where idx is k is made of the sets {(n + 1) h ≤ value}, which are
-- `GridBorelAux.le-borel` applied to the two cross-added sums.  Cell j is the set where every coordinate i has index
-- `finToFun j i`; its indicator is the truth value (`Intervals.tv`) of that predicate.
module QBS.Inference.GridMeasurable where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; fromℕ; inject₁; funToFin; finToFun; combine)
open import Data.Fin.Properties using (finToFun-funToFin; funToFin-finToFin)
open import Data.Nat.Base using (ℕ; zero; suc; _^_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Level using (lift)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import QBS.Core
open import QBS.Borel.Core using (Borel; Pred; compl; union₂; inter₂; resp)
open import QBS.Borel.Source using (R₁)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LevelSets using (module LevelSets)
open import QBS.Analysis.LowerReals using (module Cut; mk⊑; module _⊑_)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Intervals using (module Intervals)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.GridBorelAux using (module GridBorelAux)
open import QBS.Inference.GridCells using (module GridCells)
open import QBS.Inference.GridStatements using (module GridStatements)

module GridMeasurable (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_+_; 0#; 1#; refl; sym; +-cong)
  open Bounded A using (Sg; _≃_; mk≃; finite; signedRing)
  open SubSemiring finite using (Is-0; Is-1)
  open Sg
  open _⊑_ using (ap)
  open Cut using (mem)
  open SgLinAlg signedRing using (Vec)
  open ExpFamAlg signedRing using (scaleA)
  open SignedOrderTotal lem₁ using (_≤S_; _≤S?_; ≤S-intro; ≤S-cancel)
  open Weights lem using (WQ; constW)
  open SignedTest lem₁ using (SgT; FinT; FinTs; posT; negT; at⁺; at⁻; fromW)
  open ExpWeight lem₁ using (atSg)
  open FatouAux lem₁ using (addX)
  open Meas lem using (Meas)
  open LevelSets lem using (borel-prop; LS-ind)
  open Intervals lem using (tv; tv-in; tv-out; tv-cong)
  open GridBorelAux lem using (le-borel; any-borel; all-borel)
  open GridCells lem₁ using (idx; step; idx-cong; gridCell; fine-gridCell)
  open GridStatements lem₁
  open QBS
  open Hom

  private
    -- the two cases of one step of `idx`, with G the Borel form of the decided proposition P
    Case : ∀ {n} → Set → Fin (suc n) → Fin (suc (suc n)) → Set
    Case {n} G k₀ k = (G × fromℕ (suc n) ≡ k) ⊎ ((G → ⊥) × inject₁ k₀ ≡ k)

    module _ (h t : Sg) {n} {P : Set₁} {G : Set} (to : P → G) (from : G → P) where

      step-case : (d : Dec P) (k₀ : Fin (suc n)) → ∀ k → step h t d k₀ ≡ k → Case G k₀ k
      step-case (yes p) k₀ k e = inj₁ (to p , e)
      step-case (no np) k₀ k e = inj₂ ((λ g → np (from g)) , e)

      case-step : (d : Dec P) (k₀ : Fin (suc n)) → ∀ k → Case G k₀ k → step h t d k₀ ≡ k
      case-step (yes p) k₀ k (inj₁ (_ , e)) = e
      case-step (yes p) k₀ k (inj₂ (ng , _)) = ⊥-elim (ng (to p))
      case-step (no np) k₀ k (inj₁ (g , _)) = ⊥-elim (np (from g))
      case-step (no np) k₀ k (inj₂ (_ , e)) = e

  -- the points where the index of a measurable value is k
  module _ {Θ : QBS S} (f : SgT Θ) (ff : FinT f) {α} (rnd : Random Θ α) (h : Sg) where

    private
      val : R₁ → Sg
      val r = atSg f ff (α ⟨$⟩ r)

      G : ℕ → Pred
      G n c = ∀ q → mem (pos (scaleA n h) + at⁻ f (α ⟨$⟩ lift c)) q → mem (at⁺ f (α ⟨$⟩ lift c) + neg (scaleA n h)) q

      G-borel : ∀ n → Borel (G n)
      G-borel n = le-borel (map-random (addX (constW {Θ} (pos (scaleA n h))) (negT f)) {α} rnd)
        (map-random (addX (posT f) (constW {Θ} (neg (scaleA n h)))) {α} rnd)

      to-G : ∀ n c → scaleA n h ≤S val (lift c) → G n c
      to-G n c le = ap (≤S-cancel le)

      from-G : ∀ n c → G n c → scaleA n h ≤S val (lift c)
      from-G n c g = ≤S-intro (mk⊑ g)

    idx-borel : ∀ n k → Borel (λ c → idx h (val (lift c)) n ≡ k)
    idx-borel zero k = resp {λ _ → zero ≡ k} (λ c → (λ e → e) , (λ e → e)) (borel-prop (zero ≡ k))
    idx-borel (suc n) k = resp
      (λ c → case-step h (val (lift c)) (to-G (suc n) c) (from-G (suc n) c) (scaleA (suc n) h ≤S? val (lift c))
               (idx h (val (lift c)) n) k ,
             step-case h (val (lift c)) (to-G (suc n) c) (from-G (suc n) c) (scaleA (suc n) h ≤S? val (lift c))
               (idx h (val (lift c)) n) k)
      (union₂ (inter₂ (G-borel (suc n)) (borel-prop (fromℕ (suc n) ≡ k)))
        (inter₂ (compl (G-borel (suc n))) lower-borel))
      where
        Low : Pred
        Low c = Σ (Fin (suc n)) (λ j → idx h (val (lift c)) n ≡ j × inject₁ j ≡ k)
        lower-borel : Borel (λ c → inject₁ (idx h (val (lift c)) n) ≡ k)
        lower-borel = resp {Low} (λ c → (λ { (j , e , e′) → ≡.trans (≡.cong inject₁ e) e′ }) , (λ e → _ , ≡.refl , e))
          (any-borel (suc n) _ (λ j → inter₂ (idx-borel n j) (borel-prop (inject₁ j ≡ k))))

  ----------------------------------------------------------------------------
  -- the cells and their indicators

  private
    funToFin-cong : ∀ d {m} {f g : Fin d → Fin m} → (∀ i → f i ≡ g i) → funToFin f ≡ funToFin g
    funToFin-cong zero e = ≡.refl
    funToFin-cong (suc d) e = ≡.cong₂ combine (e zero) (funToFin-cong d (λ i → e (suc i)))

  module _ {Θ : QBS S} {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) (m : ℕ) (h : Sg) where

    private
      c : ∣ Θ ∣ → Vec d
      c = coords {Θ} cᵗ fc

      cell : ∣ Θ ∣ → Fin (suc m ^ d)
      cell = gridCell c m h

      In : Fin (suc m ^ d) → ∣ Θ ∣ → Set
      In j θ = ∀ i → idx h (c θ i) m ≡ finToFun j i

      c-cong : ∀ {θ θ′} → Setoid._≈_ (Carrier Θ) θ θ′ → ∀ i → c θ i ≃ c θ′ i
      c-cong e i = mk≃ 0# Is-0 (+-cong (+-cong (Func.cong (map (posT (cᵗ i))) e)
        (sym (Func.cong (map (negT (cᵗ i))) e))) refl)

      In-cong : ∀ j {θ θ′} → Setoid._≈_ (Carrier Θ) θ θ′ → In j θ → In j θ′
      In-cong j e p i = ≡.trans (≡.sym (idx-cong h (c-cong e i) m)) (p i)

      χ : Fin (suc m ^ d) → Hom S Θ WQ
      χ j = record
        { map = record { to = λ θ → tv (In j θ)
                       ; cong = λ e → tv-cong (In-cong j e) (In-cong j (Setoid.sym (Carrier Θ) e)) }
        ; map-random = λ {α} rnd → LS-ind {λ x → In j (α ⟨$⟩ lift x)} {λ r → tv (In j (α ⟨$⟩ r))} 1#
            (all-borel d _ (λ i → idx-borel (cᵗ i) (fc i) {α} rnd h m (finToFun j i)))
            (λ x p → tv-in p) (λ x np → tv-out np) }

      cell-in : ∀ θ → In (cell θ) θ
      cell-in θ i = ≡.sym (finToFun-funToFin (λ i → idx h (c θ i) m) i)

      in-cell : ∀ j θ → In j θ → j ≡ cell θ
      in-cell j θ p = ≡.trans (≡.sym (funToFin-finToFin {d} {suc m} j)) (funToFin-cong d (λ i → ≡.sym (p i)))

    indicator : Fin (suc m ^ d) → SgT Θ
    indicator j = fromW (χ j)

    FinT-indicator : FinTs indicator
    FinT-indicator j θ = bnd (lem (In j θ)) , Is-0
      where
        bnd : In j θ ⊎ ¬ In j θ → Bounded.Bnd A (tv (In j θ))
        bnd (inj₁ p) = SubSemiring.Is-resp finite (sym (tv-in p)) Is-1
        bnd (inj₂ np) = SubSemiring.Is-resp finite (sym (tv-out np)) Is-0

    indicators : Indicators {Θ} cell indicator FinT-indicator
    indicators θ = mk≃ 0# Is-0 (+-cong (+-cong (tv-in (cell-in θ)) refl) refl) ,
      λ i ne → mk≃ 0# Is-0 (+-cong (+-cong (tv-out (λ p → ne (in-cell i θ p))) refl) refl)

  grid-measurable : GridMeasurable
  grid-measurable {Θ} cᵗ fc cube m h mesh = gridCell (coords {Θ} cᵗ fc) m h ,
    fine-gridCell (coords {Θ} cᵗ fc) cube m h mesh ,
    indicator cᵗ fc m h , FinT-indicator cᵗ fc m h , indicators cᵗ fc m h
