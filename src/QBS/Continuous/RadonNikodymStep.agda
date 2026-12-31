{-# OPTIONS --safe --without-K #-}

-- The densities of q with respect to p on the cylinders of depth n (`plans/09-bh-weight.md`, item M1).
-- For p, q on Cantor space with p of finite mass and q ≤ p:
--   * `pm u`, `qm u`, the masses of the cylinder of u, and `r u = qm u / pm u`, with `r-le` (≤ 1) and `r-mul`;
--   * `g n`, the step function x ↦ r (first n bits of x);
--   * `g-cyl`: ∫ (cylH u) (g n) dp = qm u when the length of u is at most n;
--   * `cross`: ∫ (g m) (g n) dp = ∫ (g m)² dp for m ≤ n (the martingale property).
-- Route: `r-mul` by cases on pm u ≈ 0 (`Reciprocal`); `g-cyl` by induction on n − |u| with `CantorCyl.cyl-split`;
-- `cross` from `CantorCyl.∫-stepH`.
module QBS.Continuous.RadonNikodymStep where

open import Level using (lower)
open import Function.Bundles using (_⟨$⟩_)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; m≤n⇒∃[o]m+o≡n; ≤-reflexive)
open import Data.List.Base using ([]; _∷ʳ_; length)
open import Data.List.Properties using (length-++)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality as ≡

open import QBS.Core
import QBS.Probes as Probes
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Borel.Cells using (Word; Match)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.Reciprocal using (module Reciprocal)
open import QBS.Continuous.UniquenessCantor using (module UniquenessCantor)
open import QBS.Continuous.CantorCyl using (module CantorCyl; pre; match-unique)

module RadonNikodymStep (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-assoc; *-comm; *-identityʳ;
    zeroˡ; zeroʳ; *-mono; ≤-trans; ≤-antisym; 0-least; distribʳ)
    renaming (≤-reflexive to ≤ᴬ; Carrier to ∣A∣)
  open Bounded A using (Bnd)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open Product (lemOf lem₁) using (cmul)
  open Reciprocal lem₁ using (recip-mul; recip-mul≤1)
  open UniquenessCantor (lemOf lem₁) using (sumW-cong)
  open CantorCyl lem₁ using (cylH; cyl-in; cyl-out; cyl-le; cyl-split; stepH; stepH-pt; ∫-stepH)
  open QBS
  open Hom

  private
    ℛ = Probes.ℛQ S

  module Density (p q : C.Pre (XW ℛ)) (fin : Bnd (∫ᴹ {ℛ} p (constW {ℛ} 1#))) (q≤p : ∀ h → ∫ᴹ {ℛ} q h ≤ ∫ᴹ {ℛ} p h) where

    pm qm r : Word → ∣A∣
    pm u = ∫ᴹ {ℛ} p (cylH u)
    qm u = ∫ᴹ {ℛ} q (cylH u)
    r u = qm u * recC (pm u)

    mass : ∣A∣
    mass = ∫ᴹ {ℛ} p (constW {ℛ} 1#)

    pm-le : ∀ u → pm u ≤ mass
    pm-le u = ∫ᴹ-monoX p {cylH u} {constW {ℛ} 1#} (λ x → ≤-trans (cyl-le u x) (≤ᴬ (cyl-in [] x tt)))

    pm-fin : ∀ u → Bnd (pm u)
    pm-fin u = let n , h = fin in n , ≤-trans (pm-le u) h

    r-le : ∀ u → r u ≤ 1#
    r-le u = ≤-trans (≤ᴬ (*-comm _ _)) (≤-trans (*-mono (recC (pm u)) (q≤p (cylH u)))
      (≤-trans (≤ᴬ (*-comm _ _)) (recip-mul≤1 (pm u))))

    private
      r-mul-by : ∀ u → (pm u ≈ 0#) ⊎ (pm u ≈ 0# → ⊥) → r u * pm u ≈ qm u
      r-mul-by u (inj₁ z) = trans (*-cong refl z) (trans (zeroʳ _)
        (≤-antisym 0-least (≤-trans (q≤p (cylH u)) (≤ᴬ z))))
      r-mul-by u (inj₂ nz) = trans (*-assoc _ _ _) (trans
        (*-cong refl (trans (*-comm _ _) (recip-mul (pm u) nz (pm-fin u)))) (*-identityʳ _))

    r-mul : ∀ u → r u * pm u ≈ qm u
    r-mul u = r-mul-by u (lem₁ (pm u ≈ 0#))

    g : ℕ → Hom S ℛ WQ
    g n = stepH n r

    g-pt : ∀ n x → map (g n) ⟨$⟩ x ≈ r (pre n (lower x))
    g-pt n x = stepH-pt n r x

    g-le : ∀ n x → map (g n) ⟨$⟩ x ≤ 1#
    g-le n x = ≤-trans (≤ᴬ (g-pt n x)) (r-le _)

    private
      -- on the cylinder of a word of length n, g n is constant
      base-pt : ∀ n u → length u ≡.≡ n → ∀ x → (Match u (lower x)) ⊎ (Match u (lower x) → ⊥) →
        (map (cylH u) ⟨$⟩ x) * (map (g n) ⟨$⟩ x) ≈ r u * (map (cylH u) ⟨$⟩ x)
      base-pt n u l x (inj₁ m) = trans (*-comm _ _) (*-cong (trans (g-pt n x)
        (≡.subst (λ v → r v ≈ r u) (match-unique n u (lower x) l m) refl)) refl)
      base-pt n u l x (inj₂ nm) = trans (*-cong (cyl-out u x nm) refl) (trans (zeroˡ _)
        (sym (trans (*-cong refl (cyl-out u x nm)) (zeroʳ _))))

      g-base : ∀ n u → length u ≡.≡ n → ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) (g n)) ≈ qm u
      g-base n u l = trans (∫ᴹ-cong {ℛ} p {mulH {ℛ} (cylH u) (g n)} {mulH {ℛ} (constW {ℛ} (r u)) (cylH u)}
        (λ x → base-pt n u l x (lemOf lem₁ (Match u (lower x))))) (trans (cmul p (r u) (cylH u)) (r-mul u))

      -- both integrals split over the two extensions of u
      split : ∀ (s : C.Pre (XW ℛ)) u (h : Hom S ℛ WQ) → ∫ᴹ {ℛ} s (mulH {ℛ} (cylH u) h)
        ≈ ∫ᴹ {ℛ} s (mulH {ℛ} (cylH (u ∷ʳ true)) h) + ∫ᴹ {ℛ} s (mulH {ℛ} (cylH (u ∷ʳ false)) h)
      split s u h = trans (∫ᴹ-cong {ℛ} s {mulH {ℛ} (cylH u) h} {addX t f}
        (λ x → trans (*-cong (cyl-split u x) refl) (distribʳ _ _ _))) (∫ᴹ-addX {ℛ} s t f)
        where
          t = mulH {ℛ} (cylH (u ∷ʳ true)) h
          f = mulH {ℛ} (cylH (u ∷ʳ false)) h

      qm-split : ∀ u → qm u ≈ qm (u ∷ʳ true) + qm (u ∷ʳ false)
      qm-split u = trans (∫ᴹ-cong {ℛ} q {cylH u} {addX (cylH (u ∷ʳ true)) (cylH (u ∷ʳ false))} (cyl-split u))
        (∫ᴹ-addX {ℛ} q (cylH (u ∷ʳ true)) (cylH (u ∷ʳ false)))

      len-snoc : ∀ (u : Word) b → length (u ∷ʳ b) ≡.≡ suc (length u)
      len-snoc u b = ≡.trans (length-++ u) (≡.trans (+-suc (length u) 0) (≡.cong suc (+-identityʳ _)))

      g-ind : ∀ n d u → length u +ℕ d ≡.≡ n → ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) (g n)) ≈ qm u
      g-ind n zero u e = g-base n u (≡.trans (≡.sym (+-identityʳ _)) e)
      g-ind n (suc d) u e = trans (split p u (g n))
        (trans (+-cong (g-ind n d (u ∷ʳ true) (next true)) (g-ind n d (u ∷ʳ false) (next false))) (sym (qm-split u)))
        where
          next : ∀ b → length (u ∷ʳ b) +ℕ d ≡.≡ n
          next b = ≡.trans (≡.cong (_+ℕ d) (len-snoc u b)) (≡.trans (≡.sym (+-suc (length u) d)) e)

    g-cyl : ∀ n u → length u ≤ℕ n → ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) (g n)) ≈ qm u
    g-cyl n u le = let d , e = m≤n⇒∃[o]m+o≡n le in g-ind n d u e

    cross : ∀ m n → m ≤ℕ n → ∫ᴹ {ℛ} p (mulH {ℛ} (g m) (g n)) ≈ ∫ᴹ {ℛ} p (mulH {ℛ} (g m) (g m))
    cross m n le = trans (∫-stepH p m r (g n)) (trans (sumW-cong m (λ u l → *-cong refl
      (trans (g-cyl n u (ℕ≤ u l le)) (sym (g-cyl m u (≤-reflexive l))))))
      (sym (∫-stepH p m r (g m))))
      where
        ℕ≤ : ∀ (u : Word) → length u ≡.≡ m → m ≤ℕ n → length u ≤ℕ n
        ℕ≤ u l h = ≡.subst (_≤ℕ n) (≡.sym l) h
