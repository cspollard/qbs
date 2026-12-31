{-# OPTIONS --safe --without-K #-}

-- Two measures of finite mass on Cantor space that agree on every cylinder are equal (`plans/09-bh-weight.md`, M1).
--   * `uniq-cyl`: if ∫ cylH u dμ = ∫ cylH u dν for every word u and μ has finite mass, then μ ≈ ν.
-- Route: the cells and blocks of `UniquenessCantor.uniqR` are cylinders (`cell-match`); the all-true point has the
-- same mass in both because the total is its mass plus the blocks' (`∫ᴹ-split`), and the blocks can be cancelled.
module QBS.Continuous.CantorUnique where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_; _++_; replicate)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)

open import QBS.Core
import QBS.Probes as Probes
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Borel.Cells using (Word; Match; Cell; dropC; borelCell; borelBlk; borelTop)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Indicators using (module Indicators)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.InfAlg using (module InfAlg)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.CantorCyl using (module CantorCyl)
open import QBS.Continuous.UniquenessCantor using (module UniquenessCantor)

-- the cell of the k-th block and the word w is the cylinder of trueᵏ false w
cellWord : ℕ → Word → Word
cellWord k w = replicate k true ++ false ∷ w

cell-match : ∀ k w x → Cell k w x → Match (cellWord k w) x
cell-match zero w x ((_ , e) , m) = e , m
cell-match (suc k) w x (((e₀ , o) , e) , m) = e₀ , cell-match k w (dropC 1 x) ((o , e) , m)

match-cell : ∀ k w x → Match (cellWord k w) x → Cell k w x
match-cell zero w x (e , m) = (tt , e) , m
match-cell (suc k) w x (e₀ , m) = let (o , e) , m′ = match-cell k w (dropC 1 x) m in ((e₀ , o) , e) , m′

module CantorUnique (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _+_; 1#; refl; sym; trans; +-cong; +-comm; ≤-trans; ≤-reflexive; ≤-+ʳ)
  open Series A using (∑ᶠ; ∑ᶠ-cong)
  open Bounded A using (Bnd)
  open Indicators A (lemOf lem₁) using (χ-cong)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
  open InfAlg lem₁ using (cancel-bnd)
  open UniquenessCantor (lemOf lem₁) using (χR; onTop; onBlk; ∫ᴹ-split; uniqR)
  open CantorCyl lem₁ using (cylH; cyl-in; cyl-le)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open Hom

  private
    ℛ = Probes.ℛQ S
    one = constW {ℛ} 1#

  module _ (μ ν : C.Pre (XW ℛ)) (agree : ∀ u → ∫ᴹ {ℛ} μ (cylH u) ≈ ∫ᴹ {ℛ} ν (cylH u))
    (fin : Bnd (∫ᴹ {ℛ} μ (cylH []))) where

    private
      cell≈ : ∀ (p : C.Pre (XW ℛ)) k w → ∫ᴹ {ℛ} p (χR (borelCell k w)) ≈ ∫ᴹ {ℛ} p (cylH (cellWord k w))
      cell≈ p k w = ∫ᴹ-cong {ℛ} p {χR (borelCell k w)} {cylH (cellWord k w)}
        (λ x → χ-cong (λ y → cell-match k w y , match-cell k w y) x)

      blk≈ : ∀ (p : C.Pre (XW ℛ)) k → ∫ᴹ {ℛ} p (χR (borelBlk k)) ≈ ∫ᴹ {ℛ} p (cylH (cellWord k []))
      blk≈ p k = ∫ᴹ-cong {ℛ} p {χR (borelBlk k)} {cylH (cellWord k [])}
        (λ x → χ-cong (λ y → (λ b → cell-match k [] y (b , tt)) , (λ m → proj₁ (match-cell k [] y m))) x)

      agreeCell : ∀ k w → ∫ᴹ {ℛ} μ (χR (borelCell k w)) ≈ ∫ᴹ {ℛ} ν (χR (borelCell k w))
      agreeCell k w = trans (cell≈ μ k w) (trans (agree (cellWord k w)) (sym (cell≈ ν k w)))

      agreeBlk : ∀ k → ∫ᴹ {ℛ} μ (χR (borelBlk k)) ≈ ∫ᴹ {ℛ} ν (χR (borelBlk k))
      agreeBlk k = trans (blk≈ μ k) (trans (agree (cellWord k [])) (sym (blk≈ ν k)))

      -- the total mass is the mass of the all-true point plus the blocks'
      total : ∀ (p : C.Pre (XW ℛ)) →
        ∫ᴹ {ℛ} p (cylH []) ≈ ∫ᴹ {ℛ} p (χR borelTop) + ∑ᶠ (λ k → ∫ᴹ {ℛ} p (χR (borelBlk k)))
      total p = trans (∫ᴹ-cong {ℛ} p {cylH []} {one} (λ x → χ-in1 x)) (trans (∫ᴹ-split p one)
        (+-cong (∫ᴹ-cong {ℛ} p {onTop one} {χR borelTop} (λ x → *1 _))
          (∑ᶠ-cong (λ k → ∫ᴹ-cong {ℛ} p {onBlk k one} {χR (borelBlk k)} (λ x → *1 _)))))
        where
          open OmegaSemiring A using () renaming (*-identityʳ to *1)
          χ-in1 : ∀ x → map (cylH []) ⟨$⟩ x ≈ 1#
          χ-in1 x = cyl-in [] x tt

      blocks : ∑ᶠ (λ k → ∫ᴹ {ℛ} μ (χR (borelBlk k))) ≈ ∑ᶠ (λ k → ∫ᴹ {ℛ} ν (χR (borelBlk k)))
      blocks = ∑ᶠ-cong agreeBlk

      finBlocks : Bnd (∑ᶠ (λ k → ∫ᴹ {ℛ} μ (χR (borelBlk k))))
      finBlocks = proj₁ fin , ≤-trans (≤-trans ≤-+ʳ (≤-reflexive (trans (+-comm _ _) (sym (total μ))))) (proj₂ fin)

      finBlk : ∀ k → Bnd (∫ᴹ {ℛ} μ (χR (borelBlk k)))
      finBlk k = proj₁ fin , ≤-trans (≤-trans (≤-reflexive (blk≈ μ k)) (∫ᴹ-monoX μ
        {cylH (cellWord k [])} {cylH []} (λ x → cyl-le (cellWord k []) x))) (proj₂ fin)

      agreeTop : ∫ᴹ {ℛ} μ (χR borelTop) ≈ ∫ᴹ {ℛ} ν (χR borelTop)
      agreeTop = cancel-bnd finBlocks (trans (+-comm _ _) (trans (sym (total μ))
        (trans (agree []) (trans (total ν) (trans (+-comm _ _) (+-cong (sym blocks) refl))))))

    uniq-cyl : _≈ᴹ_ {ℛ} μ ν
    uniq-cyl = uniqR μ ν agreeCell finBlk agreeTop
