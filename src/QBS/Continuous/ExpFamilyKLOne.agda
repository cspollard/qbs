{-# OPTIONS --safe --without-K #-}

-- KL divergences in an exponential family with one statistic and A(η) = η²/2 + z (for `Continuous/ExpFamilyGaussKL`).
-- `Half.One.KL-one`: the divergence is (η₂ − η₁)²/2 (`half-square`), over a variable base measure and statistic.
-- H is a half.  It is a parameter, so that no module of the Gaussian family is needed here.
module QBS.Continuous.ExpFamilyKLOne where

open import Data.Fin.Base using (zero)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpFamilyKLOneAlg using (module ExpFamilyKLOneAlg)
import QBS.Continuous.ExpFamilyGaussAlg as GaussAlg

module ExpFamilyKLOne (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _*_; 1#) renaming (Carrier to ∣A∣)
  open Bounded A using (Sg; _≃_; _+S_; _*S_; 1S)
  open Sg
  open SFinite lem using (module C; XW)
  open C using (Pre)
  open SignedTest lem₁ using (SgT; FinTs)
  open SignedLog lem₁ using (PosQ)
  open SignedInf lem₁ using (ι∞; _≃∞_)
  open SignedExpect lem₁ using (Int; Ex)
  open KLDiv lem₁ using (KLInt; KL)
  open ExpFamily lem₁ using (partition; probPre; logPartition)
  open ExpFamilyKL lem₁ using (module Members)
  open QBS
  open Hom

  module Half (H : Sg) (H+H : H +S H ≃ 1S) where
    open ExpFamilyKLOneAlg.Half lem₁ H H+H using (half-square; one-alg)

    -- `ExpFamilyKL.Members.KL-expFam` for one statistic whose family has A(η) = η²/2 + z and E_{η₁} = η₁.  It is done
    -- over a variable base and statistic: at `gaussBase` and `idF`, comparing the signed values that come out of
    -- `ExpFamilyKL` with ones written here does not finish
    module One {X : QBS S} (h : Pre (XW X)) (T : SgT X) (fin : FinTs {X} {1} (λ _ → T)) (η₁ η₂ : Sg) (n₁ n₂ : Cut)
      (hn₁ : partition h 1 (λ _ → η₁) (λ _ → T) * n₁ ≈ 1#) (hn₂ : partition h 1 (λ _ → η₂) (λ _ → T) * n₂ ≈ 1#)
      (pz₁ : PosQ (partition h 1 (λ _ → η₁) (λ _ → T))) (bz₁ : BndQ (partition h 1 (λ _ → η₁) (λ _ → T)))
      (pz₂ : PosQ (partition h 1 (λ _ → η₂) (λ _ → T))) (bz₂ : BndQ (partition h 1 (λ _ → η₂) (λ _ → T))) where

      module F = Members {X} h 1 (λ _ → T) fin (λ _ → η₁) (λ _ → η₂) n₁ n₂ hn₁ hn₂ pz₁ bz₁ pz₂ bz₂

      -- `int`, `mean` are stated for the family as written, not for the copy `F.P₁`
      KL-one : (int : Int {X} (probPre h 1 (λ _ → η₁) (λ _ → T) n₁ hn₁) T) →
        Ex {X} (probPre h 1 (λ _ → η₁) (λ _ → T) n₁ hn₁) T int ≃ η₁ → (z : Sg) →
        logPartition h 1 (λ _ → η₁) (λ _ → T) pz₁ bz₁ ≃ (H *S (η₁ *S η₁)) +S z →
        logPartition h 1 (λ _ → η₂) (λ _ → T) pz₂ bz₂ ≃ (H *S (η₂ *S η₂)) +S z →
        (i : KLInt {X} F.P₂ F.density) → KL {X} F.P₂ F.density i ≃∞ ι∞ (half-square η₁ η₂)
      KL-one int mean z e₁ e₂ = F.KL-value (λ _ → int) (half-square η₁ η₂)
        (one-alg η₁ η₂ z F.A₁ F.A₂ (F.ET (λ _ → int) zero) e₁ e₂ mean)
