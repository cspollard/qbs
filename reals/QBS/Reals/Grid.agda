{-# OPTIONS --safe --without-K #-}

-- KL bounds for the heads of the grid embeddings (plan 07, items 87 and 96): KL ≤ (N L h)² after N data.
--   * `HeadKL s fin k ε`: an embedding with k outputs and weights, `Separated` with error ε, whose head exists and gives
--     a posterior within KL ≤ (N ε)² of the true one, for every N, data and prior with evidence in (0, ∞);
--   * `head-kl`: `SeparatedWith s fin k ε` gives `HeadKL s fin k ε`;
--   * `grid-posterior-sq : GridPosteriorSq s fin`: k = (1 + m)ᵈ and ε = L h, for d the number of coordinates of Θ;
--   * `histogram-posterior-sq : HistogramPosteriorSq`: the same, for d the number of coordinates of the data, with the
--     histogram as the pool.
-- This module is outside `src/`, so that `qbs` itself does not need `agda-reals`.
-- Route: `EmbeddingSize.head-exists` and `separated-posterior-sq`, applied to `Grid.grid-separated` and
-- `Grid.grid-histogram`.
module QBS.Reals.Grid where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to 0ℓ)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSize using (module EmbeddingSize)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.Grid using (module Grid)
open import QBS.Inference.GridStatements using (module GridStatements)
open import QBS.Reals.EmbeddingSize using (module EmbeddingSizeReals)

module GridReals (lem₁ : LEM₁) where
  private A = Lebesgue.A (lemOf lem₁)
  open Bounded A using (Sg; _*S_; signedRing)
  open SgLinAlg signedRing using (Vec)
  open ExpFamAlg signedRing using (sumV; scaleA)
  open SFinite (lemOf lem₁) using (module C; XW)
  open C using (Pre)
  open SignedTest lem₁ using (SgT; FinT; FinTs)
  open SignedLog lem₁ using (PosQ)
  open EmbeddingSize lem₁ using (head-exists)
  open EmbeddingSizeStatements lem₁
  open EmbeddingSizeReals lem₁ using (separated-posterior-sq)
  open Grid lem₁ using (grid-separated; grid-histogram)
  open GridStatements lem₁
  open QBS

  module _ {δ : Level} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

    -- the posterior from the head at the pool of T is within KL ≤ (N ε)² of the true one
    HeadWithin : ∀ {k} (w : Fin k → SgT Θ) (a : SgT Θ) → FinTs w → FinT a → (D → Vec k) → Sg → Set (δ ⊔ lsuc 0ℓ)
    HeadWithin w a fw fa T ε = ∀ {N} (xs : Fin N → D) g fg →
      IsHead s fin w a fw fa N (sumV (λ i → T (xs i))) g fg → ∀ (μ : Pre (XW Θ)) →
      PosQ (mass μ (loglik s fin xs)) → BndQ (mass μ (loglik s fin xs)) →
      KLWithin μ (loglik s fin xs) g (scaleA N ε *S scaleA N ε)

    HeadKL : ℕ → Sg → Set (δ ⊔ lsuc 0ℓ)
    HeadKL k ε = Σ (D → Vec k) (λ T → Σ (Fin k → SgT Θ) (λ w → Σ (FinTs w) (λ fw → Σ (SgT Θ) (λ a → Σ (FinT a) (λ fa →
      Separated s fin w a fw fa T (λ _ → Bounded.0S A) ε × HeadExists s fin w a fw fa × HeadWithin w a fw fa T ε)))))

    head-kl : ∀ {k ε} → SeparatedWith s fin k ε → HeadKL k ε
    head-kl {k} {ε} (T , w , fw , a , fa , sep) = T , w , fw , a , fa , sep , head-exists s fin w a fw fa ,
      λ {N} → separated-posterior-sq s fin w a fw fa T (λ _ → Bounded.0S A) ε sep {N}

    -- k = (1 + m)ᵈ, d the dimension of the parameters
    GridPosteriorSq : Set (δ ⊔ lsuc 0ℓ)
    GridPosteriorSq = ∣ Θ ∣ → ∀ {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) →
      ∀ L → LipschitzΘ s fin (coords {Θ} cᵗ fc) L → ∀ m h → Mesh m h → HeadKL (suc m ^ d) (L *S h)

    grid-posterior-sq : GridPosteriorSq
    grid-posterior-sq θ₀ cᵗ fc cube L lip m h mesh = head-kl (grid-separated s fin θ₀ cᵗ fc cube L lip m h mesh)

  -- k = (1 + m)ᵈ, d the dimension of the data
  HistogramPosteriorSq : Set (lsuc (lsuc 0ℓ))
  HistogramPosteriorSq = ∀ {Θ : QBS S} {D : Set₁} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) → D →
    ∀ {d} (c : D → Vec d) → InCube c → ∀ L → LipschitzD {Θ = Θ} s fin c L → ∀ m h → Mesh m h →
    HeadKL {Θ = Θ} s fin (suc m ^ d) (L *S h)

  histogram-posterior-sq : HistogramPosteriorSq
  histogram-posterior-sq s fin x₀ c cube L lip m h mesh = head-kl s fin (grid-histogram s fin x₀ c cube L lip m h mesh)
