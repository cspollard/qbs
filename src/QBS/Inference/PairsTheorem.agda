{-# OPTIONS --safe --without-K #-}

-- An embedder of which the sufficient statistic is an affine function is sufficient at every sample size (plan 07, item 65).
-- Let t* : D → Vec k be the statistic of an exponential family with conjugate priors (`ExpFamilyPost.Posteriors`), and
-- t_ω : D → Vec m an embedder of the same data points, for example a trained network.  Suppose
--     t*(x) ≈ M t_ω(x) + b   at every x,
-- for a k × m matrix M and a vector b of signed values.  Then two data sets of the same size N with equal pooled
-- embeddings Σᵢ t_ω(xᵢ) have equal posteriors, for every N and every conjugate prior:
--   * `sum-sufficient`: they have equal Σᵢ t*(xᵢ);
--   * `embedder-sufficient`: their posteriors agree (≈ᴹ), the likelihood being the product over the data (`likData`);
--   * `embedder-sufficient-norm`: so do the normalised posteriors, for any normalisers of the two sides;
--   * `test-embedder-sufficient`, `test-embedder-sufficient-norm`: the same for data in a quasi-Borel space X, with t*
--     and t_ω given by finite signed tests (`ExpFamilyPost.statAt`).
-- The affine relation is a HYPOTHESIS.  This is the statistical half of the PAIRS theorem.  The other half, that an
-- embedder sufficient on sets of size 2 satisfies it (items 63 and 64), and the whole theorem are proved in the library
-- `agda-nn` (`Stats.Pairs.Theorem`).  The converse (sufficiency gives equal sums) is not claimed; what equal posteriors
-- under every prior do give is in `Inference/PosteriorContrast`.
-- Route: `PairsTheoremAlg.sumV-affine-cong` over the ring of signed values gives equal sums of t*, the sizes being equal;
-- then `ExpFamilyPost.posterior-data-sufficient`, and `ExpFamilyPostAux.norm-cong` for the normalised form.
module QBS.Inference.PairsTheorem where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Inference.PairsTheoremAlg using (module PairsTheoremAlg)

module PairsTheorem (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _*_; 1#)
  open Bounded A using (signedRing; ≃-trans; ≃-sym)
  open SgLinAlg signedRing using (Vec; Mat; _≈V_)
  open ExpFamAlg signedRing using (Param; sumV; sumV-cong)
  open PairsTheoremAlg signedRing using (affine; sumV-affine-cong)
  open SignedTest lem₁ using (SgT; FinT; FinTs)
  open SFinite lem using (module C; XW; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (reweightPre)
  open SFiniteNorm lem using (normPre; massP)
  open SFiniteIncl lem using (ιPre)
  open ExpFamilyPost lem₁ using (statAt; module Posteriors)
  open ExpFamilyPostAux lem₁ using (norm-cong)

  -- t* is M t_ω + b at every data point
  Affine : ∀ {d} {D : Set d} {k m : ℕ} → (D → Vec k) → (D → Vec m) → Mat k m → Vec k → Set _
  Affine t* tω M b = ∀ x → t* x ≈V affine M b (tω x)

  sum-sufficient : ∀ {d} {D : Set d} {k m N : ℕ} (t* : D → Vec k) (tω : D → Vec m) (M : Mat k m) (b : Vec k) →
    Affine t* tω M b → (xs ys : Fin N → D) →
    sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) → sumV (λ i → t* (xs i)) ≈V sumV (λ i → t* (ys i))
  sum-sufficient t* tω M b aff xs ys h j = ≃-trans (sumV-cong (λ i → aff (xs i)) j)
    (≃-trans (sumV-affine-cong M b (λ i → tω (xs i)) (λ i → tω (ys i)) h j)
      (≃-sym (sumV-cong (λ i → aff (ys i)) j)))

  module _
      {Θ : QBS S}
      (μ_Θ : Pre (XW Θ))
      {k : ℕ}
      (η : Fin k → SgT Θ)
      (A-stat : SgT Θ)
      (finη : FinTs η)
      (finA : FinT A-stat) where

    open Posteriors {Θ} μ_Θ η A-stat finη finA using (priorPre; likData; posterior-data-sufficient)

    -- the posterior of the data t₁, …, t_N (values of the statistic) under the conjugate prior p, not normalised
    posterior : ∀ {N} → Param k → (Fin N → Vec k) → Pre (XW Θ)
    posterior p t = reweightPre (likData t) (priorPre p)

    module _ {d} {D : Set d} {m : ℕ} (t* : D → Vec k) (tω : D → Vec m) (M : Mat k m) (b : Vec k)
        (aff : Affine t* tω M b) where

      embedder-sufficient : ∀ {N} (p : Param k) (xs ys : Fin N → D) →
        sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
        _≈ᴹ_ {Θ} (posterior p (λ i → t* (xs i))) (posterior p (λ i → t* (ys i)))
      embedder-sufficient p xs ys h = posterior-data-sufficient p (λ i → t* (xs i)) (λ i → t* (ys i))
        (sum-sufficient t* tω M b aff xs ys h)

      embedder-sufficient-norm : ∀ {N} (p : Param k) (xs ys : Fin N → D) (n n′ : Cut) →
        sumV (λ i → tω (xs i)) ≈V sumV (λ i → tω (ys i)) →
        (hn : massP (posterior p (λ i → t* (xs i))) * n ≈ 1#)
        (hn′ : massP (posterior p (λ i → t* (ys i))) * n′ ≈ 1#) →
        _≈ᴹ_ {Θ} (ιPre (normPre (posterior p (λ i → t* (xs i))) n hn))
                 (ιPre (normPre (posterior p (λ i → t* (ys i))) n′ hn′))
      embedder-sufficient-norm p xs ys n n′ h hn hn′ = norm-cong n n′ hn hn′ (embedder-sufficient p xs ys h)

    -- data in a space X, the statistic and the embedder being finite signed tests
    module _ {X : QBS S} {m : ℕ} (T* : Fin k → SgT X) (Tω : Fin m → SgT X) (fin* : FinTs T*) (finω : FinTs Tω)
        (M : Mat k m) (b : Vec k) (aff : Affine (statAt T* fin*) (statAt Tω finω) M b) where

      private
        CarrierX = Setoid.Carrier (QBS.Carrier X)

      test-embedder-sufficient : ∀ {N} (p : Param k) (xs ys : Fin N → CarrierX) →
        sumV (λ i → statAt Tω finω (xs i)) ≈V sumV (λ i → statAt Tω finω (ys i)) →
        _≈ᴹ_ {Θ} (posterior p (λ i → statAt T* fin* (xs i))) (posterior p (λ i → statAt T* fin* (ys i)))
      test-embedder-sufficient = embedder-sufficient (statAt T* fin*) (statAt Tω finω) M b aff

      test-embedder-sufficient-norm : ∀ {N} (p : Param k) (xs ys : Fin N → CarrierX) (n n′ : Cut) →
        sumV (λ i → statAt Tω finω (xs i)) ≈V sumV (λ i → statAt Tω finω (ys i)) →
        (hn : massP (posterior p (λ i → statAt T* fin* (xs i))) * n ≈ 1#)
        (hn′ : massP (posterior p (λ i → statAt T* fin* (ys i))) * n′ ≈ 1#) →
        _≈ᴹ_ {Θ} (ιPre (normPre (posterior p (λ i → statAt T* fin* (xs i))) n hn))
                 (ιPre (normPre (posterior p (λ i → statAt T* fin* (ys i))) n′ hn′))
      test-embedder-sufficient-norm = embedder-sufficient-norm (statAt T* fin*) (statAt Tω finω) M b aff
