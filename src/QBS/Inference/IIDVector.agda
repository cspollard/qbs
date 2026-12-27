{-# OPTIONS --safe --without-K #-}

-- The random vector of iid coordinates and its affine images (plan 05 item 53 in `plans/`; used by `Inference/GaussVector`).
-- On a probability P on Ω, for an iid family Zs : Fin n → Ω ⇒ Y with law μ and a signed test f with mean m and variance v
-- under μ, the coordinates f ∘ Zᵢ (`IIDLaw.obs`) form a random vector (`RV-iid`, `Continuous/RandomVector`) with mean
-- vector (m, …, m) (`mean-iid`), covariance v I (`cov-iid`) and E Σᵢ (f ∘ Zᵢ)² ≃ n (v + m²) (`norm2-iid`); the affine image
-- A Z + b has mean A (m, …, m) + b and covariance A (v I) Aᵀ (`aff-mean`, `aff-cov`).
-- Route: `RV-iid`, `mean-iid` from `IID.IID-moments` (each coordinate has the moments of f under μ); `cov-iid` on the
-- diagonal by `RandomVector.cov-diag` and the variance, off the diagonal by `RandomVector.cov-indep` with
-- `IID.IID-indep`; `norm2-iid` by `SgSample.Ex-sumG`; `aff-mean`, `aff-cov` from `RandomVector.mean-aff`, `cov-aff` and
-- `mean-iid`, `cov-iid`.  The ring-level lemmas (`idM` entries, congruences, variance from the second moment) are in
-- `GaussVectorAlg`.
module QBS.Inference.IIDVector where

open import Algebra using (CommutativeRing)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SgMoments using (module SgMoments)
open import QBS.Continuous.SgSample using (module SgSample)
open import QBS.Continuous.IID using (module IID)
open import QBS.Continuous.RandomVector using (module RandomVector)
open import QBS.Inference.IIDLaw using (module IIDLaw)
open import QBS.Inference.GaussVectorAlg using (module GaussVectorAlg)

module IIDVector (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; 1#)
  open Bounded A using (Sg; _≃_; _+S_; _*S_; signedRing; ≃-refl; ≃-trans; ≃-sym; +S-cong; *S-cong; -S-cong)
  module SR = CommutativeRing signedRing
  open SgLinAlg signedRing using (Vec; Mat; _≈V_; _≈M_; _+V_; _*Mv_; _*M_; _ᵀ; idM)
  open Weights (lemOf lem₁) using (constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open SignedTest lem₁ using (SgT; _*T_)
  open SignedExpect lem₁ using (Int; Ex)
  open SgMoments lem₁ using (natS; sumT; Moments)
  open SgSample lem₁ using (Int-sum; Ex-sumG)
  open IID lem₁ using (IID; IID-moments; IID-indep)
  open RandomVector lem₁ using (RV; meanV; covM; affT; RV-aff; cov-diag; cov-indep; mean-aff; cov-aff)
  open GaussVectorAlg signedRing
  open IIDLaw lem₁ using (obs)

  -- iid coordinates
  module _ {Ω : QBS S} (P : C.Pre Ω) {Y : QBS S} (μ : C.Pre (XW Y)) (h : ∫ᴹ {Y} μ (constW {Y} 1#) ≈ 1#)
    (f : SgT Y) (m v : Sg) (i : Int {Y} μ f) (j : Int {Y} μ (f *T f))
    (em : Ex {Y} μ f i ≃ m) (es : Ex {Y} μ (f *T f) j ≃ v +S m *S m) where

    private
      E = ιPre {Ω} P

    -- abstract: these are proofs, and `RV-iid` occurs in the types of all that follows.  Unfolding it to compare such
    -- types (at N(0, 1), in `GaussVector`) exhausts the heap
    abstract
      -- the moments of the coordinates
      mom : ∀ n Zs → IID P μ n Zs → Moments P n (obs f n Zs) m v
      mom n Zs d = IID-moments P μ n Zs f m v d h i j em es

      RV-iid : ∀ n Zs → IID P μ n Zs → RV P n (obs f n Zs)
      RV-iid n Zs d = proj₁ (mom n Zs d)

      mean-iid : ∀ n Zs (d : IID P μ n Zs) → meanV P n (obs f n Zs) (RV-iid n Zs d) ≈V (λ _ → m)
      mean-iid n Zs d k = proj₁ (proj₂ (mom n Zs d)) k

      -- the variance of a coordinate
      var-ent : ∀ n Zs (d : IID P μ n Zs) k →
        Ex {Ω} E (obs f n Zs k *T obs f n Zs k) (proj₂ (RV-iid n Zs d k))
          +S SR.-_ (Ex {Ω} E (obs f n Zs k) (proj₁ (RV-iid n Zs d k))
          *S Ex {Ω} E (obs f n Zs k) (proj₁ (RV-iid n Zs d k))) ≃ v
      var-ent n Zs d k = ≃-trans (+S-cong (proj₁ (proj₂ (proj₂ (mom n Zs d))) k)
        (-S-cong (*S-cong (mean-iid n Zs d k) (mean-iid n Zs d k)))) (var-cancel v m)

      cov-ent : ∀ n Zs (d : IID P μ n Zs) k l → Dec (k ≡ l) →
        covM P n (obs f n Zs) (RV-iid n Zs d) k l ≃ v *S idM k l
      cov-ent n Zs d k .k (yes refl) = ≃-trans (≃-trans (cov-diag P n (obs f n Zs) (RV-iid n Zs d) k) (var-ent n Zs d k))
        (≃-sym (≃-trans (*S-cong ≃-refl (idM-diag k)) (SR.*-identityʳ v)))
      cov-ent n Zs d k l (no ne) = ≃-trans (cov-indep P n (λ _ → Y) Zs (λ _ → f) (IID-indep P μ n Zs d h)
        (RV-iid n Zs d) k l ne) (≃-sym (≃-trans (*S-cong ≃-refl (idM-off k l ne)) (SR.zeroʳ v)))

      cov-iid : ∀ n Zs (d : IID P μ n Zs) → covM P n (obs f n Zs) (RV-iid n Zs d) ≈M (λ k l → v *S idM k l)
      cov-iid n Zs d k l = cov-ent n Zs d k l (k ≟ l)

      norm2-iid : ∀ n Zs (d : IID P μ n Zs) → Ex {Ω} E (sumT n (λ k → obs f n Zs k *T obs f n Zs k))
        (Int-sum P n (λ k → obs f n Zs k *T obs f n Zs k) (λ k → proj₂ (RV-iid n Zs d k))) ≃ natS n *S (v +S m *S m)
      norm2-iid n Zs d = Ex-sumG P n (λ k → obs f n Zs k *T obs f n Zs k) (v +S m *S m)
        (λ k → proj₂ (RV-iid n Zs d k)) (λ k → proj₁ (proj₂ (proj₂ (mom n Zs d))) k)

      -- the affine image A Z + b
      aff-mean : ∀ {p} n Zs (d : IID P μ n Zs) (M : Mat p n) (b : Vec p) →
        meanV P p (affT P M b (obs f n Zs)) (RV-aff P M b (obs f n Zs) (RV-iid n Zs d)) ≈V (M *Mv (λ _ → m)) +V b
      aff-mean n Zs d M b k = ≃-trans (mean-aff P M b (obs f n Zs) (RV-iid n Zs d) k)
        (+S-cong (*Mv-cong M (mean-iid n Zs d) k) ≃-refl)

      aff-cov : ∀ {p} n Zs (d : IID P μ n Zs) (M : Mat p n) (b : Vec p) →
        covM P p (affT P M b (obs f n Zs)) (RV-aff P M b (obs f n Zs) (RV-iid n Zs d)) ≈M (M *M (λ k l → v *S idM k l)) *M (M ᵀ)
      aff-cov n Zs d M b = ≈M-trans (cov-aff P M b (obs f n Zs) (RV-iid n Zs d))
        (*M-cong (*M-cong (λ _ _ → ≃-refl) (cov-iid n Zs d)) (λ _ _ → ≃-refl))
