{-# OPTIONS --safe --without-K #-}

-- Covariance of two square-integrable signed tests under a probability distribution (plan 08, item 77).
-- For P : Pre X and f, g with `SignedVar.Int₂` (f and f² integrable):
--   * `Cov P f g i j = E[f g] − E f · E g` as a signed value;
--   * `Cov-irr` (independent of the integrability proofs), `Cov-Var` (Cov f f ≃ Var f), and `covM-Cov` (the entries of
--     `RandomVectorDefs.covM` are `Cov` of the coordinates).
-- Route: f g is integrable by `RandomVectorAlg.Int-mul`; the lemmas are `SignedExpect.Ex-irr` under the signed ring.
module QBS.Continuous.SignedCov where

open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (proj₁; proj₂)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Measure using (module Integration)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Monad
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedVar using (module SignedVar)
open import QBS.Continuous.RandomVectorAlg using (module RandomVectorAlg)
open import QBS.Continuous.RandomVectorDefs using (module RandomVectorDefs)

module SignedCov (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open Integration A using (probClass)
  open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; ≃-refl; +S-cong; -S-cong; *S-cong)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open Continuous A (lemOf lem₁) probClass using (Pre)
  open SignedTest lem₁ using (SgT; _*T_)
  open SignedExpect lem₁ using (Int; Ex; Ex-irr)
  open SignedVar lem₁ using (Int₂; Var)
  open RandomVectorDefs lem₁ using (module Defs)

  module _ {X : QBS S} (P : Pre X) where

    private
      E = ιPre {X} P

    Int-fg : ∀ (f g : SgT X) → Int₂ P f → Int₂ P g → Int E (f *T g)
    Int-fg f g i j = RandomVectorAlg.Int-mul lem₁ {X} E f g (proj₂ i) (proj₂ j)

    Cov : ∀ (f g : SgT X) → Int₂ P f → Int₂ P g → Sg
    Cov f g i j = Ex E (f *T g) (Int-fg f g i j) +S -S (Ex E f (proj₁ i) *S Ex E g (proj₁ j))

    Cov-irr : ∀ f g (i i′ : Int₂ P f) (j j′ : Int₂ P g) → Cov f g i j ≃ Cov f g i′ j′
    Cov-irr f g i i′ j j′ = +S-cong (Ex-irr E (f *T g) (Int-fg f g i j) (Int-fg f g i′ j′))
      (-S-cong (*S-cong (Ex-irr E f (proj₁ i) (proj₁ i′)) (Ex-irr E g (proj₁ j) (proj₁ j′))))

    Cov-Var : ∀ f (i j k : Int₂ P f) → Cov f f i j ≃ Var P f k
    Cov-Var f i j k = +S-cong (Ex-irr E (f *T f) (Int-fg f f i j) (proj₂ k))
      (-S-cong (*S-cong (Ex-irr E f (proj₁ i) (proj₁ k)) (Ex-irr E f (proj₁ j) (proj₁ k))))

  covM-Cov : ∀ {Ω : QBS S} (P : Pre Ω) n (X : Fin n → SgT Ω) (r : ∀ i → Int₂ P (X i)) i j →
    Defs.covM P n X r i j ≃ Cov P (X i) (X j) (r i) (r j)
  covM-Cov P n X r i j = ≃-refl
