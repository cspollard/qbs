{-# OPTIONS --safe --without-K #-}

-- The members of the Gaussian exponential family (`Continuous/ExpFamilyGauss`) are the normal distributions of
-- `Inference/GaussShift` at scale 1: `normal₊` (η = μ: N(μ, 1)) and `normal₋` (η = −μ: N(−μ, 1)), for every finite
-- μ ≥ 0.  `unit-scale`: N(0, 1) as `GaussScale` has it is the standard Gaussian `GaussReal.gaussR`.
-- `KL-normal`: KL(N(μ, 1) ‖ N(0, 1)) = μ²/2, with the density `normal-density` of N(μ, 1) with respect to N(0, 1)
-- (`density-normal`), from `Continuous/ExpFamilyGaussKL`.
module QBS.Inference.GaussExpFamily where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Sum.Base using (inj₁; inj₂)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Measure using (module Integration)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Monad
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.RealLine using (module RealLine)
open import QBS.Continuous.RealScale using (module RealScale)
open import QBS.Continuous.RealShift using (module RealShift)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.GaussMoment using (module GaussMoment)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyGauss using (module ExpFamilyGauss)
open import QBS.Continuous.ExpFamilyGaussKL using (module ExpFamilyGaussKL)
import QBS.Continuous.ExpFamilyGaussAlg as GaussAlg
open import QBS.Inference.GaussReal using (module GaussReal)
open import QBS.Inference.GaussScale using (module GaussScale)
open import QBS.Inference.GaussShift using (module GaussShift)

module GaussExpFamily (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open Integration A using (probClass)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-identityˡ; *-identityʳ) renaming (Carrier to ∣A∣)
  open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; Bnd; finite; signedRing; ι)
  open SubSemiring finite using (Is-1)
  open Weights lem using (WQ)
  open SFinite lem using (∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; _≈ᴹ_)
  open SFiniteIncl lem using (ιPre; ι-nat)
  open RealLine lem₁ using (RQ; inlH; inrH)
  open RealScale lem₁ using (scaleRH)
  open RealShift lem₁ using (shiftRH; shiftNegRH)
  open SignedTest lem₁ using (idT)
  open ExpFamily lem₁ using (partition; gaussBase; gaussFam)
  open ExpFamilyGauss lem₁ using (module Shift; member-shift; H; norm; norm-mul)
  open ExpFamilyGaussKL lem₁ using (density; density-gauss; KLInt-gauss; KL-gauss)
  open SignedInf lem₁ using (ι∞; _≃∞_; ≃∞-trans; ι∞-cong)
  open KLDiv lem₁ using (KLInt; KL)
  open Entropy lem₁ using (densPre)
  open GaussMoment lem₁ using (Z)
  open GaussAlg signedRing using (square-neg)
  open GaussReal lem₁ using (gaussR; n′; nn)
  open GaussScale lem₁ using (gaussσ)
  open GaussShift lem₁ using (gaussμ; gaussμ⁻; ∫-gaussμ; ∫-gaussμ⁻)
  open Continuous A lem probClass using (Pre)
  open QBS
  open Hom

  private
    one·one : 1# * 1# ≈ 1#
    one·one = *-identityʳ 1#

    N₀ : Pre RQ
    N₀ = gaussσ 1# 1# one·one Is-1 Is-1

  unit-scale : ∀ (h : Hom S RQ WQ) → ∫ᴹ {RQ} (ιPre {RQ} N₀) h ≈ ∫ᴹ {RQ} (ιPre {RQ} gaussR) h
  unit-scale h = trans (ι-nat {RQ} {RQ} (scaleRH 1#) gaussR h)
    (trans (∫ᴹ-map {RQ} {RQ} (scaleRH 1#) (ιPre {RQ} gaussR) h)
      (∫ᴹ-cong {RQ} (ιPre {RQ} gaussR) {_∘H_ S h (scaleRH 1#)} {h} pt))
    where
      pt : ∀ y → map h ⟨$⟩ (map (scaleRH 1#) ⟨$⟩ y) ≈ map h ⟨$⟩ y
      pt (inj₁ x) = Func.cong (map (_∘H_ S h inlH)) (*-identityˡ x)
      pt (inj₂ x) = Func.cong (map (_∘H_ S h inrH)) (*-identityˡ x)

  private
    -- over variables, so that nothing about `M`, `N` or the family is unfolded
    identify : (F : SFinite.C.Pre lem (SFinite.XW lem RQ)) (M N : Pre RQ) (T : Hom S RQ RQ) →
      (∀ h → ∫ᴹ {RQ} (ιPre {RQ} N) h ≈ ∫ᴹ {RQ} (ιPre {RQ} gaussR) h) →
      (∀ f → ∫ᴹ {RQ} (ιPre {RQ} M) f ≈ ∫ᴹ {RQ} (ιPre {RQ} N) (_∘H_ S f T)) →
      (∀ f → ∫ᴹ {RQ} F f ≈ ∫ᴹ {RQ} (ιPre {RQ} gaussR) (_∘H_ S f T)) → _≈ᴹ_ {RQ} F (ιPre {RQ} M)
    identify F M N T eN eM eF f = trans (eF f) (trans (sym (eN (_∘H_ S f T))) (sym (eM f)))

  -- the member at η = μ is N(μ, 1), and at η = −μ it is N(−μ, 1)
  module _ (μ : ∣A∣) (μB : Bnd μ) where

    N₊ N₋ : Pre RQ
    N₊ = gaussμ 1# 1# one·one Is-1 Is-1 μ μB
    N₋ = gaussμ⁻ 1# 1# one·one Is-1 Is-1 μ μB

    normal₊ : (c : Cut) (hc : partition gaussBase 1 (λ _ → ι μB) (λ _ → idT) * c ≈ 1#) →
      _≈ᴹ_ {RQ} (gaussFam (ι μB) c hc) (ιPre {RQ} N₊)
    normal₊ c hc = identify (gaussFam (ι μB) c hc) N₊ N₀ (shiftRH μ μB) unit-scale
      (∫-gaussμ 1# 1# one·one Is-1 Is-1 μ μB) (member-shift (ι μB) (Shift.right μ μB) c hc)

    normal₋ : (c : Cut) (hc : partition gaussBase 1 (λ _ → -S ι μB) (λ _ → idT) * c ≈ 1#) →
      _≈ᴹ_ {RQ} (gaussFam (-S ι μB) c hc) (ιPre {RQ} N₋)
    normal₋ c hc = identify (gaussFam (-S ι μB) c hc) N₋ N₀ (shiftNegRH μ μB) unit-scale
      (∫-gaussμ⁻ 1# 1# one·one Is-1 Is-1 μ μB) (member-shift (-S ι μB) (Shift.left μ μB) c hc)

  ----------------------------------------------------------------------------
  -- KL(N(μ, 1) ‖ N(0, 1)) = μ²/2

  private
    hc₀ : partition gaussBase 1 (λ _ → 0S) (λ _ → idT) * n′ ≈ 1#
    hc₀ = ExpFamily.gauss0-norm lem₁ Z refl n′ nn

    standard : _≈ᴹ_ {RQ} (ιPre {RQ} gaussR) (gaussFam 0S n′ hc₀)
    standard f = sym (ExpFamily.gaussFam0-agree lem₁ Z refl n′ nn f)

    -- over variables, so that nothing is unfolded
    flip : ∀ (F : SFinite.C.Pre lem (SFinite.XW lem RQ)) (M : Pre RQ) →
      _≈ᴹ_ {RQ} F (ιPre {RQ} M) → _≈ᴹ_ {RQ} (ιPre {RQ} M) F
    flip F M e f = sym (e f)

    -- (0 − μ)²/2 = μ²/2
    value : ∀ (m : Sg) → H *S ((0S +S (-S m)) *S (0S +S (-S m))) ≃ H *S (m *S m)
    value m = Bounded.*S-congʳ A H (square-neg m)

  module _ (μ : ∣A∣) (μB : Bnd μ) where
    private
      η : Sg
      η = ι μB
      hc₁ : partition gaussBase 1 (λ _ → η) (λ _ → idT) * norm η ≈ 1#
      hc₁ = norm-mul η
      shifted : _≈ᴹ_ {RQ} (ιPre {RQ} (N₊ μ μB)) (gaussFam η (norm η) hc₁)
      shifted = flip (gaussFam η (norm η) hc₁) (N₊ μ μB) (normal₊ μ μB (norm η) hc₁)

    -- the density of N(μ, 1) with respect to N(0, 1)
    normal-density : Hom S RQ WQ
    normal-density = density η 0S (norm η) n′ hc₁ hc₀

    density-normal : _≈ᴹ_ {RQ} (densPre (ιPre {RQ} gaussR) normal-density) (ιPre {RQ} (N₊ μ μB))
    density-normal = density-gauss η 0S (norm η) n′ hc₁ hc₀ (ιPre {RQ} (N₊ μ μB)) (ιPre {RQ} gaussR) shifted standard

    KLInt-normal : KLInt {RQ} (ιPre {RQ} gaussR) normal-density
    KLInt-normal = KLInt-gauss η 0S (norm η) n′ hc₁ hc₀ (ιPre {RQ} (N₊ μ μB)) (ιPre {RQ} gaussR) shifted standard

    KL-normal : (i : KLInt {RQ} (ιPre {RQ} gaussR) normal-density) →
      KL {RQ} (ιPre {RQ} gaussR) normal-density i ≃∞ ι∞ (H *S (η *S η))
    KL-normal i = ≃∞-trans {KL {RQ} (ιPre {RQ} gaussR) normal-density i}
      {ι∞ (H *S ((0S +S (-S η)) *S (0S +S (-S η))))} {ι∞ (H *S (η *S η))}
      (KL-gauss η 0S (norm η) n′ hc₁ hc₀ (ιPre {RQ} (N₊ μ μB)) (ιPre {RQ} gaussR) shifted standard i)
      (ι∞-cong (value η))
