{-# OPTIONS --safe --without-K #-}

-- KL divergences in the Gaussian exponential family (`Continuous/ExpFamilyGauss`; plan 07, item 79):
-- KL(P_{η₁} ‖ P_{η₂}) = (η₂ − η₁)²/2 (`KL-gauss`, with its density `density-gauss`), for every pair of signed η.
-- `ExpFamilyKL` asks for a statistic that is finite at every point, and x is not finite at the infinite points of `RQ`.
-- So it is applied to `idF`, x made 0 there (`ExpFamilyGaussFin`): the two families agree up to
-- `≈ᴹ`, since e^{−x²/2} = 0 at infinity.
-- The statements are over arbitrary measures `Q₁`, `Q₂` that are `≈ᴹ` to the members.
module QBS.Continuous.ExpFamilyGaussKL where

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.RealLine using (module RealLine)
open import QBS.Continuous.ExpFamilyGauss using (module ExpFamilyGauss)
open import QBS.Continuous.ExpFamilyGaussFin using (module ExpFamilyGaussFin)
open import QBS.Continuous.ExpFamilyKLOneAlg using (module ExpFamilyKLOneAlg)
open import QBS.Continuous.ExpFamilyKLOne using (module ExpFamilyKLOne)

module ExpFamilyGaussKL (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _*_; 1#; sym; trans) renaming (Carrier to ∣A∣)
  open Bounded A using (Sg; _≃_; _+S_; _*S_)
  open Sg
  open Weights lem using (WQ)
  open SFinite lem using (module C; XW; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (mulH)
  open SignedTest lem₁ using (idT)
  open SignedInf lem₁ using (ι∞; _≃∞_; ≃∞-trans)
  open SignedExpect lem₁ using (bnd≈)
  open Entropy lem₁ using (densPre; logNH; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL)
  open ExpFamily lem₁ using (partition; gaussBase; gaussFam; logPartition)
  open RealLine lem₁ using (RQ)
  open ExpFamilyGauss lem₁
    using (H; H+H; log-value; A₀)
  open ExpFamilyGaussFin lem₁ using (idF; idF-fin; partition-idF; module Member)
  open ExpFamilyKLOneAlg lem₁ using (KL-base)
  open ExpFamilyKLOneAlg.Half lem₁ H H+H using (half-square)
  open ExpFamilyKLOne.Half lem₁ H H+H using (module One)
  open QBS
  open Hom

  module _ (η₁ η₂ : Sg) (c₁ c₂ : Cut)
    (hc₁ : partition gaussBase 1 (λ _ → η₁) (λ _ → idT) * c₁ ≈ 1#)
    (hc₂ : partition gaussBase 1 (λ _ → η₂) (λ _ → idT) * c₂ ≈ 1#) where

    private
      module M₁ = Member η₁ c₁ hc₁
      module M₂ = Member η₂ c₂ hc₂
      module G = One {RQ} gaussBase idF idF-fin η₁ η₂ c₁ c₂ M₁.hF M₂.hF M₁.posF M₁.bndF M₂.posF M₂.bndF
      module F = G.F

      eA₁ : logPartition gaussBase 1 (λ _ → η₁) (λ _ → idF) M₁.posF M₁.bndF ≃ (H *S (η₁ *S η₁)) +S A₀
      eA₁ = log-value η₁ (partition gaussBase 1 (λ _ → η₁) (λ _ → idF)) M₁.posF M₁.bndF (partition-idF η₁)

      eA₂ : logPartition gaussBase 1 (λ _ → η₂) (λ _ → idF) M₂.posF M₂.bndF ≃ (H *S (η₂ *S η₂)) +S A₀
      eA₂ = log-value η₂ (partition gaussBase 1 (λ _ → η₂) (λ _ → idF)) M₂.posF M₂.bndF (partition-idF η₂)

    -- the density of P_{η₁} with respect to P_{η₂}
    density : Hom S RQ WQ
    density = F.density

    module _ (Q₁ Q₂ : Pre (XW RQ)) (e₁ : _≈ᴹ_ {RQ} Q₁ (gaussFam η₁ c₁ hc₁))
      (e₂ : _≈ᴹ_ {RQ} Q₂ (gaussFam η₂ c₂ hc₂)) where

      private
        e₂F : _≈ᴹ_ {RQ} Q₂ F.P₂
        e₂F g = trans (e₂ g) (sym (M₂.F-agree g))

      density-gauss : _≈ᴹ_ {RQ} (densPre Q₂ density) Q₁
      density-gauss g = trans (∫-dens Q₂ density g) (trans (e₂F (mulH {RQ} density g))
        (trans (sym (∫-dens F.P₂ density g)) (trans (F.density-expFam g) (trans (M₁.F-agree g) (sym (e₁ g))))))

      KLInt-gauss : KLInt {RQ} Q₂ density
      KLInt-gauss = bnd≈ {RQ} (trans (∫-dens Q₂ density (_∘H_ S logNH density))
        (trans (e₂F (mulH {RQ} density (_∘H_ S logNH density))) (sym (∫-dens F.P₂ density (_∘H_ S logNH density)))))
        F.KLInt-expFam

      KL-gauss : (i : KLInt {RQ} Q₂ density) → KL {RQ} Q₂ density i ≃∞ ι∞ (half-square η₁ η₂)
      KL-gauss i = ≃∞-trans {KL {RQ} Q₂ density i} {KL {RQ} F.P₂ density F.KLInt-expFam} {ι∞ (half-square η₁ η₂)}
        (KL-base Q₂ F.P₂ e₂F density i F.KLInt-expFam)
        (G.KL-one M₁.int-F M₁.mean-F A₀ eA₁ eA₂ F.KLInt-expFam)
