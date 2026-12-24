{-# OPTIONS --safe --without-K #-}

-- Polynomial exponential families on [0,1] (plan 07, item 66 (b), first half): p_η ∝ exp(η₁x + … + η_k x^k) against
-- the uniform law.  The carrier is the unit interval `AQ` (points (x , x ≤ 1)), and the base `uniformH` is the
-- library's uniform law `Uniform.uniform` (the fair coin pushed forward along the binary expansion) as an s-finite
-- measure.  The statistics are `powers k`, T_j(x) = x^{j+1} (`monomial`), defined at every point, with 0 ≤ T_j ≤ 1.
--   * `uniform-integral`: ∫ f d(uniformH) is the fair-coin integral of f at the binary expansion;
--   * `Poly.partition-poly`: 0 < Z(η) < ∞ for EVERY η, so every member exists (`norm`, `norm-mul`, `member`);
--     `member-0`: the member at η = 0 is the uniform law;
--   * `Poly.powers-fin`, `int-member`, `int-density`: the statistics are finite, and integrable under every member and
--     under every probability q · uniformH;
--   * `Poly.moments-uniform`: under the uniform law (j+2) · E[x^{j+1}] = 1;
--   * `Poly.PolyProjection`: for a density q of mass 1 and a member η* with the first k moments of q · uniformH,
--     D(q·h ‖ P_η) ≃ D(q·h ‖ P_η*) + D(P_η* ‖ P_η) (`pythagorean-poly`) and D(q·h ‖ P_η*) ≤ D(q·h ‖ P_η)
--     (`moment-matching-poly`), for every η.  Existence of η* is NOT claimed.
-- Route: everything but the moments is `ExpFamilyBdd` with the bound 1; the moments are `UniformMomentN.moment-N`.
-- Not here: that the family approximates densities (the second half of item 66 (b)).
module QBS.Continuous.ExpFamilyPoly where

open import Data.Fin.Base using (Fin; toℕ)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (Func; _⟨$⟩_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Borel.Source using (R₁)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.LevelSets using (module LevelSets)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.Sample using (S; module UnitInterval)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Uniform using (module Uniform)
open import QBS.Continuous.FairCoin using (module FairCoin)
open import QBS.Continuous.UniformMomentN using (module AlgN; module UniformMomentN)
open import QBS.Continuous.ExpFamilyBdd using (module ExpFamilyBdd)

module ExpFamilyPoly (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; *-cong; *-identityˡ;
    +-identityʳ; zeroˡ; ≤-trans; ≤-reflexive)
  open Lebesgue lem using (J; J-cong; J-fun)
  open Bounded A using (finite; Sg; _≃_; signedRing)
  open Sg
  open SubSemiring finite using (Is-1)
  open Weights lem using (WQ; constW)
  open LevelSets lem using (LS)
  open Meas lem using (Meas)
  open SgLinAlg signedRing using (Vec)
  open Entropy lem₁ using (densPre)
  open UnitInterval A using (AQ)
  open SignedTest lem₁ using (SgT; at⁺; at⁻; fromW)
  open SignedExpect lem₁ using (Ex)
  open SFinite lem using (XW; ∫ᴹ; ∫ᴹ-cong; ψ; mψ; module C)
  open C using (Pre)
  open SFiniteIncl lem using (ιPre)
  open SFiniteReweight lem using (mulH)
  open Product lem using (cmul)
  open Uniform lem₁ using (uniform)
  open FairCoin lem₁ using (fairCoin)
  open AlgN A (lowerRealsArch lem) using (#)
  open UniformMomentN lem₁ using (pw; pw≤1; M; moment-N; Fpow; I-pow)
  open ExpFamilyBdd lem₁ using (module Bdd)
  open QBS
  open Hom

  -- the base measure: the uniform law on the unit interval
  uniformH : Pre (XW AQ)
  uniformH = ιPre {AQ} uniform

  coordinate : Hom S AQ WQ
  coordinate = record
    { map = record { to = proj₁ ; cong = λ e → e }
    ; map-random = λ rγ → LS rγ
    }

  -- x ↦ xⁿ
  monomial : ℕ → Hom S AQ WQ
  monomial zero = constW {AQ} 1#
  monomial (suc n) = mulH {AQ} coordinate (monomial n)

  monomial-at : ∀ n x → map (monomial n) ⟨$⟩ x ≈ pw (proj₁ x) n
  monomial-at zero x = refl
  monomial-at (suc n) x = *-cong refl (monomial-at n x)

  -- the integral against the base is the fair-coin integral at the binary expansion
  uniform-integral : (f : Hom S AQ WQ) (g : R₁ → Cut) (mg : Meas g) →
    (∀ r → map f ⟨$⟩ (Func.to (Uniform.expansionProbe lem₁) r) ≈ g r) → ∫ᴹ {AQ} uniformH f ≈ J fairCoin g mg
  uniform-integral f g mg e = J-cong fairCoin {ψ {AQ} uniformH f} {g} (mψ {AQ} uniformH f) mg
    (λ r → trans (*-identityˡ _) (e r))

  ∫-monomial : ∀ n → ∫ᴹ {AQ} uniformH (monomial n) ≈ M n
  ∫-monomial n = trans
    (uniform-integral (monomial n) _ (LS (Fpow n)) (λ r → monomial-at n _))
    (trans (J-fun fairCoin (Fpow n)) (I-pow n))

  uniform-mass : ∫ᴹ {AQ} uniformH (constW {AQ} 1#) ≈ 1#
  uniform-mass = trans (∫-monomial 0)
    (trans (sym (*-identityˡ _)) (trans (*-cong (sym (+-identityʳ 1#)) refl) (moment-N 0)))

  -- the statistics x, x², …, xᵏ
  powers : (k : ℕ) → Fin k → SgT AQ
  powers k j = fromW {AQ} (monomial (suc (toℕ j)))

  powers-bounded : ∀ k j x → at⁺ (powers k j) x + at⁻ (powers k j) x ≤ 1#
  powers-bounded k j x = ≤-trans (≤-reflexive (trans (+-identityʳ _) (monomial-at (suc (toℕ j)) x)))
    (pw≤1 (proj₂ x) (suc (toℕ j)))

  module Poly (k : ℕ) where
    open Bdd {AQ} uniformH uniform-mass k (powers k) 1# Is-1 (powers-bounded k) public
      renaming (partition-bdd to partition-poly; bdd-fin to powers-fin)

    -- (j+2) · E[x^{j+1}] = 1 under the uniform law
    moments-uniform : ∀ j → (# (suc (suc (toℕ j))) * pos (Ex {AQ} uniformH (powers k j) (int-base j)) ≈ 1#)
      × (neg (Ex {AQ} uniformH (powers k j) (int-base j)) ≈ 0#)
    moments-uniform j =
      trans (*-cong refl (∫-monomial (suc (toℕ j)))) (moment-N (suc (toℕ j))) ,
      trans (∫ᴹ-cong {AQ} uniformH {constW {AQ} 0#} {mulH {AQ} (constW {AQ} 0#) (constW {AQ} 1#)}
          (λ x → sym (zeroˡ 1#)))
        (trans (cmul {AQ} uniformH 0# (constW {AQ} 1#)) (zeroˡ _))

    module PolyProjection (q : Hom S AQ WQ) (q-mass : ∫ᴹ {AQ} uniformH q ≈ 1#) (η* : Vec k)
      (moments : ∀ j → Ex {AQ} (densPre uniformH q) (powers k j) (int-density q q-mass j)
                        ≃ Ex {AQ} (member η*) (powers k j) (int-member η* j)) where
      open Projection q q-mass η* moments public
        renaming (pythagorean to pythagorean-poly; moment-matching to moment-matching-poly)
