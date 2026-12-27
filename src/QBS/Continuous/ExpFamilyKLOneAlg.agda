{-# OPTIONS --safe --without-K #-}

-- The algebra of `Continuous/ExpFamilyKLOne`, over variable signed values: for A(η) = η²/2 + z and a mean e ≃ η₁,
-- A(η₂) − A(η₁) − (η₂ − η₁) e = (η₂ − η₁)²/2 (`Half.one-alg`; the right side is `half-square`).
-- `KL-base`: KL does not see the measure beyond its integrals.
module QBS.Continuous.ExpFamilyKLOneAlg where

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.RealLine using (module RealLine)
import QBS.Continuous.ExpFamilyGaussAlg as GaussAlg

module ExpFamilyKLOneAlg (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; 0#; refl; sym; trans; +-cong) renaming (Carrier to ∣A∣)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-trans; _+S_; _*S_; -S_; 0S; 1S; finite; signedRing; +S-cong; -S-cong; *S-congʳ)
  open Sg
  open SubSemiring finite using (Is-0)
  open Weights lem using (WQ)
  open SFinite lem using (module C; XW; ∫ᴹ; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (mulH)
  open SignedInf lem₁ using (_≃∞_; mk≃∞)
  open Entropy lem₁ using (densPre; logPH; logNH; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL)
  open RealLine lem₁ using (RQ)
  open GaussAlg signedRing using (kl-square)
  open QBS
  open Hom

  -- KL does not see the measure beyond its integrals
  KL-base : ∀ (Q Q′ : Pre (XW RQ)) (e : _≈ᴹ_ {RQ} Q Q′) (p : Hom S RQ WQ) (i : KLInt {RQ} Q p) (j : KLInt {RQ} Q′ p) →
    KL {RQ} Q p i ≃∞ KL {RQ} Q′ p j
  KL-base Q Q′ e p i j = mk≃∞ 0# Is-0 (+-cong (+-cong (same logPH) (sym (same logNH))) refl)
    where
      same : ∀ (h : Hom S WQ WQ) → ∫ᴹ {RQ} (densPre Q p) (_∘H_ S h p) ≈ ∫ᴹ {RQ} (densPre Q′ p) (_∘H_ S h p)
      same h = trans (∫-dens Q p (_∘H_ S h p))
        (trans (e (mulH {RQ} p (_∘H_ S h p))) (sym (∫-dens Q′ p (_∘H_ S h p))))

  -- H is a half.  It is a parameter, so that no module of the Gaussian family is needed here
  module Half (H : Sg) (H+H : H +S H ≃ 1S) where

    half-square : Sg → Sg → Sg
    half-square η₁ η₂ = H *S ((η₂ +S (-S η₁)) *S (η₂ +S (-S η₁)))

    -- A(η₂) − A(η₁) − D = (η₂ − η₁)²/2, over variables
    value-alg : ∀ (η₁ η₂ z a₁ a₂ d : Sg) → a₁ ≃ (H *S (η₁ *S η₁)) +S z → a₂ ≃ (H *S (η₂ *S η₂)) +S z →
      d ≃ ((η₂ +S (-S η₁)) *S η₁) +S 0S → (a₂ +S (-S a₁)) +S (-S d) ≃ half-square η₁ η₂
    value-alg η₁ η₂ z a₁ a₂ d e₁ e₂ ed = ≃-trans {(a₂ +S (-S a₁)) +S (-S d)}
      {(((H *S (η₂ *S η₂)) +S z) +S (-S ((H *S (η₁ *S η₁)) +S z))) +S (-S (((η₂ +S (-S η₁)) *S η₁) +S 0S))}
      {half-square η₁ η₂}
      (+S-cong {a₂ +S (-S a₁)} {((H *S (η₂ *S η₂)) +S z) +S (-S ((H *S (η₁ *S η₁)) +S z))}
        { -S d} { -S (((η₂ +S (-S η₁)) *S η₁) +S 0S)}
        (+S-cong {a₂} {(H *S (η₂ *S η₂)) +S z} { -S a₁} { -S ((H *S (η₁ *S η₁)) +S z)}
          e₂ (-S-cong {a₁} {(H *S (η₁ *S η₁)) +S z} e₁))
        (-S-cong {d} {((η₂ +S (-S η₁)) *S η₁) +S 0S} ed))
      (kl-square H η₁ η₂ z H+H)

    -- the same with D = (η₂ − η₁) · e + 0, for a mean e of value η₁
    one-alg : ∀ (η₁ η₂ z a₁ a₂ e : Sg) → a₁ ≃ (H *S (η₁ *S η₁)) +S z → a₂ ≃ (H *S (η₂ *S η₂)) +S z → e ≃ η₁ →
      (a₂ +S (-S a₁)) +S (-S (((η₂ +S (-S η₁)) *S e) +S 0S)) ≃ half-square η₁ η₂
    one-alg η₁ η₂ z a₁ a₂ e e₁ e₂ m = value-alg η₁ η₂ z a₁ a₂ ((δ *S e) +S 0S) e₁ e₂
      (+S-cong {δ *S e} {δ *S η₁} {0S} {0S} (*S-congʳ δ {e} {η₁} m) (≃-refl {0S}))
      where
        δ = η₂ +S (-S η₁)
