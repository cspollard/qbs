{-# OPTIONS --safe --without-K #-}

-- Exp(λ) is a member of the natural exponential family for every rate 0 < λ < ∞ (`ExpFamily.ExpRate` with no side data).
-- For a cut `l` with `PosQ l` and `BndQ l`, the family with T = x and the Lebesgue base on [0, ∞) has, at η = −λ:
--   * `recC-bnd` : the reciprocal cut `recC l` is bounded by a rational when l has a positive element, and
--     `mul-recC : l · recC l ≈ 1`;
--   * in `Rate l pl bl`: the parameter `rateη` = −λ and the density `dλ` = λ e^{−λx};
--   * `partition-Exp` : Z(−λ) ≈ 1/λ = `recC l`;  `expFam-Exp-norm` : Z(−λ) · λ ≈ 1;  `expFam-Exp`, the member, a
--     probability measure;
--   * `dλ-norm` : ∫ λ e^{−λx} dx ≈ 1, and `expFam-Exp-agree` : the member is `DensityDist.densDist` of that density;
--   * `expFam-Exp-irr` : the member does not depend on the proofs of `PosQ l` and `BndQ l`.
-- λ = 0 and λ = ∞ are excluded by the two hypotheses.
-- Route: `recC l ≤ 1/s₀` for a positive rational s₀ ∈ l; the natural-number bounds from `MonusAlg.rat-bnd` and
-- `ExpWeight.bnd-natE`; `l · recC l ≈ 1` from `LogRecip.recC-mul`; the rest is `ExpFamily.ExpRate` at these arguments,
-- with `dλ-norm` from `ExpRateInt.Int.∫-negExpR`, and `expFam-Exp-irr` from `DensityDist.∫-dens`.  Plan 07, item 80.
module QBS.Continuous.ExpFamilyRate where

open import Data.Empty using (⊥-elim)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (_<_; _≃_) renaming (_*_ to _*ℚ_)
open import Data.Sum.Base using (inj₁; inj₂)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.RationalLemmas using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; inv; ≤-or->; <-≤; <-trans; ≤-<-trans; ≤-trans; ≤-≃; ≃-sym;
  ≃-refl; <-irrefl; *-mono-≤-nnʳ)
open import QBS.Continuous.LogRecip using (recC; module LogRecip)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.LebesgueDyadicAlg using (module LebesgueDyadicAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpRateInt using (module ExpRateInt)
open import QBS.Continuous.HalfLine using (module HalfLine)
open import QBS.Continuous.HalfLineRate using (module HalfLineRate)
open import QBS.Continuous.ExpDist using (module ExpDist)
open import QBS.Continuous.DensityDist using (module DensityDist)
open import QBS.Continuous.ExpFamily using (module ExpFamily)

module ExpFamilyRate (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁

  open Lebesgue lem using (A)
  open OmegaSemiring A using (_≈_; _≤_; _*_; 1#; refl; sym; trans; *-cong; *-comm) renaming (≤-trans to ≤ᴬ-trans)
  open Exp A using (natE)
  open LogRecip lem using (recC-mul)
  open Weights lem using (WQ)
  open SignedTest lem₁ using (fromW)
  open SignedLog lem₁ using (PosQ)
  open SFinite lem using (∫ᴹ; _≈ᴹ_; XW; module C)
  open C using (Pre)
  open SFiniteIncl lem using (ιPre)
  open MonusAlg lem₁ using (rat-bnd)
  open LebesgueDyadicAlg lem using (natE-mono)
  open ExpWeight lem₁ using (bnd-natE)
  open ExpRateInt lem₁ using (module Int)
  open HalfLine lem₁ using (lebPre)
  open HalfLineRate lem₁ using (negExpRH; ∫-scaleH)
  open ExpDist lem₁ using (idW)
  open DensityDist lem₁ using (densDist; ∫-dens)
  open ExpFamily lem₁ using (partition; module ExpRate)

  -- p · s₀ < 1 puts p below 1/s₀
  private
    below-inv : ∀ {s₀ t p : ℚᵘ} → 0ℚᵘ < s₀ → t *ℚ s₀ ≃ 1ℚᵘ → p *ℚ s₀ < 1ℚᵘ → p < t
    below-inv {s₀} {t} {p} 0<s₀ ht ps<1 with ≤-or-> t p
    ... | inj₁ t≤p = ⊥-elim (<-irrefl ≃-refl
      (≤-<-trans (≤-trans (≤-≃ (≃-sym ht)) (*-mono-≤-nnʳ (<-≤ 0<s₀) t≤p)) ps<1))
    ... | inj₂ p<t = p<t

  recC-bnd : ∀ {l} → PosQ l → BndQ (recC l)
  recC-bnd (s₀ , 0<s₀ , m₀) = t , λ q (p , q<p , f) → <-trans q<p (below-inv 0<s₀ (proj₂ (inv 0<s₀)) (f s₀ m₀))
    where
      t = proj₁ (inv 0<s₀)

  mul-recC : ∀ {l} → PosQ l → BndQ l → l * recC l ≈ 1#
  mul-recC {l} (s₀ , 0<s₀ , m₀) (M , bd) = trans (*-comm l (recC l)) (recC-mul l M bd 0<s₀ m₀)

  -- a natural-number bound in the form that `ExpRate` takes
  private
    natBnd : ∀ c → BndQ c → ℕ
    natBnd c bc = proj₁ (bnd-natE (rat-bnd c bc))

    natBnd-le : ∀ c (bc : BndQ c) → c ≤ natE (suc (natBnd c bc))
    natBnd-le c bc = ≤ᴬ-trans (proj₂ (bnd-natE (rat-bnd c bc))) (natE-mono (n≤1+n (natBnd c bc)))

  module Rate (l : Cut) (pl : PosQ l) (bl : BndQ l) where
    private
      μ ν : ℕ
      μ = natBnd l bl
      ν = natBnd (recC l) (recC-bnd pl)

      lc : l * recC l ≈ 1#
      lc = mul-recC pl bl

      lμ : l ≤ natE (suc μ)
      lμ = natBnd-le l bl

      cν : recC l ≤ natE (suc ν)
      cν = natBnd-le (recC l) (recC-bnd pl)

      module E = ExpRate l (recC l) μ ν lc lμ cν

    open E public using (rateη; dλ)

    partition-Exp : partition lebPre 1 rateη (λ _ → fromW {WQ} idW) ≈ recC l
    partition-Exp = E.partition-Exp

    expFam-Exp-norm : partition lebPre 1 rateη (λ _ → fromW {WQ} idW) * l ≈ 1#
    expFam-Exp-norm = E.expFam-Exp-norm

    expFam-Exp : Pre (XW WQ)
    expFam-Exp = E.expFam-Exp

    dλ-norm : ∫ᴹ {WQ} lebPre dλ ≈ 1#
    dλ-norm = trans (∫-scaleH l (negExpRH l)) (trans (*-cong refl (Int.∫-negExpR l (recC l) μ ν lc lμ cν)) lc)

    expFam-Exp-agree : expFam-Exp ≈ᴹ ιPre {WQ} (densDist dλ dλ-norm)
    expFam-Exp-agree = E.expFam-Exp-agree dλ-norm

  expFam-Exp-irr : ∀ l (pl pl′ : PosQ l) (bl bl′ : BndQ l) → Rate.expFam-Exp l pl bl ≈ᴹ Rate.expFam-Exp l pl′ bl′
  expFam-Exp-irr l pl pl′ bl bl′ f = trans (R.expFam-Exp-agree f)
    (trans (∫-dens R.dλ R.dλ-norm f) (trans (sym (∫-dens R′.dλ R′.dλ-norm f)) (sym (R′.expFam-Exp-agree f))))
    where
      module R = Rate l pl bl
      module R′ = Rate l pl′ bl′
