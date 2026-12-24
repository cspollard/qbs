{-# OPTIONS --safe --without-K #-}

-- The likelihood of a parameter θ given the points of a Poisson process of intensity g(θ , ·) · ρ, as a morphism in θ
-- and the data together (plan 08, item 71).  For `g : Θ × X ⇒ WQ` and an s-finite ρ on X:
--   * `LK g ρ : Θ × ListQ X ⇒ WQ`, (θ , x₁ … xₙ) ↦ e^{−∫ g(θ , ·) dρ} ∏ᵢ g(θ , xᵢ), with
--     `LK-at : LK g ρ (θ , xs) ≈ PoissonProcess.L (g(θ , ·)) ρ xs`;
--   * `massP-reweight`: the mass of g · ρ is ∫ g dρ; `LK-value`: `LK g ρ (θ , xs)` written out, e^{−∫ g(θ , ·) dρ}
--     times `prodL (g(θ , ·)) xs`;
--   * `PPP-likelihoodK`: PPP (g(θ , ·) · ρ) ≈ᴹ LK g ρ (θ , ·) · ExpM ρ, and `PPPK-likelihood`, the same for the kernel
--     `PPPK (g ⊙ ρ)`;
--   * `PPP-joint`: for an s-finite prior π, `jointM π (PPPK (g ⊙ ρ)) ≈ᴹ LK g ρ · (π ⊗ ExpM ρ)`;
--   * Bayes' rule at fixed data xs: `likAt g ρ xs : Θ ⇒ WQ` with `likAt-at`, `posteriorPPP` and `bayesPPP`, for a prior
--     `p : C.Pre Θ` and a normaliser n with (∫ likAt dp) · n ≈ 1.
-- Route: the product over the sequence is `CoproductParam.copairΣ₂` of a recursion on the length, and the exponential
-- factor is `Product.intR`; `PPP-likelihoodK` from `PoissonProcess.PPP-likelihood` and `ProdReweight.reweight-cong`;
-- `PPP-joint` from `CondIID.∫-joint`, `PoissonKernel.PPPK-at` and `Product.∫-prod′`; `bayesPPP` is
-- `CoinPosterior.bayes`.  `LK` is abstract (comparing its unfolding does not finish in reasonable time): use `LK-at`.
module QBS.Inference.PoissonLikelihood where

open import Level using (lower)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⟨$⟩_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.CoproductParam using (copairΣ₂)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.ProdReweight using (module ProdReweight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.HalfLineNegExp using (module HalfLineNegExp)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.KernelScale using (module KernelScale)
open import QBS.Continuous.PoissonKernel using (module PoissonKernel)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.CoinPosterior using (module CoinPosterior)

module PoissonLikelihood (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; *-cong; setoid)
  open SetoidReasoning setoid
  open NegExp (lemOf lem₁) using (negExp; negExp-cong)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_; module C)
  open SFiniteStrong (lemOf lem₁) using (fixH; ∫ᴹ-σ)
  open SFiniteCommute (lemOf lem₁) using (fixH₂)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open Product (lemOf lem₁) using (prodPre; intR; intR-pt; ∫-prod′)
  open ProdReweight (lemOf lem₁) using (reweight-cong)
  open HalfLineNegExp lem₁ using (negExpH)
  open ListQ lem₁ using (Pow; ListQ; prodL)
  open ExpMeasure lem₁ using (ExpM)
  open PoissonProcess lem₁ using (PPP; L; PPP-likelihood)
  open KernelScale lem₁ using (_⊙_; ⊙-at)
  open PoissonKernel lem₁ using (PPPK; PPPK-at; PPP-cong)
  open CondIID lem₁ using (jointM; ∫-joint; inner)
  open CoinPosterior lem₁ using (posterior; bayes)
  open QBS
  open Hom

  ----------------------------------------------------------------------------
  -- the product ∏ᵢ g(θ , xᵢ), jointly in θ and the data

  private
    prodⁿK : ∀ {Θ X : QBS S} → Hom S (_×Q_ S Θ X) WQ → ∀ n → Hom S (_×Q_ S Θ (Pow X n)) WQ
    prodⁿK g zero = constW 1#
    prodⁿK {Θ} {X} g (suc n) = mulH (_∘H_ S g (pairQ S (fstQ S) (_∘H_ S (fstQ S) (sndQ S))))
      (_∘H_ S (prodⁿK g n) (pairQ S (fstQ S) (_∘H_ S (sndQ S) (sndQ S))))

    prodK : ∀ {Θ X : QBS S} → Hom S (_×Q_ S Θ X) WQ → Hom S (_×Q_ S Θ (ListQ X)) WQ
    prodK {Θ} {X} g = copairΣ₂ S {P = λ n → Pow X (lower n)} {C = Θ} (λ n → prodⁿK g (lower n))

    prodⁿK-at : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) θ n (p : ∣ Pow X n ∣) →
      map (prodⁿK g n) ⟨$⟩ (θ , p) ≈ map (prodL (fixH {Θ} {X} θ g)) ⟨$⟩ (Level.lift n , p)
    prodⁿK-at g θ zero p = refl
    prodⁿK-at g θ (suc n) (x , p) = *-cong refl (prodⁿK-at g θ n p)

    prodK-at : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) θ xs →
      map (prodK g) ⟨$⟩ (θ , xs) ≈ map (prodL (fixH {Θ} {X} θ g)) ⟨$⟩ xs
    prodK-at g θ (n , p) = prodⁿK-at g θ (lower n) p

  ----------------------------------------------------------------------------
  -- the likelihood

  -- `abstract`: comparing the unfolded likelihood cuts does not finish in reasonable time
  abstract
    LK : ∀ {Θ X : QBS S} → Hom S (_×Q_ S Θ X) WQ → C.Pre (XW X) → Hom S (_×Q_ S Θ (ListQ X)) WQ
    LK {Θ} {X} g ρ = mulH (_∘H_ S negExpH (_∘H_ S (intR {Θ} {X} ρ g) (fstQ S))) (prodK g)

  -- the mass of g · ρ is ∫ g dρ
  massP-reweight : ∀ {X : QBS S} (g : Hom S X WQ) (ρ : C.Pre (XW X)) → massP {X} (reweightPre {X} g ρ) ≈ ∫ᴹ {X} ρ g
  massP-reweight {X} g ρ = begin
    massP {X} (reweightPre {X} g ρ)       ≈⟨ ∫ᴹ-reweight {X} g ρ (constW 1#) ⟩
    ∫ᴹ {X} ρ (mulH {X} g (constW 1#))
      ≈⟨ ∫ᴹ-cong {X} ρ {mulH {X} g (constW 1#)} {g} (λ x → OmegaSemiring.*-identityʳ A _) ⟩
    ∫ᴹ {X} ρ g ∎

  private
    -- the expected number of points ∫ g(θ , ·) dρ, as the mass of the reweighted measure
    ν-mass : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) θ →
      map (intR {Θ} {X} ρ g) ⟨$⟩ θ ≈ ∫ᴹ {X} (reweightPre {X} (fixH {Θ} {X} θ g) ρ) (constW {X} 1#)
    ν-mass {Θ} {X} g ρ θ = trans (intR-pt {Θ} {X} ρ g θ) (sym (massP-reweight {X} (fixH {Θ} {X} θ g) ρ))

  abstract
    LK-at : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) θ xs →
      map (LK g ρ) ⟨$⟩ (θ , xs) ≈ map (L (fixH {Θ} {X} θ g) ρ) ⟨$⟩ xs
    LK-at g ρ θ xs = *-cong (negExp-cong (ν-mass g ρ θ)) (prodK-at g θ xs)

  -- the value written out
  LK-value : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) θ xs → map (LK g ρ) ⟨$⟩ (θ , xs) ≈
    negExp (∫ᴹ {X} ρ (fixH {Θ} {X} θ g)) * (map (prodL (fixH {Θ} {X} θ g)) ⟨$⟩ xs)
  LK-value {Θ} {X} g ρ θ xs = trans (LK-at g ρ θ xs)
    (*-cong (negExp-cong (massP-reweight {X} (fixH {Θ} {X} θ g) ρ)) refl)

  PPP-likelihoodK : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) θ → _≈ᴹ_ {ListQ X}
    (PPP (reweightPre {X} (fixH {Θ} {X} θ g) ρ)) (reweightPre {ListQ X} (fixH {Θ} {ListQ X} θ (LK g ρ)) (ExpM ρ))
  PPP-likelihoodK {Θ} {X} g ρ θ F = begin
    ∫ᴹ {ListQ X} (PPP (reweightPre {X} gθ ρ)) F               ≈⟨ PPP-likelihood gθ ρ F ⟩
    ∫ᴹ {ListQ X} (reweightPre {ListQ X} (L gθ ρ) (ExpM ρ)) F
      ≈⟨ reweight-cong {ListQ X} {L gθ ρ} {ℓ} (ExpM ρ) (λ xs → sym (LK-at g ρ θ xs)) F ⟩
    ∫ᴹ {ListQ X} (reweightPre {ListQ X} ℓ (ExpM ρ)) F ∎
    where
      gθ = fixH {Θ} {X} θ g
      ℓ = fixH {Θ} {ListQ X} θ (LK g ρ)

  PPPK-likelihood : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) θ → _≈ᴹ_ {ListQ X}
    (map (PPPK (g ⊙ ρ)) ⟨$⟩ θ) (reweightPre {ListQ X} (fixH {Θ} {ListQ X} θ (LK g ρ)) (ExpM ρ))
  PPPK-likelihood {Θ} {X} g ρ θ F = begin
    ∫ᴹ {ListQ X} (map (PPPK (g ⊙ ρ)) ⟨$⟩ θ) F            ≈⟨ PPPK-at (g ⊙ ρ) θ F ⟩
    ∫ᴹ {ListQ X} (PPP (map (g ⊙ ρ) ⟨$⟩ θ)) F             ≈⟨ PPP-cong {X} (⊙-at g ρ θ) F ⟩
    ∫ᴹ {ListQ X} (PPP (reweightPre {X} (fixH {Θ} {X} θ g) ρ)) F  ≈⟨ PPP-likelihoodK g ρ θ F ⟩
    ∫ᴹ {ListQ X} (reweightPre {ListQ X} (fixH {Θ} {ListQ X} θ (LK g ρ)) (ExpM ρ)) F ∎

  ----------------------------------------------------------------------------
  -- the joint law of parameter and data

  private
    inner-LK : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) (F : Hom S (_×Q_ S Θ (ListQ X)) WQ) θ →
      map (inner (PPPK (g ⊙ ρ)) F) ⟨$⟩ θ ≈ map (intR {Θ} {ListQ X} (ExpM ρ) (mulH (LK g ρ) F)) ⟨$⟩ θ
    inner-LK {Θ} {X} g ρ F θ = begin
      map (inner (PPPK (g ⊙ ρ)) F) ⟨$⟩ θ       ≈⟨ ∫ᴹ-σ {Θ} {ListQ X} θ m F ⟩
      ∫ᴹ {ListQ X} m Fθ                         ≈⟨ PPPK-likelihood g ρ θ Fθ ⟩
      ∫ᴹ {ListQ X} (reweightPre {ListQ X} ℓ (ExpM ρ)) Fθ   ≈⟨ ∫ᴹ-reweight {ListQ X} ℓ (ExpM ρ) Fθ ⟩
      ∫ᴹ {ListQ X} (ExpM ρ) (mulH {ListQ X} ℓ Fθ)
        ≈⟨ ∫ᴹ-cong {ListQ X} (ExpM ρ) {mulH {ListQ X} ℓ Fθ} {fixH {Θ} {ListQ X} θ (mulH (LK g ρ) F)} (λ _ → refl) ⟩
      ∫ᴹ {ListQ X} (ExpM ρ) (fixH {Θ} {ListQ X} θ (mulH (LK g ρ) F))
        ≈⟨ sym (intR-pt {Θ} {ListQ X} (ExpM ρ) (mulH (LK g ρ) F) θ) ⟩
      map (intR {Θ} {ListQ X} (ExpM ρ) (mulH (LK g ρ) F)) ⟨$⟩ θ ∎
      where
        m = map (PPPK (g ⊙ ρ)) ⟨$⟩ θ
        Fθ = fixH {Θ} {ListQ X} θ F
        ℓ = fixH {Θ} {ListQ X} θ (LK g ρ)

  PPP-joint : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) (π : C.Pre (XW Θ)) →
    _≈ᴹ_ {_×Q_ S Θ (ListQ X)} (jointM π (PPPK (g ⊙ ρ)))
      (reweightPre {_×Q_ S Θ (ListQ X)} (LK g ρ) (prodPre {Θ} {ListQ X} π (ExpM ρ)))
  PPP-joint {Θ} {X} g ρ π F = begin
    ∫ᴹ {Ω} (jointM π (PPPK (g ⊙ ρ))) F        ≈⟨ ∫-joint π (PPPK (g ⊙ ρ)) F ⟩
    ∫ᴹ {Θ} π (inner (PPPK (g ⊙ ρ)) F)
      ≈⟨ ∫ᴹ-cong {Θ} π {inner (PPPK (g ⊙ ρ)) F} {intR {Θ} {ListQ X} (ExpM ρ) G} (inner-LK g ρ F) ⟩
    ∫ᴹ {Θ} π (intR {Θ} {ListQ X} (ExpM ρ) G)  ≈⟨ sym (∫-prod′ {Θ} {ListQ X} π (ExpM ρ) G) ⟩
    ∫ᴹ {Ω} m G                               ≈⟨ sym (∫ᴹ-reweight {Ω} (LK g ρ) m F) ⟩
    ∫ᴹ {Ω} (reweightPre {Ω} (LK g ρ) m) F ∎
    where
      Ω = _×Q_ S Θ (ListQ X)
      G = mulH {Ω} (LK g ρ) F
      m = prodPre {Θ} {ListQ X} π (ExpM ρ)

  ----------------------------------------------------------------------------
  -- Bayes' rule at fixed data

  -- the likelihood θ ↦ LK g ρ (θ , xs) of the data xs
  likAt : ∀ {Θ X : QBS S} → Hom S (_×Q_ S Θ X) WQ → C.Pre (XW X) → ∣ ListQ X ∣ → Hom S Θ WQ
  likAt {Θ} {X} g ρ xs = fixH₂ {Θ} {ListQ X} xs (LK g ρ)

  likAt-at : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) xs θ →
    map (likAt g ρ xs) ⟨$⟩ θ ≈ map (L (fixH {Θ} {X} θ g) ρ) ⟨$⟩ xs
  likAt-at g ρ xs θ = LK-at g ρ θ xs

  posteriorPPP : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) xs (p : C.Pre Θ) n →
    ∫ᴹ {Θ} (ιPre {Θ} p) (likAt g ρ xs) * n ≈ 1# → C.Pre Θ
  posteriorPPP g ρ xs p n h = posterior (likAt g ρ xs) p n h

  bayesPPP : ∀ {Θ X : QBS S} (g : Hom S (_×Q_ S Θ X) WQ) (ρ : C.Pre (XW X)) xs (p : C.Pre Θ) n
    (h : ∫ᴹ {Θ} (ιPre {Θ} p) (likAt g ρ xs) * n ≈ 1#) (f : Hom S Θ WQ) →
    ∫ᴹ {Θ} (ιPre {Θ} (posteriorPPP g ρ xs p n h)) f ≈ n * ∫ᴹ {Θ} (ιPre {Θ} p) (mulH {Θ} (likAt g ρ xs) f)
  bayesPPP g ρ xs p n h f = bayes (likAt g ρ xs) p n h f
