{-# OPTIONS --safe --without-K #-}

-- Splitting the Poisson process (plan 08, item 73).  For any s-finite μ on X and ν on Y (no bound on the mass), with
-- `part : ListQ (X + Y) ⇒ ListQ X × ListQ Y` separating a sequence by side (`ListSplit`):
--   * `ExpM-split`: part₊ (ExpM (μ ⊕ ν)) ≈ᴹ ExpM μ ⊗ ExpM ν;
--   * `PPP-split`: part₊ (PPP (μ ⊕ ν)) ≈ᴹ PPP μ ⊗ PPP ν.
-- Both are equalities of measures: they hold for every test, with no symmetry.  At infinite mass both sides of
-- `PPP-split` are the zero measure.
-- Route: `ExpSplit.split-sum` with S F n = ∫ F(part zs) d(layer (μ ⊕ ν) n) and a F i j = ∫ F d(layer μ i ⊗ layer ν j);
-- its step is `ExpFirst.layer-cons` for μ ⊕ ν, `SumMeasure.∫-⊕`, the induction hypothesis at the test F(x ∷ xs , ys)
-- (resp. F(xs , y ∷ ys)), and `ExpFirstProd.layer-cons-⊗` (the second side after `∫-swap`).  Then `∫ᴹ-sum` and
-- `SumMeasure.∫-prod-sum`; for `PPP`, `SumMeasure.massP-⊕`, `NegExpAdd.negExp-⊕` and `ProdReweight.prod-scale`.
module QBS.Continuous.PoissonSplit where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Colimits using (_+Q_)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.Cauchy using (module Cauchy)
open import QBS.Analysis.ExpSplit using (module ExpSplit)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.NegExpAdd using (module NegExpAdd)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ProdReweight using (module ProdReweight)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.ExpFirst using (module ExpFirst)
open import QBS.Continuous.SumMeasure using (module SumMeasure)
open import QBS.Continuous.ListSplit using (module ListSplit)
open import QBS.Continuous.ExpFirstProd using (module ExpFirstProd)

module PoissonSplit (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _+_; _*_; refl; sym; trans; +-cong; *-cong; setoid) renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Series A using (∑ᶠ)
  open Exp A using (natE)
  open Cauchy A using (diag)
  open ExpSplit A (EL.qinvC (lemOf lem₁)) (EL.inv-ok (lemOf lem₁)) using (split-sum; diag-cong)
  open NegExp (lemOf lem₁) using (negExp; negExp-cong)
  open NegExpAdd (lemOf lem₁) using (negExp-⊕)
  open Weights (lemOf lem₁) using (WQ)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale; ∫ᴹ-sum)
  open SFiniteStrong (lemOf lem₁) using (fixH)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open Product (lemOf lem₁) using (prodPre; ∫-prod′; intR; intR-pt)
  open ProdReweight (lemOf lem₁) using (prod-scale)
  open ListQ lem₁ using (ListQ; consH; nilH)
  open ExpMeasure lem₁ using (ExpM; layer)
  open PoissonProcess lem₁ using (PPP; PPP-∫)
  open ExpFirst lem₁ using (consInt; consInt-pt; layer-cons)
  open SumMeasure lem₁ using (_⊕ᴹ_; inlQ; inrQ; ∫-⊕; massP-⊕; ∫-prod-sum)
  open ListSplit lem₁ using (LL; consX; consY; part; part-consˡ; part-consʳ)
  open ExpFirstProd lem₁ using (∫-layer-zero-pt; ∫-swap; consˡ; layer-cons-⊗; diagT; diagT-at; ∫-diagT)
  open QBS
  open Hom

  module _ {X Y : QBS S} (μ : C.Pre (XW X)) (ν : C.Pre (XW Y)) where

    private
      XY = _+Q_ S X Y
      LX = ListQ X
      LY = ListQ Y
      L2 = LL X Y
      ρ = μ ⊕ᴹ ν

      -- the two arrays of the recurrence
      Sq : Hom S L2 WQ → ℕ → ∣A∣
      Sq F n = ∫ᴹ {ListQ XY} (layer ρ n) (_∘H_ S F part)

      pr : ℕ → ℕ → C.Pre (XW L2)
      pr i j = prodPre (layer μ i) (layer ν j)

      a : Hom S L2 WQ → ℕ → ℕ → ∣A∣
      a F i j = ∫ᴹ {L2} (pr i j) F

      zero-ok : ∀ F → Sq F 0 ≈ a F 0 0
      zero-ok F = begin
        Sq F 0                                    ≈⟨ ∫-layer-zero-pt ρ (_∘H_ S F part) ⟩
        map F ⟨$⟩ (nx , ny)                       ≈⟨ sym (∫-layer-zero-pt ν (fixH {LX} {LY} nx F)) ⟩
        ∫ᴹ {LY} (layer ν 0) (fixH {LX} {LY} nx F)   ≈⟨ sym (intR-pt (layer ν 0) F nx) ⟩
        map (intR (layer ν 0) F) ⟨$⟩ nx           ≈⟨ sym (∫-layer-zero-pt μ (intR (layer ν 0) F)) ⟩
        ∫ᴹ {LX} (layer μ 0) (intR (layer ν 0) F)    ≈⟨ sym (∫-prod′ (layer μ 0) (layer ν 0) F) ⟩
        a F 0 0 ∎
        where
          nx = map (nilH {X}) ⟨$⟩ tt
          ny = map (nilH {Y}) ⟨$⟩ tt

      module Step (n : ℕ) (IH : ∀ F → Sq F n ≈ diag (a F) n 0) (F : Hom S L2 WQ) where

        c : Hom S XY WQ
        c = consInt (layer ρ n) (_∘H_ S F part)

        -- the first point on the left
        GX : Hom S (_×Q_ S X L2) WQ
        GX = _∘H_ S F consX

        aX : ℕ → ℕ → Hom S X WQ
        aX i j = intR {X} {L2} (pr i j) GX

        ptX : ∀ x → map (_∘H_ S c inlQ) ⟨$⟩ x ≈ map (diagT aX n 0) ⟨$⟩ x
        ptX x = begin
          map c ⟨$⟩ (inj₁ x)                      ≈⟨ consInt-pt (layer ρ n) (_∘H_ S F part) (inj₁ x) ⟩
          ∫ᴹ {ListQ XY} (layer ρ n) Hz
            ≈⟨ ∫ᴹ-cong {ListQ XY} (layer ρ n) {Hz} {_∘H_ S Fx part} (λ zs → Func.cong (map F) (part-consˡ x zs)) ⟩
          Sq Fx n                                 ≈⟨ IH Fx ⟩
          diag (a Fx) n 0                         ≈⟨ diag-cong n 0 (λ i j _ → sym (intR-pt (pr i j) GX x)) ⟩
          diag (λ i j → map (aX i j) ⟨$⟩ x) n 0   ≈⟨ sym (diagT-at aX n 0 x) ⟩
          map (diagT aX n 0) ⟨$⟩ x ∎
          where
            Fx = fixH {X} {L2} x GX
            Hz = fixH {XY} {ListQ XY} (inj₁ x) (_∘H_ S (_∘H_ S F part) consH)

        firstX : ∀ i j → ∫ᴹ {X} μ (aX i j) ≈ natE (suc i) * a F (suc i) j
        firstX i j = begin
          ∫ᴹ {X} μ (aX i j)                              ≈⟨ sym (∫-prod′ μ (pr i j) GX) ⟩
          ∫ᴹ {_×Q_ S X L2} (prodPre μ (pr i j)) GX       ≈⟨ sym (layer-cons-⊗ μ (layer ν j) i F) ⟩
          natE (suc i) * a F (suc i) j ∎

        sideX : ∫ᴹ {X} μ (_∘H_ S c inlQ) ≈ diag (λ i j → natE (suc i) * a F (suc i) j) n 0
        sideX = begin
          ∫ᴹ {X} μ (_∘H_ S c inlQ)                 ≈⟨ ∫ᴹ-cong {X} μ {_∘H_ S c inlQ} {diagT aX n 0} ptX ⟩
          ∫ᴹ {X} μ (diagT aX n 0)                  ≈⟨ ∫-diagT aX μ n 0 ⟩
          diag (λ i j → ∫ᴹ {X} μ (aX i j)) n 0     ≈⟨ diag-cong n 0 (λ i j _ → firstX i j) ⟩
          diag (λ i j → natE (suc i) * a F (suc i) j) n 0 ∎

        -- the first point on the right
        GY : Hom S (_×Q_ S Y L2) WQ
        GY = _∘H_ S F consY

        aY : ℕ → ℕ → Hom S Y WQ
        aY i j = intR {Y} {L2} (pr i j) GY

        ptY : ∀ y → map (_∘H_ S c inrQ) ⟨$⟩ y ≈ map (diagT aY n 0) ⟨$⟩ y
        ptY y = begin
          map c ⟨$⟩ (inj₂ y)                      ≈⟨ consInt-pt (layer ρ n) (_∘H_ S F part) (inj₂ y) ⟩
          ∫ᴹ {ListQ XY} (layer ρ n) Hz
            ≈⟨ ∫ᴹ-cong {ListQ XY} (layer ρ n) {Hz} {_∘H_ S Fy part} (λ zs → Func.cong (map F) (part-consʳ y zs)) ⟩
          Sq Fy n                                 ≈⟨ IH Fy ⟩
          diag (a Fy) n 0                         ≈⟨ diag-cong n 0 (λ i j _ → sym (intR-pt (pr i j) GY y)) ⟩
          diag (λ i j → map (aY i j) ⟨$⟩ y) n 0   ≈⟨ sym (diagT-at aY n 0 y) ⟩
          map (diagT aY n 0) ⟨$⟩ y ∎
          where
            Fy = fixH {Y} {L2} y GY
            Hz = fixH {XY} {ListQ XY} (inj₂ y) (_∘H_ S (_∘H_ S F part) consH)

        -- the same test with the two sequences in the other order, after consing on the right
        Fs : Hom S (_×Q_ S LY LX) WQ
        Fs = _∘H_ S F (pairQ S (sndQ S) (fstQ S))

        G′ : Hom S (_×Q_ S Y (_×Q_ S LY LX)) WQ
        G′ = _∘H_ S Fs (consˡ {Y} {LX})

        qY : ℕ → ℕ → C.Pre (XW (_×Q_ S LY LX))
        qY i j = prodPre (layer ν j) (layer μ i)

        backY : ∀ i j y → map (intR (qY i j) G′) ⟨$⟩ y ≈ map (aY i j) ⟨$⟩ y
        backY i j y = begin
          map (intR (qY i j) G′) ⟨$⟩ y                      ≈⟨ intR-pt (qY i j) G′ y ⟩
          ∫ᴹ {_×Q_ S LY LX} (qY i j) Gy                     ≈⟨ ∫-swap (layer ν j) (layer μ i) Gy ⟩
          ∫ᴹ {L2} (pr i j) Gs                               ≈⟨ ∫ᴹ-cong {L2} (pr i j) {Gs} {fixH {Y} {L2} y GY} (λ _ → refl) ⟩
          ∫ᴹ {L2} (pr i j) (fixH {Y} {L2} y GY)             ≈⟨ sym (intR-pt (pr i j) GY y) ⟩
          map (aY i j) ⟨$⟩ y ∎
          where
            Gy = fixH {Y} {_×Q_ S LY LX} y G′
            Gs : Hom S L2 WQ
            Gs = _∘H_ S Gy (pairQ S (sndQ S) (fstQ S))

        firstY : ∀ i j → ∫ᴹ {Y} ν (aY i j) ≈ natE (suc j) * a F i (suc j)
        firstY i j = sym (begin
          natE (suc j) * a F i (suc j)                      ≈⟨ *-cong refl (∫-swap (layer μ i) (layer ν (suc j)) F) ⟩
          natE (suc j) * ∫ᴹ {_×Q_ S LY LX} (prodPre (layer ν (suc j)) (layer μ i)) Fs
            ≈⟨ layer-cons-⊗ ν (layer μ i) j Fs ⟩
          ∫ᴹ {_×Q_ S Y (_×Q_ S LY LX)} (prodPre ν (qY i j)) G′   ≈⟨ ∫-prod′ ν (qY i j) G′ ⟩
          ∫ᴹ {Y} ν (intR (qY i j) G′)                        ≈⟨ ∫ᴹ-cong {Y} ν {intR (qY i j) G′} {aY i j} (backY i j) ⟩
          ∫ᴹ {Y} ν (aY i j) ∎)

        sideY : ∫ᴹ {Y} ν (_∘H_ S c inrQ) ≈ diag (λ i j → natE (suc j) * a F i (suc j)) n 0
        sideY = begin
          ∫ᴹ {Y} ν (_∘H_ S c inrQ)                 ≈⟨ ∫ᴹ-cong {Y} ν {_∘H_ S c inrQ} {diagT aY n 0} ptY ⟩
          ∫ᴹ {Y} ν (diagT aY n 0)                  ≈⟨ ∫-diagT aY ν n 0 ⟩
          diag (λ i j → ∫ᴹ {Y} ν (aY i j)) n 0     ≈⟨ diag-cong n 0 (λ i j _ → firstY i j) ⟩
          diag (λ i j → natE (suc j) * a F i (suc j)) n 0 ∎

        step : natE (suc n) * Sq F (suc n) ≈
          diag (λ i j → natE (suc i) * a F (suc i) j) n 0 + diag (λ i j → natE (suc j) * a F i (suc j)) n 0
        step = begin
          natE (suc n) * Sq F (suc n)                       ≈⟨ layer-cons ρ n (_∘H_ S F part) ⟩
          ∫ᴹ {XY} ρ c                                       ≈⟨ ∫-⊕ μ ν c ⟩
          ∫ᴹ {X} μ (_∘H_ S c inlQ) + ∫ᴹ {Y} ν (_∘H_ S c inrQ)   ≈⟨ +-cong sideX sideY ⟩
          diag (λ i j → natE (suc i) * a F (suc i) j) n 0 + diag (λ i j → natE (suc j) * a F i (suc j)) n 0 ∎

    ExpM-split : _≈ᴹ_ {L2} (mapM {ListQ XY} {L2} part (ExpM ρ)) (prodPre (ExpM μ) (ExpM ν))
    ExpM-split F = begin
      ∫ᴹ {L2} (mapM {ListQ XY} {L2} part (ExpM ρ)) F    ≈⟨ ∫ᴹ-map {ListQ XY} {L2} part (ExpM ρ) F ⟩
      ∫ᴹ {ListQ XY} (ExpM ρ) (_∘H_ S F part)            ≈⟨ ∫ᴹ-sum {ListQ XY} (layer ρ) (_∘H_ S F part) ⟩
      ∑ᶠ (Sq F)                                         ≈⟨ split-sum Sq a zero-ok (λ n IH G → Step.step n IH G) F ⟩
      ∑ᶠ (λ i → ∑ᶠ (a F i))                             ≈⟨ sym (∫-prod-sum (layer μ) (layer ν) F) ⟩
      ∫ᴹ {L2} (prodPre (ExpM μ) (ExpM ν)) F ∎

    PPP-split : _≈ᴹ_ {L2} (mapM {ListQ XY} {L2} part (PPP ρ)) (prodPre (PPP μ) (PPP ν))
    PPP-split F = begin
      ∫ᴹ {L2} (mapM {ListQ XY} {L2} part (PPP ρ)) F     ≈⟨ ∫ᴹ-map {ListQ XY} {L2} part (PPP ρ) F ⟩
      ∫ᴹ {ListQ XY} (PPP ρ) (_∘H_ S F part)             ≈⟨ PPP-∫ ρ (_∘H_ S F part) ⟩
      negExp (massP {XY} ρ) * ∫ᴹ {ListQ XY} (ExpM ρ) (_∘H_ S F part)
        ≈⟨ *-cong (trans (negExp-cong (massP-⊕ μ ν)) (negExp-⊕ mX mY))
             (trans (sym (∫ᴹ-map {ListQ XY} {L2} part (ExpM ρ) F)) (ExpM-split F)) ⟩
      (negExp mX * negExp mY) * ∫ᴹ {L2} E F             ≈⟨ sym (∫ᴹ-scale {L2} (negExp mX * negExp mY) E F) ⟩
      ∫ᴹ {L2} (scalePre {L2} (negExp mX * negExp mY) E) F
        ≈⟨ sym (prod-scale (negExp mX) (negExp mY) (ExpM μ) (ExpM ν) F) ⟩
      ∫ᴹ {L2} (prodPre (PPP μ) (PPP ν)) F ∎
      where
        mX = massP {X} μ
        mY = massP {Y} ν
        E = prodPre (ExpM μ) (ExpM ν)
