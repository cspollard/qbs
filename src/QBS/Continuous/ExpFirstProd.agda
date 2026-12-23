{-# OPTIONS --safe --without-K #-}

-- Taking off the first point under a product, and finite sums over an antidiagonal of tests (plan 08, item 73):
--   * `∫-layer-zero-pt`: ∫ H d(layer μ 0) ≈ H(nil);
--   * `layer-cons-⊗`: (n+1) · ∫ F d(layer μ (n+1) ⊗ τ) ≈ ∫ F(x ∷ xs , z) d(μ ⊗ (layer μ n ⊗ τ)), for any s-finite τ, with
--     `consˡ : (x , (xs , z)) ↦ (x ∷ xs , z)`;
--   * `∫-swap`: ∫ g d(s ⊗ t) ≈ ∫ g(y , x) d(t ⊗ s);
--   * `diagT g n m`, the test ∑_{i+j=n+m, j≥m} gᵢⱼ, with its values (`diagT-at`) and integrals (`∫-diagT`).
-- Route: `layer-cons-⊗` from `Product.∫-prod` (integrate z last), `ExpFirst.layer-cons` pointwise in z, and
-- `SumMeasure.∫-prod-assoc`; the swap is `ProdMap.swapM`; `diagT` follows the recursion of `Cauchy.diag`.
module QBS.Continuous.ExpFirstProd where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Unit.Polymorphic.Base using (tt)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.Cauchy using (module Cauchy)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteCommute using (module SFiniteCommute)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ProdMap using (module ProdMap)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.ExpFirst using (module ExpFirst)
open import QBS.Continuous.SumMeasure using (module SumMeasure)

module ExpFirstProd (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _*_; 1#; refl; sym; trans; +-cong; *-cong; *-identityˡ; setoid)
    renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Exp A using (natE)
  open Cauchy A using (diag)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; ∫ᴹ-η; mapM; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open SFiniteStrong (lemOf lem₁) using (fixH)
  open SFiniteCommute (lemOf lem₁) using (fixH₂)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open FinProd lem₁ using (prodⁿ)
  open Product (lemOf lem₁) using (cmul; prodPre; ∫-prod; ∫-prod′; intL; intL-pt; intR; intR-pt)
  open ProdMap (lemOf lem₁) using (swapQ; swapM)
  open ListQ lem₁ using (Pow; ListQ; inj; nilH; consH)
  open ExpMeasure lem₁ using (layer; layer-∫)
  open ExpFirst lem₁ using (consInt; layer-cons)
  open SumMeasure lem₁ using (assocQ; ∫-prod-assoc)
  open QBS
  open Hom

  ∫-layer-zero-pt : ∀ {X : QBS S} (μ : C.Pre (XW X)) (H : Hom S (ListQ X) WQ) →
    ∫ᴹ {ListQ X} (layer μ zero) H ≈ map H ⟨$⟩ (map (nilH {X}) ⟨$⟩ tt)
  ∫-layer-zero-pt {X} μ H = begin
    ∫ᴹ {ListQ X} (layer μ zero) H                                ≈⟨ layer-∫ μ zero H ⟩
    1# * ∫ᴹ {Pow X zero} (prodⁿ zero (λ _ → X) (λ _ → μ)) H₀     ≈⟨ *-identityˡ _ ⟩
    ∫ᴹ {Pow X zero} (prodⁿ zero (λ _ → X) (λ _ → μ)) H₀          ≈⟨ ∫ᴹ-η {Pow X zero} tt H₀ ⟩
    map H ⟨$⟩ (map (nilH {X}) ⟨$⟩ tt) ∎
    where H₀ = _∘H_ S {Pow X zero} {ListQ X} {WQ} H (inj zero)

  ∫-swap : ∀ {X Y : QBS S} (s : C.Pre (XW X)) (t : C.Pre (XW Y)) (g : Hom S (_×Q_ S X Y) WQ) →
    ∫ᴹ {_×Q_ S X Y} (prodPre s t) g ≈ ∫ᴹ {_×Q_ S Y X} (prodPre t s) (_∘H_ S g (swapQ {Y} {X}))
  ∫-swap {X} {Y} s t g = trans (sym (swapM {Y} {X} t s g)) (∫ᴹ-map {_×Q_ S Y X} {_×Q_ S X Y} swapQ (prodPre t s) g)

  ----------------------------------------------------------------------------
  -- the first point under a product

  -- (x , (xs , z)) ↦ (x ∷ xs , z)
  consˡ : ∀ {X Z : QBS S} → Hom S (_×Q_ S X (_×Q_ S (ListQ X) Z)) (_×Q_ S (ListQ X) Z)
  consˡ = pairQ S (_∘H_ S consH (pairQ S (fstQ S) (_∘H_ S (fstQ S) (sndQ S)))) (_∘H_ S (sndQ S) (sndQ S))

  module _{X Z : QBS S} (μ : C.Pre (XW X)) (τ : C.Pre (XW Z)) (n : ℕ) (F : Hom S (_×Q_ S (ListQ X) Z) WQ) where

    private
      LX = ListQ X
      s = layer μ n
      s′ = layer μ (suc n)

      H : Hom S (_×Q_ S (_×Q_ S X LX) Z) WQ
      H = _∘H_ S F (pairQ S (_∘H_ S consH (fstQ S)) (sndQ S))

      pt : ∀ z → natE (suc n) * (map (intL {LX} {Z} s′ F) ⟨$⟩ z) ≈ map (intL {_×Q_ S X LX} {Z} (prodPre μ s) H) ⟨$⟩ z
      pt z = begin
        natE (suc n) * (map (intL s′ F) ⟨$⟩ z)          ≈⟨ *-cong refl (intL-pt s′ F z) ⟩
        natE (suc n) * ∫ᴹ {LX} s′ Fz                    ≈⟨ layer-cons μ n Fz ⟩
        ∫ᴹ {X} μ (consInt s Fz)
          ≈⟨ ∫ᴹ-cong {X} μ {consInt s Fz} {intR {X} {LX} s Hz} (λ x → refl) ⟩
        ∫ᴹ {X} μ (intR {X} {LX} s Hz)                    ≈⟨ sym (∫-prod′ μ s Hz) ⟩
        ∫ᴹ {_×Q_ S X LX} (prodPre μ s) Hz               ≈⟨ sym (intL-pt (prodPre μ s) H z) ⟩
        map (intL (prodPre μ s) H) ⟨$⟩ z ∎
        where
          Fz = fixH₂ {LX} {Z} z F
          Hz = fixH₂ {_×Q_ S X LX} {Z} z H

    layer-cons-⊗ : natE (suc n) * ∫ᴹ {_×Q_ S LX Z} (prodPre s′ τ) F ≈
      ∫ᴹ {_×Q_ S X (_×Q_ S LX Z)} (prodPre μ (prodPre s τ)) (_∘H_ S F (consˡ {X} {Z}))
    layer-cons-⊗ = begin
      c * ∫ᴹ {_×Q_ S LX Z} (prodPre s′ τ) F             ≈⟨ *-cong refl (∫-prod s′ τ F) ⟩
      c * ∫ᴹ {Z} τ (intL s′ F)                          ≈⟨ sym (cmul τ c (intL s′ F)) ⟩
      ∫ᴹ {Z} τ (mulH (constW c) (intL s′ F))
        ≈⟨ ∫ᴹ-cong {Z} τ {mulH (constW c) (intL s′ F)} {intL (prodPre μ s) H} pt ⟩
      ∫ᴹ {Z} τ (intL (prodPre μ s) H)                   ≈⟨ sym (∫-prod (prodPre μ s) τ H) ⟩
      ∫ᴹ {_×Q_ S (_×Q_ S X LX) Z} (prodPre (prodPre μ s) τ) H   ≈⟨ ∫-prod-assoc μ s τ H ⟩
      ∫ᴹ {P} q (_∘H_ S H (assocQ {X} {LX} {Z}))
        ≈⟨ ∫ᴹ-cong {P} q {_∘H_ S H (assocQ {X} {LX} {Z})} {_∘H_ S F (consˡ {X} {Z})} (λ _ → refl) ⟩
      ∫ᴹ {P} q (_∘H_ S F (consˡ {X} {Z})) ∎
      where
        c = natE (suc n)
        P = _×Q_ S X (_×Q_ S LX Z)
        q = prodPre μ (prodPre s τ)

  ----------------------------------------------------------------------------
  -- the antidiagonal of tests

  module _ {Z : QBS S} (g : ℕ → ℕ → Hom S Z WQ) where

    diagT : ℕ → ℕ → Hom S Z WQ
    diagT zero m = g 0 m
    diagT (suc n) m = addX (g (suc n) m) (diagT n (suc m))

    diagT-at : ∀ n m z → map (diagT n m) ⟨$⟩ z ≈ diag (λ i j → map (g i j) ⟨$⟩ z) n m
    diagT-at zero m z = refl
    diagT-at (suc n) m z = +-cong refl (diagT-at n (suc m) z)

    ∫-diagT : ∀ (ρ : C.Pre (XW Z)) n m → ∫ᴹ {Z} ρ (diagT n m) ≈ diag (λ i j → ∫ᴹ {Z} ρ (g i j)) n m
    ∫-diagT ρ zero m = refl
    ∫-diagT ρ (suc n) m = trans (∫ᴹ-addX {Z} ρ (g (suc n) m) (diagT n (suc m))) (+-cong refl (∫-diagT ρ n (suc m)))
