{-# OPTIONS --safe --without-K #-}

-- The coproduct of two s-finite measures, and two facts on product measures (plan 08, item 73).  For s-finite μ on X
-- and ν on Y:
--   * `_⊕ᴹ_`, the measure μ ⊕ ν on X + Y, with `∫-⊕`: ∫ F d(μ ⊕ ν) ≈ ∫ F(inl x) dμ + ∫ F(inr y) dν, and
--     `massP-⊕`: its mass is μ(X) + ν(Y);  `⊕-cong`;
--   * `∫-prod-sum`: the product of two countable sums is the double sum of the products;
--   * `∫-prod-assoc`: (μ ⊗ λ) ⊗ τ ≈ μ ⊗ (λ ⊗ τ).
-- Route: μ ⊕ ν is `SFiniteSum.sumPre` of the push-forwards along the injections, followed by zeros (`∫ᴹ-sum`,
-- `Series.∑ᶠ-shift`, `∑ᶠ-zero`); the product facts by `Product.∫-prod`, `∫-prod′`, with the inner integrals compared
-- pointwise (`intR-pt`).
module QBS.Continuous.SumMeasure where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ)
open import QBS.Colimits using (_+Q_; coproduct)
open import Categories.Object.Coproduct using (Coproduct)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.Product using (module Product)

module SumMeasure (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-identityʳ; zeroˡ; setoid)
    renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open Series A using (∑ᶠ; ∑ᶠ-cong; ∑ᶠ-shift; ∑ᶠ-zero)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (sumPre; ∫ᴹ-sum; scalePre; ∫ᴹ-scale)
  open SFiniteStrong (lemOf lem₁) using (fixH)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open Product (lemOf lem₁) using (prodPre; ∫-prod; ∫-prod′; intL; intR; intR-pt)
  open QBS
  open Hom

  ----------------------------------------------------------------------------
  -- the coproduct of two measures

  inlQ : ∀ {X Y : QBS S} → Hom S X (_+Q_ S X Y)
  inlQ {X} {Y} = Coproduct.i₁ (coproduct S {X} {Y})

  inrQ : ∀ {X Y : QBS S} → Hom S Y (_+Q_ S X Y)
  inrQ {X} {Y} = Coproduct.i₂ (coproduct S {X} {Y})

  private
    two : ∀ {X Y : QBS S} → C.Pre (XW X) → C.Pre (XW Y) → ℕ → C.Pre (XW (_+Q_ S X Y))
    two {X} {Y} μ ν zero = mapM {X} {_+Q_ S X Y} inlQ μ
    two {X} {Y} μ ν (suc zero) = mapM {Y} {_+Q_ S X Y} inrQ ν
    two {X} {Y} μ ν (suc (suc n)) = scalePre {_+Q_ S X Y} 0# (mapM {X} {_+Q_ S X Y} inlQ μ)

    ∑-two : ∀ (a : ℕ → ∣A∣) → (∀ n → a (suc (suc n)) ≈ 0#) → ∑ᶠ a ≈ a 0 + a 1
    ∑-two a z = begin
      ∑ᶠ a                                            ≈⟨ ∑ᶠ-shift a ⟩
      a 0 + ∑ᶠ (λ n → a (suc n))                      ≈⟨ +-cong refl (∑ᶠ-shift (λ n → a (suc n))) ⟩
      a 0 + (a 1 + ∑ᶠ (λ n → a (suc (suc n))))        ≈⟨ +-cong refl (+-cong refl (∑ᶠ-zero z)) ⟩
      a 0 + (a 1 + 0#)                                ≈⟨ +-cong refl (+-identityʳ _) ⟩
      a 0 + a 1 ∎

  abstract
    _⊕ᴹ_ : ∀ {X Y : QBS S} → C.Pre (XW X) → C.Pre (XW Y) → C.Pre (XW (_+Q_ S X Y))
    _⊕ᴹ_ {X} {Y} μ ν = sumPre {_+Q_ S X Y} (two μ ν)

    ∫-⊕ : ∀ {X Y : QBS S} (μ : C.Pre (XW X)) (ν : C.Pre (XW Y)) (F : Hom S (_+Q_ S X Y) WQ) →
      ∫ᴹ {_+Q_ S X Y} (μ ⊕ᴹ ν) F ≈ ∫ᴹ {X} μ (_∘H_ S F inlQ) + ∫ᴹ {Y} ν (_∘H_ S F inrQ)
    ∫-⊕ {X} {Y} μ ν F = begin
      ∫ᴹ {XY} (μ ⊕ᴹ ν) F                    ≈⟨ ∫ᴹ-sum {XY} (two μ ν) F ⟩
      ∑ᶠ (λ n → ∫ᴹ {XY} (two μ ν n) F)
        ≈⟨ ∑-two (λ n → ∫ᴹ {XY} (two μ ν n) F) (λ n → trans (∫ᴹ-scale {XY} 0# _ F) (zeroˡ _)) ⟩
      ∫ᴹ {XY} (two μ ν 0) F + ∫ᴹ {XY} (two μ ν 1) F
        ≈⟨ +-cong (∫ᴹ-map {X} {XY} inlQ μ F) (∫ᴹ-map {Y} {XY} inrQ ν F) ⟩
      ∫ᴹ {X} μ (_∘H_ S F inlQ) + ∫ᴹ {Y} ν (_∘H_ S F inrQ) ∎
      where
        XY : QBS S
        XY = _+Q_ S X Y

  massP-⊕ : ∀ {X Y : QBS S} (μ : C.Pre (XW X)) (ν : C.Pre (XW Y)) →
    massP {_+Q_ S X Y} (μ ⊕ᴹ ν) ≈ massP {X} μ + massP {Y} ν
  massP-⊕ {X} {Y} μ ν = trans (∫-⊕ μ ν (constW 1#))
    (+-cong (∫ᴹ-cong {X} μ {_∘H_ S (constW 1#) inlQ} {constW 1#} (λ _ → refl))
            (∫ᴹ-cong {Y} ν {_∘H_ S (constW 1#) inrQ} {constW 1#} (λ _ → refl)))

  ⊕-cong : ∀ {X Y : QBS S} {μ μ′ : C.Pre (XW X)} {ν ν′ : C.Pre (XW Y)} → _≈ᴹ_ {X} μ μ′ → _≈ᴹ_ {Y} ν ν′ →
    _≈ᴹ_ {_+Q_ S X Y} (μ ⊕ᴹ ν) (μ′ ⊕ᴹ ν′)
  ⊕-cong {μ = μ} {μ′} {ν} {ν′} e e′ F = trans (∫-⊕ μ ν F) (trans (+-cong (e _) (e′ _)) (sym (∫-⊕ μ′ ν′ F)))

  ----------------------------------------------------------------------------
  -- products of countable sums

  module _ {X Y : QBS S} (s : ℕ → C.Pre (XW X)) (t : ℕ → C.Pre (XW Y)) (g : Hom S (_×Q_ S X Y) WQ) where

    private
      XY = _×Q_ S X Y
      ss = sumPre {X} s
      tt′ = sumPre {Y} t

      inner : ∀ i → ∫ᴹ {XY} (prodPre (s i) tt′) g ≈ ∑ᶠ (λ j → ∫ᴹ {XY} (prodPre (s i) (t j)) g)
      inner i = begin
        ∫ᴹ {XY} (prodPre (s i) tt′) g                   ≈⟨ ∫-prod (s i) tt′ g ⟩
        ∫ᴹ {Y} tt′ (intL (s i) g)                       ≈⟨ ∫ᴹ-sum {Y} t (intL (s i) g) ⟩
        ∑ᶠ (λ j → ∫ᴹ {Y} (t j) (intL (s i) g))         ≈⟨ ∑ᶠ-cong (λ j → sym (∫-prod (s i) (t j) g)) ⟩
        ∑ᶠ (λ j → ∫ᴹ {XY} (prodPre (s i) (t j)) g) ∎

    ∫-prod-sum : ∫ᴹ {XY} (prodPre ss tt′) g ≈ ∑ᶠ (λ i → ∑ᶠ (λ j → ∫ᴹ {XY} (prodPre (s i) (t j)) g))
    ∫-prod-sum = begin
      ∫ᴹ {XY} (prodPre ss tt′) g                        ≈⟨ ∫-prod′ ss tt′ g ⟩
      ∫ᴹ {X} ss (intR tt′ g)                            ≈⟨ ∫ᴹ-sum {X} s (intR tt′ g) ⟩
      ∑ᶠ (λ i → ∫ᴹ {X} (s i) (intR tt′ g))              ≈⟨ ∑ᶠ-cong (λ i → sym (∫-prod′ (s i) tt′ g)) ⟩
      ∑ᶠ (λ i → ∫ᴹ {XY} (prodPre (s i) tt′) g)          ≈⟨ ∑ᶠ-cong inner ⟩
      ∑ᶠ (λ i → ∑ᶠ (λ j → ∫ᴹ {XY} (prodPre (s i) (t j)) g)) ∎

  ----------------------------------------------------------------------------
  -- associativity of ⊗

  module _ {X Y Z : QBS S} where

    private
      YZ = _×Q_ S Y Z
      XY = _×Q_ S X Y

    assocQ : Hom S (_×Q_ S X YZ) (_×Q_ S XY Z)
    assocQ = pairQ S (pairQ S (fstQ S) (_∘H_ S (fstQ S) (sndQ S))) (_∘H_ S (sndQ S) (sndQ S))

    module _ (μ : C.Pre (XW X)) (l : C.Pre (XW Y)) (τ : C.Pre (XW Z)) (H : Hom S (_×Q_ S XY Z) WQ) where

      private
        G = _∘H_ S H assocQ

        at-y : ∀ x y → map (intR τ (fixH {X} {YZ} x G)) ⟨$⟩ y ≈ map (fixH {X} {Y} x (intR τ H)) ⟨$⟩ y
        at-y x y = begin
          map (intR τ (fixH {X} {YZ} x G)) ⟨$⟩ y            ≈⟨ intR-pt τ (fixH {X} {YZ} x G) y ⟩
          ∫ᴹ {Z} τ (fixH {Y} {Z} y (fixH {X} {YZ} x G))
            ≈⟨ ∫ᴹ-cong {Z} τ {fixH {Y} {Z} y (fixH {X} {YZ} x G)} {fixH {XY} {Z} (x , y) H} (λ _ → refl) ⟩
          ∫ᴹ {Z} τ (fixH {XY} {Z} (x , y) H)                ≈⟨ sym (intR-pt τ H (x , y)) ⟩
          map (fixH {X} {Y} x (intR τ H)) ⟨$⟩ y ∎

        at-x : ∀ x → map (intR l (intR τ H)) ⟨$⟩ x ≈ map (intR (prodPre l τ) G) ⟨$⟩ x
        at-x x = begin
          map (intR l (intR τ H)) ⟨$⟩ x                     ≈⟨ intR-pt l (intR τ H) x ⟩
          ∫ᴹ {Y} l (fixH {X} {Y} x (intR τ H))
            ≈⟨ ∫ᴹ-cong {Y} l {fixH {X} {Y} x (intR τ H)} {intR τ (fixH {X} {YZ} x G)} (λ y → sym (at-y x y)) ⟩
          ∫ᴹ {Y} l (intR τ (fixH {X} {YZ} x G))             ≈⟨ sym (∫-prod′ l τ (fixH {X} {YZ} x G)) ⟩
          ∫ᴹ {YZ} (prodPre l τ) (fixH {X} {YZ} x G)         ≈⟨ sym (intR-pt (prodPre l τ) G x) ⟩
          map (intR (prodPre l τ) G) ⟨$⟩ x ∎

      ∫-prod-assoc : ∫ᴹ {_×Q_ S XY Z} (prodPre (prodPre μ l) τ) H ≈ ∫ᴹ {_×Q_ S X YZ} (prodPre μ (prodPre l τ)) G
      ∫-prod-assoc = begin
        ∫ᴹ {_×Q_ S XY Z} (prodPre (prodPre μ l) τ) H     ≈⟨ ∫-prod′ (prodPre μ l) τ H ⟩
        ∫ᴹ {XY} (prodPre μ l) (intR τ H)                 ≈⟨ ∫-prod′ μ l (intR τ H) ⟩
        ∫ᴹ {X} μ (intR l (intR τ H))
          ≈⟨ ∫ᴹ-cong {X} μ {intR l (intR τ H)} {intR (prodPre l τ) G} at-x ⟩
        ∫ᴹ {X} μ (intR (prodPre l τ) G)                  ≈⟨ sym (∫-prod′ μ (prodPre l τ) G) ⟩
        ∫ᴹ {_×Q_ S X YZ} (prodPre μ (prodPre l τ)) G ∎
