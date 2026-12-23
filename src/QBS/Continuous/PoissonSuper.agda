{-# OPTIONS --safe --without-K #-}

-- Superposition of Poisson processes (plan 08, item 74).  For s-finite μ, ν on the same X, at any mass:
--   * `SymT F`: the test F on sequences is invariant under swapping two adjacent entries,
--     F(ps ++ x ∷ y ∷ zs) ≈ F(ps ++ y ∷ x ∷ zs) (`sumL-sym`, `prodL-sym`: sums and products over a sequence are);
--   * `μ +ᴹ ν`, the sum of two measures (`∫-+ᴹ`, `massP-+`);
--   * `ExpM-super`: ∫ F d(ExpM (μ + ν)) ≈ ∫ F(xs ++ ys) d(ExpM μ ⊗ ExpM ν) for symmetric F;
--   * `PPP-super`: the same for `PPP`.
-- It is false for general tests: a sequence under `ExpM (μ + ν)` has the points of μ and of ν in every order, while
-- xs ++ ys lists those of μ first.  For μ = δ_a, ν = δ_b and F the indicator of the sequence (b , a), the left side is
-- 1/2 and the right side 0.
-- Route: μ + ν is ∇₊(μ ⊕ ν), so `ExpMeasure.ExpM-map` and `PoissonSplit.ExpM-split`; for symmetric F,
-- F(∇ zs) ≈ F(fst (part zs) ++ snd (part zs)) by induction on zs, moving a point of ν past those of μ (`move`).
-- Adjacent swaps (rather than all permutations) make the condition pass to F(x ∷ ·) by computation.
module QBS.Continuous.PoissonSuper where

open import Level using (lift; lower)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Colimits using (_+Q_; copair)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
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
open import QBS.Continuous.PoissonSum using (module PoissonSum)
open import QBS.Continuous.SumMeasure using (module SumMeasure)
open import QBS.Continuous.ListSplit using (module ListSplit)
open import QBS.Continuous.PoissonSplit using (module PoissonSplit)

module PoissonSuper (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _+_; _*_; refl; sym; trans; +-cong; *-cong; *-assoc; *-comm; +-assoc; +-comm; setoid)
    renaming (Carrier to ∣A∣)
  open NegExp (lemOf lem₁) using (negExp; negExp-cong)
  open NegExpAdd (lemOf lem₁) using (negExp-⊕)
  open Weights (lemOf lem₁) using (WQ)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
  open SFiniteStrong (lemOf lem₁) using (fixH)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open Product (lemOf lem₁) using (prodPre)
  open ProdReweight (lemOf lem₁) using (prod-scale)
  open ListQ lem₁ using (Pow; ListQ; nilH; consH; _++_; mapL; prodL; prodL-++; prodL-cons)
  open ExpMeasure lem₁ using (ExpM; ExpM-map)
  open PoissonProcess lem₁ using (PPP; PPP-∫)
  open PoissonSum lem₁ using (sumL; sumL-++; sumL-cons)
  open SumMeasure lem₁ using (_⊕ᴹ_; inlQ; inrQ; ∫-⊕; massP-⊕)
  open ListSplit lem₁ using (LL; part)
  open PoissonSplit lem₁ using (ExpM-split)
  open QBS
  open Hom

  module _ {X : QBS S} where

    private
      LX = ListQ X
      XX = _+Q_ S X X

      _∷_ : ∣ X ∣ → ∣ LX ∣ → ∣ LX ∣
      x ∷ xs = map (consH {X}) ⟨$⟩ (x , xs)

      _⧺_ : ∣ LX ∣ → ∣ LX ∣ → ∣ LX ∣
      xs ⧺ ys = map (_++_ {X}) ⟨$⟩ (xs , ys)

    SymT : Hom S LX WQ → Set₁
    SymT F = ∀ (ps : ∣ LX ∣) (x y : ∣ X ∣) (zs : ∣ LX ∣) →
      map F ⟨$⟩ (ps ⧺ (x ∷ (y ∷ zs))) ≈ map F ⟨$⟩ (ps ⧺ (y ∷ (x ∷ zs)))

    ----------------------------------------------------------------------------
    -- sums and products are symmetric

    sumL-sym : ∀ (g : Hom S X WQ) → SymT (sumL g)
    sumL-sym g ps x y zs = trans (sumL-++ g ps _) (trans (+-cong refl swap) (sym (sumL-++ g ps _)))
      where
        a = map g ⟨$⟩ x
        b = map g ⟨$⟩ y
        c = map (sumL g) ⟨$⟩ zs
        swap : map (sumL g) ⟨$⟩ (x ∷ (y ∷ zs)) ≈ map (sumL g) ⟨$⟩ (y ∷ (x ∷ zs))
        swap = trans (trans (sumL-cons g x (y ∷ zs)) (+-cong refl (sumL-cons g y zs)))
          (trans (trans (sym (+-assoc a b c)) (trans (+-cong (+-comm a b) refl) (+-assoc b a c)))
            (sym (trans (sumL-cons g y (x ∷ zs)) (+-cong refl (sumL-cons g x zs)))))

    prodL-sym : ∀ (g : Hom S X WQ) → SymT (prodL g)
    prodL-sym g ps x y zs = trans (prodL-++ g ps _) (trans (*-cong refl swap) (sym (prodL-++ g ps _)))
      where
        a = map g ⟨$⟩ x
        b = map g ⟨$⟩ y
        c = map (prodL g) ⟨$⟩ zs
        swap : map (prodL g) ⟨$⟩ (x ∷ (y ∷ zs)) ≈ map (prodL g) ⟨$⟩ (y ∷ (x ∷ zs))
        swap = trans (trans (prodL-cons g x (y ∷ zs)) (*-cong refl (prodL-cons g y zs)))
          (trans (trans (sym (*-assoc a b c)) (trans (*-cong (*-comm a b) refl) (*-assoc b a c)))
            (sym (trans (prodL-cons g y (x ∷ zs)) (*-cong refl (prodL-cons g x zs)))))

    ----------------------------------------------------------------------------
    -- a symmetric test does not see the order

    private
      -- F(x ∷ ·), and its symmetry
      after : ∣ X ∣ → Hom S LX WQ → Hom S LX WQ
      after x F = fixH {X} {LX} x (_∘H_ S F consH)

      after-sym : ∀ x F → SymT F → SymT (after x F)
      after-sym x F s ps a b zs = s (x ∷ ps) a b zs

      moveⁿ : ∀ n (p : ∣ Pow X n ∣) (F : Hom S LX WQ) → SymT F → ∀ y ys →
        map F ⟨$⟩ (y ∷ ((lift n , p) ⧺ ys)) ≈ map F ⟨$⟩ ((lift n , p) ⧺ (y ∷ ys))
      moveⁿ zero p F s y ys = refl
      moveⁿ (suc n) (x , p) F s y ys = trans (s (map (nilH {X}) ⟨$⟩ _) y x ((lift n , p) ⧺ ys))
        (moveⁿ n p (after x F) (after-sym x F s) y ys)

    move : ∀ (F : Hom S LX WQ) → SymT F → ∀ y xs ys → map F ⟨$⟩ (y ∷ (xs ⧺ ys)) ≈ map F ⟨$⟩ (xs ⧺ (y ∷ ys))
    move F s y (n , p) ys = moveⁿ (lower n) p F s y ys

    private
      ∇ : Hom S XX X
      ∇ = copair S (idH S {X}) (idH S {X})

      merge : Hom S (ListQ XX) LX
      merge = _∘H_ S (_++_ {X}) (part {X} {X})

      -- the first entry of zs, from the left or from the right
      merge-cons : ∀ (z : ∣ XX ∣) zs →
        (∀ F → SymT F → map F ⟨$⟩ (map (mapL ∇) ⟨$⟩ zs) ≈ map F ⟨$⟩ (map merge ⟨$⟩ zs)) →
        ∀ F → SymT F → map F ⟨$⟩ (map (mapL ∇) ⟨$⟩ (map consH ⟨$⟩ (z , zs))) ≈
          map F ⟨$⟩ (map merge ⟨$⟩ (map consH ⟨$⟩ (z , zs)))
      merge-cons (inj₁ x) (n , p) ih F s = ih (after x F) (after-sym x F s)
      merge-cons (inj₂ y) (n , p) ih F s = trans (ih (after y F) (after-sym y F s))
        (move F s y (proj₁ (map (part {X} {X}) ⟨$⟩ (n , p))) (proj₂ (map (part {X} {X}) ⟨$⟩ (n , p))))

      mergeⁿ : ∀ n (p : ∣ Pow XX n ∣) (F : Hom S LX WQ) → SymT F →
        map F ⟨$⟩ (map (mapL ∇) ⟨$⟩ (lift n , p)) ≈ map F ⟨$⟩ (map merge ⟨$⟩ (lift n , p))
      mergeⁿ zero p F s = Func.cong (map F) (Setoid.refl (Carrier LX))
      mergeⁿ (suc n) (z , p) F s = merge-cons z (lift n , p) (mergeⁿ n p) F s

    ----------------------------------------------------------------------------
    -- the sum of two measures

    _+ᴹ_ : C.Pre (XW X) → C.Pre (XW X) → C.Pre (XW X)
    μ +ᴹ ν = mapM {XX} {X} ∇ (μ ⊕ᴹ ν)

    ∫-+ᴹ : ∀ μ ν (F : Hom S X WQ) → ∫ᴹ {X} (μ +ᴹ ν) F ≈ ∫ᴹ {X} μ F + ∫ᴹ {X} ν F
    ∫-+ᴹ μ ν F = trans (∫ᴹ-map {XX} {X} ∇ (μ ⊕ᴹ ν) F) (trans (∫-⊕ μ ν (_∘H_ S F ∇))
      (+-cong (∫ᴹ-cong {X} μ {_∘H_ S (_∘H_ S F ∇) inlQ} {F} (λ _ → refl))
              (∫ᴹ-cong {X} ν {_∘H_ S (_∘H_ S F ∇) inrQ} {F} (λ _ → refl))))

    massP-+ : ∀ μ ν → massP {X} (μ +ᴹ ν) ≈ massP {X} μ + massP {X} ν
    massP-+ μ ν = ∫-+ᴹ μ ν _

    ----------------------------------------------------------------------------
    -- superposition

    ExpM-super : ∀ μ ν (F : Hom S LX WQ) → SymT F →
      ∫ᴹ {LX} (ExpM (μ +ᴹ ν)) F ≈ ∫ᴹ {LL X X} (prodPre (ExpM μ) (ExpM ν)) (_∘H_ S F _++_)
    ExpM-super μ ν F s = begin
      ∫ᴹ {LX} (ExpM (μ +ᴹ ν)) F                               ≈⟨ ExpM-map ∇ ρ F ⟩
      ∫ᴹ {LX} (mapM {ListQ XX} {LX} (mapL ∇) (ExpM ρ)) F      ≈⟨ ∫ᴹ-map {ListQ XX} {LX} (mapL ∇) (ExpM ρ) F ⟩
      ∫ᴹ {ListQ XX} (ExpM ρ) (_∘H_ S F (mapL ∇))
        ≈⟨ ∫ᴹ-cong {ListQ XX} (ExpM ρ) {_∘H_ S F (mapL ∇)} {_∘H_ S G (part {X} {X})}
             (λ { (n , p) → mergeⁿ (lower n) p F s }) ⟩
      ∫ᴹ {ListQ XX} (ExpM ρ) (_∘H_ S G (part {X} {X}))        ≈⟨ sym (∫ᴹ-map {ListQ XX} {LL X X} (part {X} {X}) (ExpM ρ) G) ⟩
      ∫ᴹ {LL X X} (mapM {ListQ XX} {LL X X} (part {X} {X}) (ExpM ρ)) G   ≈⟨ ExpM-split μ ν G ⟩
      ∫ᴹ {LL X X} (prodPre (ExpM μ) (ExpM ν)) G ∎
      where
        open SetoidReasoning setoid
        ρ = μ ⊕ᴹ ν
        G = _∘H_ S F _++_

    PPP-super : ∀ μ ν (F : Hom S LX WQ) → SymT F →
      ∫ᴹ {LX} (PPP (μ +ᴹ ν)) F ≈ ∫ᴹ {LL X X} (prodPre (PPP μ) (PPP ν)) (_∘H_ S F _++_)
    PPP-super μ ν F s = begin
      ∫ᴹ {LX} (PPP (μ +ᴹ ν)) F                                ≈⟨ PPP-∫ (μ +ᴹ ν) F ⟩
      negExp (massP {X} (μ +ᴹ ν)) * ∫ᴹ {LX} (ExpM (μ +ᴹ ν)) F
        ≈⟨ *-cong (trans (negExp-cong (massP-+ μ ν)) (negExp-⊕ mμ mν)) (ExpM-super μ ν F s) ⟩
      (negExp mμ * negExp mν) * ∫ᴹ {LL X X} E G
        ≈⟨ sym (∫ᴹ-scale {LL X X} (negExp mμ * negExp mν) E G) ⟩
      ∫ᴹ {LL X X} (scalePre {LL X X} (negExp mμ * negExp mν) E) G
        ≈⟨ sym (prod-scale (negExp mμ) (negExp mν) (ExpM μ) (ExpM ν) G) ⟩
      ∫ᴹ {LL X X} (prodPre (PPP μ) (PPP ν)) G ∎
      where
        open SetoidReasoning setoid
        mμ = massP {X} μ
        mν = massP {X} ν
        E = prodPre (ExpM μ) (ExpM ν)
        G = _∘H_ S F _++_
