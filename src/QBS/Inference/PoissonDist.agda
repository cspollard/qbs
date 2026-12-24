{-# OPTIONS --safe --without-K #-}

-- The number of points of a Poisson process, and the binned likelihood (plan 08, item 75).  For s-finite μ on X:
--   * `ℕQ`, the natural numbers as the coproduct of countably many points; `count : ListQ X ⇒ ℕQ`; `atQ n`, the
--     indicator of {n} (`atQ-same`, `atQ-other`); `poissonW l n = e^{−l} lⁿ/n!`;
--   * `PoissonM l`, the Poisson measure on ℕQ, with `∫-PoissonM`, `PoissonM-at`; `Poisson l` is the probability, for
--     bounded l;
--   * `count-law`: count₊ (PPP μ) ≈ᴹ PoissonM (μ(X)), at any mass (both sides vanish at μ(X) = ∞); `count-prob`, and
--     `law-count` for the probability `PPPᵖ`;
--   * for a disjoint family P₀ … P_{k−1} that covers μ (`PoissonPartition`): `counts-law`, the vector of counts has law
--     ⊗ᵢ PoissonM (μ(Pᵢ)); `counts-joint`, P(N₀ = n₀, …, N_{k−1} = n_{k−1}) = ∏ᵢ e^{−lᵢ} lᵢ^{nᵢ}/nᵢ! with
--     lᵢ = μ(Pᵢ), the binned likelihood; `counts-Indep`, for μ of bounded mass;
--   * `count-mean`, `count-var`: for μ of bounded mass, the count has mean and variance μ(X) (`massS`).
-- Route: `count` is constant on the n-th layer of `ExpM`, whose mass is μ(X)ⁿ/n! (`ExpMeasure.layer-rect` at 1); the
-- vector of counts is a coordinatewise image of the subsequences (`PoissonPartition.PPP-cells`, `mapM-prodᵛ`); mean and
-- variance are `Campbell.campbell₁` and `campbell-var` at the test 1, whose sum over a sequence is its length.
module QBS.Inference.PoissonDist where

open import Level using (Lift; lift; lower)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Empty using (⊥-elim)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.PropositionalEquality.Core as ≡
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (1Q)
open import QBS.Complete using (ΣQ; copairΣ)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.Series using (module Series)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ProdMap using (module ProdMap)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.IID using (module IID)
open import QBS.Continuous.Independence using (module Independence)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedVar using (module SignedVar)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.PoissonSum using (module PoissonSum)
open import QBS.Continuous.Campbell using (module Campbell)
open import QBS.Continuous.PoissonRestrict using (module PoissonRestrict)
open import QBS.Continuous.PoissonPartition using (module PoissonPartition)

module PoissonDist (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; +-identityˡ; +-identityʳ; zeroˡ;
           zeroʳ; *-identityˡ; *-identityʳ; *-comm; *-assoc; setoid; _≤_; ≤-reflexive;
           ≤-trans)
    renaming (Carrier to ∣A∣)
  open Exp A using (pw; natE)
  open Series A using (∑ᶠ; ∑ᶠ-cong; ∑ᶠ-single)
  open EL using (expC)
  open NegExp (lemOf lem₁) using (negExp; negExp-expC-nat)
  open Bounded A using (Bnd; nat; Sg; _≃_; mk≃; ≃-trans; finite; _−_[_,_])
  open SubSemiring finite using (Is-0)
  open BoolOn S using (constQ)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; ∫ᴹ-η; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale; sumPre; ∫ᴹ-sum)
  open SFiniteReweight (lemOf lem₁) using (mulH; ∫ᴹ-reweight)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open SFiniteNorm (lemOf lem₁) using (massP; normPre; ∫-normPre)
  open Product (lemOf lem₁) using (prodPre; prod-cong; cmul)
  open ProdMap (lemOf lem₁) using (mapM-id; mapM-comp; mapM-cong; _×H_; map-prod)
  open FinProd lem₁ using (ΠQ; tupleQ; prodⁿ; prodⁿ-cong; prodT; ∏ⁿ; ∫-rectⁿ)
  open IID lem₁ using (fⁿ)
  open Independence lem₁ using (Indep)
  open SignedTest lem₁ using (SgT; fromW; _*T_; _≐_)
  open SignedExpect lem₁ using (Int; Ex; Ex-cong; bnd≈)
  open SignedVar lem₁ using (Int₂; Var; Var-cong)
  open ListQ lem₁ using (Pow; ListQ; inj; prodL; prodL-1)
  open ExpMeasure lem₁ using (ExpM; layer; fact⁻¹; layer-∫; layer-rect)
  open PoissonProcess lem₁ using (PPP; PPPᵖ; PPP-∫)
  open PoissonSum lem₁ using (sumL; sumⁿ)
  open Campbell lem₁ using (sumT; sumT-Int; sumT-Int₂; campbell₁; campbell-var)
  open PoissonRestrict lem₁ using (restrict; filterL; law-PPPᵖ; law-filter)
  open PoissonPartition lem₁ using (Disjoint; Covers; cells; PPP-cells)
  open QBS
  open Hom

  ----------------------------------------------------------------------------
  -- the natural numbers, and the number of points

  ℕQ : QBS S
  ℕQ = ΣQ S {I = Lift _ ℕ} (λ _ → 1Q S)

  numQ : ℕ → ∣ ℕQ ∣
  numQ n = lift n , tt

  count : ∀ {X} → Hom S (ListQ X) ℕQ
  count {X} = copairΣ S (λ n → Pow X (lower n)) (λ n → constQ {Pow X (lower n)} {ℕQ} (numQ (lower n)))

  private
    δ : ℕ → ℕ → ∣A∣
    δ n m with m ≟ n
    ... | yes _ = 1#
    ... | no _ = 0#

    δ-same : ∀ n → δ n n ≈ 1#
    δ-same n with n ≟ n
    ... | yes _ = refl
    ... | no ne = ⊥-elim (ne ≡.refl)

    δ-other : ∀ n m → m ≡.≢ n → δ n m ≈ 0#
    δ-other n m ne with m ≟ n
    ... | yes p = ⊥-elim (ne p)
    ... | no _ = refl

  atQ : ℕ → Hom S ℕQ WQ
  atQ n = copairΣ S {I = Lift _ ℕ} (λ _ → 1Q S) (λ m → constW {1Q S} (δ n (lower m)))

  -- the values of the indicator of {n}
  atQ-same : ∀ n → map (atQ n) ⟨$⟩ numQ n ≈ 1#
  atQ-same = δ-same

  atQ-other : ∀ n m → m ≡.≢ n → map (atQ n) ⟨$⟩ numQ m ≈ 0#
  atQ-other = δ-other

  poissonW : ∣A∣ → ℕ → ∣A∣
  poissonW l n = negExp l * (fact⁻¹ n * pw l n)

  ----------------------------------------------------------------------------
  -- the Poisson distribution

  private
    dirac : ℕ → C.Pre (XW ℕQ)
    dirac n = C.ηPre {XW ℕQ} (1# , numQ n)

    terms : ∣A∣ → ℕ → C.Pre (XW ℕQ)
    terms l n = scalePre {ℕQ} (fact⁻¹ n * pw l n) (dirac n)

  PoissonM : ∣A∣ → C.Pre (XW ℕQ)
  PoissonM l = scalePre {ℕQ} (negExp l) (sumPre {ℕQ} (terms l))

  ∫-PoissonM : ∀ l (H : Hom S ℕQ WQ) →
    ∫ᴹ {ℕQ} (PoissonM l) H ≈ negExp l * ∑ᶠ (λ n → (fact⁻¹ n * pw l n) * (map H ⟨$⟩ numQ n))
  ∫-PoissonM l H = trans (∫ᴹ-scale {ℕQ} (negExp l) (sumPre {ℕQ} (terms l)) H) (*-cong refl
    (trans (∫ᴹ-sum {ℕQ} (terms l) H) (∑ᶠ-cong (λ n →
      trans (∫ᴹ-scale {ℕQ} (fact⁻¹ n * pw l n) (dirac n) H) (*-cong refl (∫ᴹ-η {ℕQ} (numQ n) H))))))

  PoissonM-at : ∀ l n → ∫ᴹ {ℕQ} (PoissonM l) (atQ n) ≈ poissonW l n
  PoissonM-at l n = trans (∫-PoissonM l (atQ n)) (*-cong refl
    (trans (∑ᶠ-single n (λ m ne → trans (*-cong refl (δ-other n m ne)) (zeroʳ _)))
      (trans (*-cong refl (δ-same n)) (*-identityʳ _))))

  private
    Poisson-unit : ∀ l N → l ⊑ natE N → massP {ℕQ} (PoissonM l) * 1# ≈ 1#
    Poisson-unit l N b = trans (*-identityʳ _) (trans (∫-PoissonM l (constW {ℕQ} 1#))
      (trans (*-cong refl (∑ᶠ-cong (λ n → *-identityʳ _))) (negExp-expC-nat l N b)))

  Poisson : ∀ l N → l ⊑ natE N → C.Pre ℕQ
  Poisson l N b = normPre {ℕQ} (PoissonM l) 1# (Poisson-unit l N b)

  ∫-Poisson : ∀ l N (b : l ⊑ natE N) (H : Hom S ℕQ WQ) →
    ∫ᴹ {ℕQ} (ιPre {ℕQ} (Poisson l N b)) H ≈ ∫ᴹ {ℕQ} (PoissonM l) H
  ∫-Poisson l N b H = trans (∫-normPre {ℕQ} (PoissonM l) 1# (Poisson-unit l N b) H) (*-identityˡ _)

  ----------------------------------------------------------------------------
  -- the law of the count

  private
    swap-factor : ∀ a b c → a * (b * c) ≈ (a * c) * b
    swap-factor a b c = trans (*-cong refl (*-comm b c)) (sym (*-assoc a c b))

    -- on sequences of length n a function of the count is constant
    pow-const : ∀ {X} (μ : C.Pre (XW X)) (H : Hom S ℕQ WQ) n →
      ∫ᴹ {Pow X n} (prodⁿ n (λ _ → X) (λ _ → μ)) (_∘H_ S (_∘H_ S H count) (inj n)) ≈
      (map H ⟨$⟩ numQ n) * ∫ᴹ {Pow X n} (prodⁿ n (λ _ → X) (λ _ → μ)) (_∘H_ S (prodL (constW {X} 1#)) (inj n))
    pow-const {X} μ H n = trans
      (∫ᴹ-cong {Pow X n} pow {_∘H_ S (_∘H_ S H count) (inj n)} {mulH {Pow X n} (constW {Pow X n} h) one}
        (λ p → sym (trans (*-cong refl (prodL-1 {X} (lift n , p))) (*-identityʳ h))))
      (cmul pow h one)
      where
        h = map H ⟨$⟩ numQ n
        pow = prodⁿ n (λ _ → X) (λ _ → μ)
        one = _∘H_ S (prodL (constW {X} 1#)) (inj n)

    -- on the n-th layer a function of the count is constant
    layer-const : ∀ {X} (μ : C.Pre (XW X)) (H : Hom S ℕQ WQ) n →
      ∫ᴹ {ListQ X} (layer μ n) (_∘H_ S H count) ≈
      ∫ᴹ {ListQ X} (layer μ n) (prodL (constW {X} 1#)) * (map H ⟨$⟩ numQ n)
    layer-const {X} μ H n = begin
      ∫ᴹ {ListQ X} (layer μ n) Hc                ≈⟨ layer-∫ μ n Hc ⟩
      fact⁻¹ n * ∫ᴹ {Pow X n} pow (_∘H_ S Hc (inj n))   ≈⟨ *-cong refl (pow-const μ H n) ⟩
      fact⁻¹ n * (h * ∫ᴹ {Pow X n} pow one)      ≈⟨ swap-factor (fact⁻¹ n) h _ ⟩
      (fact⁻¹ n * ∫ᴹ {Pow X n} pow one) * h      ≈⟨ *-cong (sym (layer-∫ μ n (prodL (constW {X} 1#)))) refl ⟩
      ∫ᴹ {ListQ X} (layer μ n) (prodL (constW {X} 1#)) * h ∎
      where
        open SetoidReasoning setoid
        Hc = _∘H_ S H (count {X})
        h = map H ⟨$⟩ numQ n
        pow = prodⁿ n (λ _ → X) (λ _ → μ)
        one = _∘H_ S (prodL (constW {X} 1#)) (inj n)

    layer-count : ∀ {X} (μ : C.Pre (XW X)) (H : Hom S ℕQ WQ) n →
      ∫ᴹ {ListQ X} (layer μ n) (_∘H_ S H count) ≈ (fact⁻¹ n * pw (massP {X} μ) n) * (map H ⟨$⟩ numQ n)
    layer-count {X} μ H n = trans (layer-const μ H n) (*-cong (layer-rect μ (constW {X} 1#) n) refl)

  count-law : ∀ {X} (μ : C.Pre (XW X)) → _≈ᴹ_ {ℕQ} (mapM {ListQ X} {ℕQ} count (PPP μ)) (PoissonM (massP {X} μ))
  count-law {X} μ H = begin
    ∫ᴹ {ℕQ} (mapM {ListQ X} {ℕQ} count (PPP μ)) H      ≈⟨ ∫ᴹ-map {ListQ X} {ℕQ} count (PPP μ) H ⟩
    ∫ᴹ {ListQ X} (PPP μ) (_∘H_ S H count)              ≈⟨ PPP-∫ μ (_∘H_ S H count) ⟩
    negExp l * ∫ᴹ {ListQ X} (ExpM μ) (_∘H_ S H count)
      ≈⟨ *-cong refl (trans (∫ᴹ-sum {ListQ X} (layer μ) (_∘H_ S H count)) (∑ᶠ-cong (layer-count μ H))) ⟩
    negExp l * ∑ᶠ (λ n → (fact⁻¹ n * pw l n) * (map H ⟨$⟩ numQ n))   ≈⟨ sym (∫-PoissonM l H) ⟩
    ∫ᴹ {ℕQ} (PoissonM l) H ∎
    where
      open SetoidReasoning setoid
      l = massP {X} μ

  count-prob : ∀ {X} (μ : C.Pre (XW X)) n →
    ∫ᴹ {ListQ X} (PPP μ) (_∘H_ S (atQ n) count) ≈ poissonW (massP {X} μ) n
  count-prob {X} μ n = trans (sym (∫ᴹ-map {ListQ X} {ℕQ} count (PPP μ) (atQ n)))
    (trans (count-law μ (atQ n)) (PoissonM-at (massP {X} μ) n))

  law-count : ∀ {X} (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) →
    _≈ᴹ_ {ℕQ} (mapM {ListQ X} {ℕQ} count (ιPre {ListQ X} (PPPᵖ μ N b))) (ιPre {ℕQ} (Poisson (massP {X} μ) N b))
  law-count μ N b H = trans (law-PPPᵖ count μ N b H) (trans (count-law μ H) (sym (∫-Poisson _ N b H)))

  ----------------------------------------------------------------------------
  -- the counts in the cells of a partition

  private
    -- a coordinatewise map of a product measure
    mapM-prodᵛ : ∀ {Y Z : QBS S} (h : Hom S Y Z) k (ν : Fin k → C.Pre (XW Y)) →
      _≈ᴹ_ {ΠQ k (λ _ → Z)} (mapM {ΠQ k (λ _ → Y)} {ΠQ k (λ _ → Z)} (fⁿ h k) (prodⁿ k (λ _ → Y) ν))
        (prodⁿ k (λ _ → Z) (λ i → mapM {Y} {Z} h (ν i)))
    mapM-prodᵛ h zero ν = mapM-id {1Q S} _
    mapM-prodᵛ {Y} {Z} h (suc k) ν F = trans
      (map-prod h (fⁿ h k) (ν zero) (prodⁿ k (λ _ → Y) (λ i → ν (suc i))) F)
      (prod-cong {Z} {ΠQ k (λ _ → Z)} (λ _ → refl) (mapM-prodᵛ h k (λ i → ν (suc i))) F)

  module _ {X : QBS S} where

    counts : ∀ k (P : Fin k → Hom S X (BoolOn.BoolQ S)) → Hom S (ListQ X) (ΠQ k (λ _ → ℕQ))
    counts k P = tupleQ k (λ _ → ℕQ) (λ i → _∘H_ S count (filterL (P i)))

    private
      counts-cells : ∀ k (P : Fin k → Hom S X (BoolOn.BoolQ S)) xs → Setoid._≈_ (Carrier (ΠQ k (λ _ → ℕQ)))
        (map (counts k P) ⟨$⟩ xs) (map (fⁿ (count {X}) k) ⟨$⟩ (map (cells k P) ⟨$⟩ xs))
      counts-cells zero P xs = Setoid.refl (Carrier (1Q S))
      counts-cells (suc k) P xs = Setoid.refl (Carrier ℕQ) , counts-cells k (λ i → P (suc i)) xs

    module _ k (P : Fin k → Hom S X (BoolOn.BoolQ S)) (μ : C.Pre (XW X)) (dis : Disjoint P) (cov : Covers μ P) where

      -- the mass of the i-th cell
      cellMass : Fin k → ∣A∣
      cellMass i = massP {X} (restrict (P i) μ)

      private
        -- the counts are the coordinatewise lengths of the subsequences
        counts-push : (F : Hom S (ΠQ k (λ _ → ℕQ)) WQ) →
          ∫ᴹ {ΠQ k (λ _ → ℕQ)} (mapM {ListQ X} {ΠQ k (λ _ → ℕQ)} (counts k P) (PPP μ)) F ≈
          ∫ᴹ {ΠQ k (λ _ → ListQ X)} (mapM {ListQ X} {ΠQ k (λ _ → ListQ X)} (cells k P) (PPP μ))
            (_∘H_ S F (fⁿ (count {X}) k))
        counts-push F = begin
          ∫ᴹ {N} (mapM {ListQ X} {N} (counts k P) (PPP μ)) F   ≈⟨ ∫ᴹ-map {ListQ X} {N} (counts k P) (PPP μ) F ⟩
          ∫ᴹ {ListQ X} (PPP μ) (_∘H_ S F (counts k P))
            ≈⟨ ∫ᴹ-cong {ListQ X} (PPP μ) {_∘H_ S F (counts k P)} {_∘H_ S Ff (cells k P)}
                 (λ xs → Func.cong (map F) (counts-cells k P xs)) ⟩
          ∫ᴹ {ListQ X} (PPP μ) (_∘H_ S Ff (cells k P))         ≈⟨ sym (∫ᴹ-map {ListQ X} {L} (cells k P) (PPP μ) Ff) ⟩
          ∫ᴹ {L} (mapM {ListQ X} {L} (cells k P) (PPP μ)) Ff ∎
          where
            open SetoidReasoning setoid
            N = ΠQ k (λ _ → ℕQ)
            L = ΠQ k (λ _ → ListQ X)
            Ff = _∘H_ S F (fⁿ count k)

      counts-law : _≈ᴹ_ {ΠQ k (λ _ → ℕQ)} (mapM {ListQ X} {ΠQ k (λ _ → ℕQ)} (counts k P) (PPP μ))
        (prodⁿ k (λ _ → ℕQ) (λ i → PoissonM (cellMass i)))
      counts-law F = begin
        ∫ᴹ {N} (mapM {ListQ X} {N} (counts k P) (PPP μ)) F     ≈⟨ counts-push F ⟩
        ∫ᴹ {L} (mapM {ListQ X} {L} (cells k P) (PPP μ)) (_∘H_ S F (fⁿ count k))
          ≈⟨ PPP-cells k P μ dis cov (_∘H_ S F (fⁿ count k)) ⟩
        ∫ᴹ {L} (prodⁿ k (λ _ → ListQ X) ν) (_∘H_ S F (fⁿ count k))
          ≈⟨ sym (∫ᴹ-map {L} {N} (fⁿ count k) (prodⁿ k (λ _ → ListQ X) ν) F) ⟩
        ∫ᴹ {N} (mapM {L} {N} (fⁿ count k) (prodⁿ k (λ _ → ListQ X) ν)) F   ≈⟨ mapM-prodᵛ count k ν F ⟩
        ∫ᴹ {N} (prodⁿ k (λ _ → ℕQ) (λ i → mapM {ListQ X} {ℕQ} count (ν i))) F
          ≈⟨ prodⁿ-cong k (λ _ → ℕQ) _ (λ i → PoissonM (cellMass i)) (λ i → count-law (restrict (P i) μ)) F ⟩
        ∫ᴹ {N} (prodⁿ k (λ _ → ℕQ) (λ i → PoissonM (cellMass i))) F ∎
        where
          open SetoidReasoning setoid
          N = ΠQ k (λ _ → ℕQ)
          L = ΠQ k (λ _ → ListQ X)
          ν = λ i → PPP (restrict (P i) μ)

      private
        ∏-cong : ∀ n {a b : Fin n → ∣A∣} → (∀ i → a i ≈ b i) → ∏ⁿ n a ≈ ∏ⁿ n b
        ∏-cong zero e = refl
        ∏-cong (suc n) e = *-cong (e zero) (∏-cong n (λ i → e (suc i)))

      counts-joint : ∀ (ns : Fin k → ℕ) →
        ∫ᴹ {ListQ X} (PPP μ) (_∘H_ S (prodT k (λ _ → ℕQ) (λ i → atQ (ns i))) (counts k P)) ≈
        ∏ⁿ k (λ i → poissonW (cellMass i) (ns i))
      counts-joint ns = begin
        ∫ᴹ {ListQ X} (PPP μ) (_∘H_ S T (counts k P))        ≈⟨ sym (∫ᴹ-map {ListQ X} {N} (counts k P) (PPP μ) T) ⟩
        ∫ᴹ {N} (mapM {ListQ X} {N} (counts k P) (PPP μ)) T  ≈⟨ counts-law T ⟩
        ∫ᴹ {N} (prodⁿ k (λ _ → ℕQ) (λ i → PoissonM (cellMass i))) T   ≈⟨ ∫-rectⁿ k (λ _ → ℕQ) _ _ ⟩
        ∏ⁿ k (λ i → ∫ᴹ {ℕQ} (PoissonM (cellMass i)) (atQ (ns i)))  ≈⟨ ∏-cong k (λ i → PoissonM-at (cellMass i) (ns i)) ⟩
        ∏ⁿ k (λ i → poissonW (cellMass i) (ns i)) ∎
        where
          open SetoidReasoning setoid
          N = ΠQ k (λ _ → ℕQ)
          T = prodT k (λ _ → ℕQ) (λ i → atQ (ns i))

    private
      -- the law of one count under the process as a probability
      count-marginal : ∀ (Q : Hom S X (BoolOn.BoolQ S)) (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) →
        _≈ᴹ_ {ℕQ} (PoissonM (massP {X} (restrict Q μ)))
          (mapM {ListQ X} {ℕQ} (_∘H_ S count (filterL Q)) (ιPre {ListQ X} (PPPᵖ μ N b)))
      count-marginal Q μ N b G = sym (trans (sym (mapM-comp {ListQ X} {ListQ X} {ℕQ} (filterL Q) count E G))
        (trans (mapM-cong {ListQ X} {ℕQ} count (law-filter Q μ N b) G) (count-law (restrict Q μ) G)))
        where E = ιPre {ListQ X} (PPPᵖ μ N b)

    counts-Indep : ∀ k (P : Fin k → Hom S X (BoolOn.BoolQ S)) (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) →
      Disjoint P → Covers μ P → Indep (PPPᵖ μ N b) k (λ _ → ℕQ) (λ i → _∘H_ S count (filterL (P i)))
    counts-Indep k P μ N b dis cov F = begin
      ∫ᴹ {Z} (mapM {ListQ X} {Z} (counts k P) E) F       ≈⟨ law-PPPᵖ (counts k P) μ N b F ⟩
      ∫ᴹ {Z} (mapM {ListQ X} {Z} (counts k P) (PPP μ)) F   ≈⟨ counts-law k P μ dis cov F ⟩
      ∫ᴹ {Z} (prodⁿ k (λ _ → ℕQ) (λ i → PoissonM (cellMass k P μ dis cov i))) F
        ≈⟨ prodⁿ-cong k (λ _ → ℕQ) _ (λ i → mapM {ListQ X} {ℕQ} (_∘H_ S count (filterL (P i))) E)
             (λ i → count-marginal (P i) μ N b) F ⟩
      ∫ᴹ {Z} (prodⁿ k (λ _ → ℕQ) (λ i → mapM {ListQ X} {ℕQ} (_∘H_ S count (filterL (P i))) E)) F ∎
      where
        open SetoidReasoning setoid
        Z = ΠQ k (λ _ → ℕQ)
        E = ιPre {ListQ X} (PPPᵖ μ N b)

  ----------------------------------------------------------------------------
  -- mean and variance

  valQ : Hom S ℕQ WQ
  valQ = copairΣ S {I = Lift _ ℕ} (λ _ → 1Q S) (λ m → constW {1Q S} (natE (lower m)))

  -- the count as a signed test
  countS : ∀ {X} → SgT (ListQ X)
  countS = fromW (_∘H_ S valQ count)

  module _ {X : QBS S} (μ : C.Pre (XW X)) (N : ℕ) (b : massP {X} μ ⊑ natE N) where

    private
      oneS : SgT X
      oneS = fromW (constW {X} 1#)

      E = ιPre {ListQ X} (PPPᵖ μ N b)

      -- the sum of 1 over a sequence is its length, and the sum of 0 is 0
      sum-1 : ∀ n p → map (sumⁿ (constW {X} 1#) n) ⟨$⟩ p ≈ natE n
      sum-1 zero p = refl
      sum-1 (suc n) (x , p) = trans (+-cong refl (sum-1 n p)) (+-comm _ _)

      sum-0 : ∀ n p → map (sumⁿ (constW {X} 0#) n) ⟨$⟩ p ≈ 0#
      sum-0 zero p = refl
      sum-0 (suc n) (x , p) = trans (+-identityˡ _) (sum-0 n p)

      pos-eq : ∀ xs → natE (lower (proj₁ xs)) ≈ map (sumL (constW {X} 1#)) ⟨$⟩ xs
      pos-eq (n , p) = sym (sum-1 (lower n) p)

      neg-eq : ∀ xs → 0# ≈ map (sumL (constW {X} 0#)) ⟨$⟩ xs
      neg-eq (n , p) = sym (sum-0 (lower n) p)

      ∫0 : ∫ᴹ {X} μ (constW {X} 0#) ≈ 0#
      ∫0 = trans (∫ᴹ-cong {X} μ {constW {X} 0#} {mulH {X} (constW {X} 0#) (constW {X} 1#)} (λ _ → sym (zeroˡ _)))
        (trans (cmul μ 0# (constW {X} 1#)) (zeroˡ _))

      natE-nat : ∀ n → natE n ≈ nat n
      natE-nat zero = refl
      natE-nat (suc n) = trans (+-comm _ _) (+-cong refl (natE-nat n))

      massBnd : Bnd (massP {X} μ)
      massBnd = N , ≤-trans b (≤-reflexive (natE-nat N))

      oneInt : Int μ oneS
      oneInt = massBnd , bnd≈ {X} ∫0 Is-0

    -- μ(X) as a signed value
    massS : Sg
    massS = massP {X} μ − 0# [ massBnd , Is-0 ]

    private
      one-mass : Ex μ oneS oneInt ≃ massS
      one-mass = mk≃ 0# Is-0 (+-cong (+-cong refl (sym ∫0)) refl)

      countInt : Int E countS
      countInt =
        bnd≈ {ListQ X} (∫ᴹ-cong {ListQ X} E {_∘H_ S valQ count} {sumL (constW {X} 1#)} pos-eq)
          (proj₁ (sumT-Int μ N b oneS oneInt)) ,
        bnd≈ {ListQ X} (∫ᴹ-cong {ListQ X} E {constW {ListQ X} 0#} {sumL (constW {X} 0#)} neg-eq)
          (proj₂ (sumT-Int μ N b oneS oneInt))

      count≐ : countS {X} ≐ sumT oneS
      count≐ xs = +-cong (pos-eq xs) (sym (neg-eq xs))

    count-mean : Ex E countS countInt ≃ massS
    count-mean = ≃-trans (Ex-cong E countS (sumT oneS) countInt (sumT-Int μ N b oneS oneInt) count≐)
      (≃-trans (campbell₁ μ N b oneS oneInt) one-mass)

    private
      -- 1² = 1
      sq≐ : (oneS *T oneS) ≐ oneS
      sq≐ x = +-cong (trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _))
                      (sym (trans (+-cong (zeroʳ _) (zeroˡ _)) (+-identityˡ _)))

      sqInt : Int μ (oneS *T oneS)
      sqInt =
        bnd≈ {X} (∫ᴹ-cong {X} μ {proj₁ (oneS *T oneS)} {constW {X} 1#}
          (λ _ → trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _))) massBnd ,
        bnd≈ {X} (trans (∫ᴹ-cong {X} μ {proj₂ (oneS *T oneS)} {constW {X} 0#}
          (λ _ → trans (+-cong (zeroʳ _) (zeroˡ _)) (+-identityˡ _))) ∫0) Is-0

      sum² = sumT-Int₂ μ N b oneS sqInt

      countInt² : Int E (countS *T countS)
      countInt² =
        bnd≈ {ListQ X} (∫ᴹ-cong {ListQ X} E {proj₁ (countS *T countS)} {proj₁ (sumT oneS *T sumT oneS)}
          (λ xs → +-cong (*-cong (pos-eq xs) (pos-eq xs)) (*-cong (neg-eq xs) (neg-eq xs)))) (proj₁ (proj₂ sum²)) ,
        bnd≈ {ListQ X} (∫ᴹ-cong {ListQ X} E {proj₂ (countS *T countS)} {proj₂ (sumT oneS *T sumT oneS)}
          (λ xs → +-cong (*-cong (pos-eq xs) (neg-eq xs)) (*-cong (neg-eq xs) (pos-eq xs)))) (proj₂ (proj₂ sum²))

    countInt₂ : Int₂ (PPPᵖ μ N b) countS
    countInt₂ = countInt , countInt²

    count-var : Var (PPPᵖ μ N b) countS countInt₂ ≃ massS
    count-var = ≃-trans (Var-cong (PPPᵖ μ N b) countS (sumT oneS) countInt₂ sum² count≐)
      (≃-trans (campbell-var μ N b oneS sqInt)
        (≃-trans (Ex-cong μ (oneS *T oneS) oneS sqInt oneInt sq≐) one-mass))
