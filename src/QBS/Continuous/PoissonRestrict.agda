{-# OPTIONS --safe --without-K #-}

-- Restricting the Poisson process to a decidable set (plan 08, item 74).  For `A : X ⇒ BoolQ` and s-finite μ on X:
--   * `ind A`, the indicator of A, and `restrict A μ = 1_A · μ`; `notH A`, the complement;
--   * `filterL A : ListQ X ⇒ ListQ X`, the subsequence of the points in A (`filterL-nil`, `filterL-in`, `filterL-out`);
--   * `tag-split`: tagging each point by membership, tag₊ μ ≈ᴹ μ_A ⊕ μ_Aᶜ, and `massP-restrict`: μ(X) = μ_A + μ_Aᶜ;
--   * `PPP-restrict`: (filterL A , filterL Aᶜ)₊ (PPP μ) ≈ᴹ PPP μ_A ⊗ PPP μ_Aᶜ, for any s-finite μ;
--   * `PPP-filter`: (filterL A)₊ (PPP μ) ≈ᴹ PPP μ_A, when μ_Aᶜ has bounded mass.  The bound is needed: if
--     μ_Aᶜ(X) = ∞ then PPP μ is the zero measure, while PPP μ_A need not be;
--   * `restrict-Indep₂`: for μ of bounded mass, the two subsequences are independent under `PPPᵖ μ`.
-- Route: `filterL A` is `fst ∘ part ∘ mapL (tag A)`, so the pair is `part ∘ mapL (tag A)` (`filterL-not`, induction on
-- the length); then `PoissonProcess.PPP-map`, `tag-split`, `PoissonKernel.PPP-cong` and `PoissonSplit.PPP-split`.  The
-- marginal is `Product.marg₁` with `PPP-prob`.
module QBS.Continuous.PoissonRestrict where

open import Level using (lift; lower)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ; 1Q)
open import QBS.Colimits using (_+Q_)
open import QBS.CoproductParamBin using (casesP)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Independence using (module Independence)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.PoissonKernel using (module PoissonKernel)
open import QBS.Continuous.SumMeasure using (module SumMeasure)
open import QBS.Continuous.ListSplit using (module ListSplit)
open import QBS.Continuous.PoissonSplit using (module PoissonSplit)

module PoissonRestrict (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-identityˡ; +-identityʳ; zeroˡ; *-identityˡ;
           ≤-trans; ≤-reflexive; ≤-+ʳ; +-comm; setoid)
    renaming (Carrier to ∣A∣)
  open Exp A using (natE)
  open BoolOn S using (BoolQ; trueQ; falseQ; ifQ)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open Product (lemOf lem₁) using (prodPre; marg₁; marg₂; prod-cong)
  open Independence lem₁ using (law; Indep₂)
  open ListQ lem₁ using (Pow; ListQ; nilH; consH; mapL)
  open PoissonProcess lem₁ using (PPP; PPPᵖ; ∫-PPPᵖ; PPP-map; PPP-prob)
  open PoissonKernel lem₁ using (PPP-cong)
  open SumMeasure lem₁ using (_⊕ᴹ_; inlQ; inrQ; ∫-⊕; massP-⊕)
  open ListSplit lem₁ using (LL; consS; part)
  open PoissonSplit lem₁ using (PPP-split)
  open QBS
  open Hom

  module _ {X : QBS S} where

    private
      XX = _+Q_ S X X
      LX = ListQ X
      XXL = ListQ XX

    notH : Hom S X BoolQ → Hom S X BoolQ
    notH P = _∘H_ S (ifQ falseQ trueQ) P

    ind : Hom S X BoolQ → Hom S X WQ
    ind P = _∘H_ S (ifQ 1# 0#) P

    restrict : Hom S X BoolQ → C.Pre (XW X) → C.Pre (XW X)
    restrict P μ = reweightPre {X} (ind P) μ

    -- tag a point by membership
    tagC : Hom S (_×Q_ S BoolQ X) XX
    tagC = casesP S {1Q S} {1Q S} {X} {XX} (_∘H_ S inlQ (sndQ S)) (_∘H_ S inrQ (sndQ S))

    tag : Hom S X BoolQ → Hom S X XX
    tag P = _∘H_ S tagC (pairQ S P (idH S {X}))

    filterL : Hom S X BoolQ → Hom S LX LX
    filterL P = _∘H_ S (fstQ S) (_∘H_ S (part {X} {X}) (mapL (tag P)))

    ----------------------------------------------------------------------------
    -- the values of filterL

    filterL-nil : ∀ (P : Hom S X BoolQ) u → Setoid._≈_ (Carrier LX)
      (map (filterL P) ⟨$⟩ (map (nilH {X}) ⟨$⟩ u)) (map (nilH {X}) ⟨$⟩ u)
    filterL-nil P u = Setoid.refl (Carrier LX)

    private
      -- the two parts of x ∷ xs, given the parts `p` of xs and the membership `b` of x
      step : ∣ BoolQ ∣ → ∣ X ∣ → ∣ LL X X ∣ → ∣ LL X X ∣
      step b x p = map consS ⟨$⟩ (map tagC ⟨$⟩ (b , x) , p)

      tagged : Hom S X BoolQ → Hom S LX (LL X X)
      tagged P = _∘H_ S (part {X} {X}) (mapL (tag P))

      tagged-cons : ∀ P x xs → Setoid._≈_ (Carrier (LL X X))
        (map (tagged P) ⟨$⟩ (map consH ⟨$⟩ (x , xs))) (step (map P ⟨$⟩ x) x (map (tagged P) ⟨$⟩ xs))
      tagged-cons P x (n , p) = Setoid.refl (Carrier (LL X X))

      step-cong : ∀ {b b′} x p → Setoid._≈_ (Carrier BoolQ) b b′ → Setoid._≈_ (Carrier (LL X X)) (step b x p) (step b′ x p)
      step-cong x p e = Func.cong (map consS)
        (Func.cong (map tagC) (e , Setoid.refl (Carrier X)) , Setoid.refl (Carrier (LL X X)))

      cons-value : ∀ P x xs b → Setoid._≈_ (Carrier BoolQ) (map P ⟨$⟩ x) b → Setoid._≈_ (Carrier (LL X X))
        (map (tagged P) ⟨$⟩ (map consH ⟨$⟩ (x , xs))) (step b x (map (tagged P) ⟨$⟩ xs))
      cons-value P x xs b e = Setoid.trans (Carrier (LL X X)) (tagged-cons P x xs) (step-cong x _ e)

    filterL-in : ∀ P x xs → Setoid._≈_ (Carrier BoolQ) (map P ⟨$⟩ x) trueQ → Setoid._≈_ (Carrier LX)
      (map (filterL P) ⟨$⟩ (map consH ⟨$⟩ (x , xs))) (map consH ⟨$⟩ (x , map (filterL P) ⟨$⟩ xs))
    filterL-in P x xs e = proj₁ (cons-value P x xs trueQ e)

    filterL-out : ∀ P x xs → Setoid._≈_ (Carrier BoolQ) (map P ⟨$⟩ x) falseQ → Setoid._≈_ (Carrier LX)
      (map (filterL P) ⟨$⟩ (map consH ⟨$⟩ (x , xs))) (map (filterL P) ⟨$⟩ xs)
    filterL-out P x xs e = proj₁ (cons-value P x xs falseQ e)

    ----------------------------------------------------------------------------
    -- the second part is the complement's subsequence

    private
      notB : ∣ BoolQ ∣ → ∣ BoolQ ∣
      notB b = map (ifQ {BoolQ} falseQ trueQ) ⟨$⟩ b

      step-not : ∀ b x p p′ → Setoid._≈_ (Carrier LX) (proj₂ p) (proj₁ p′) →
        Setoid._≈_ (Carrier LX) (proj₂ (step b x p)) (proj₁ (step (notB b) x p′))
      step-not (inj₁ _) x p p′ e = e
      step-not (inj₂ _) x p p′ e = Func.cong (map consH) (Setoid.refl (Carrier X) , e)

    filterL-not : ∀ P xs → Setoid._≈_ (Carrier LX) (proj₂ (map (tagged P) ⟨$⟩ xs)) (map (filterL (notH P)) ⟨$⟩ xs)
    filterL-not P (n , p) = go (lower n) p
      where
        go : ∀ n (p : ∣ Pow X n ∣) →
          Setoid._≈_ (Carrier LX) (proj₂ (map (tagged P) ⟨$⟩ (lift n , p))) (map (filterL (notH P)) ⟨$⟩ (lift n , p))
        go zero p = Setoid.refl (Carrier LX)
        go (suc n) (x , p) = step-not (map P ⟨$⟩ x) x (map (tagged P) ⟨$⟩ (lift n , p))
          (map (tagged (notH P)) ⟨$⟩ (lift n , p)) (go n p)

    ----------------------------------------------------------------------------
    -- the tagged measure

    private
      -- F(tag x) = 1_A(x) F(inl x) + 1_Aᶜ(x) F(inr x), by cases on the membership b
      at-tag : ∀ (F : Hom S XX WQ) b x → map F ⟨$⟩ (map tagC ⟨$⟩ (b , x)) ≈
        (map (ifQ {WQ} 1# 0#) ⟨$⟩ b) * (map F ⟨$⟩ (map (inlQ {X} {X}) ⟨$⟩ x))
          + (map (ifQ {WQ} 0# 1#) ⟨$⟩ b) * (map F ⟨$⟩ (map (inrQ {X} {X}) ⟨$⟩ x))
      at-tag F (inj₁ _) x = sym (trans (+-cong (*-identityˡ _) (zeroˡ _)) (+-identityʳ _))
      at-tag F (inj₂ _) x = sym (trans (+-cong (zeroˡ _) (*-identityˡ _)) (+-identityˡ _))

      ind-not : ∀ (b : ∣ BoolQ ∣) → map (ifQ {WQ} 0# 1#) ⟨$⟩ b ≈ map (ifQ {WQ} 1# 0#) ⟨$⟩ (notB b)
      ind-not (inj₁ _) = refl
      ind-not (inj₂ _) = refl

    tag-split : ∀ P (μ : C.Pre (XW X)) → _≈ᴹ_ {XX} (mapM {X} {XX} (tag P) μ) (restrict P μ ⊕ᴹ restrict (notH P) μ)
    tag-split P μ F = begin
      ∫ᴹ {XX} (mapM {X} {XX} (tag P) μ) F             ≈⟨ ∫ᴹ-map {X} {XX} (tag P) μ F ⟩
      ∫ᴹ {X} μ (_∘H_ S F (tag P))
        ≈⟨ ∫ᴹ-cong {X} μ {_∘H_ S F (tag P)} {addX L R}
             (λ x → trans (at-tag F (map P ⟨$⟩ x) x) (+-cong refl (OmegaSemiring.*-cong A (ind-not (map P ⟨$⟩ x)) refl))) ⟩
      ∫ᴹ {X} μ (addX L R)                             ≈⟨ ∫ᴹ-addX {X} μ L R ⟩
      ∫ᴹ {X} μ L + ∫ᴹ {X} μ R
        ≈⟨ +-cong (sym (∫ᴹ-reweight {X} (ind P) μ Fl)) (sym (∫ᴹ-reweight {X} (ind (notH P)) μ Fr)) ⟩
      ∫ᴹ {X} (restrict P μ) Fl + ∫ᴹ {X} (restrict (notH P) μ) Fr   ≈⟨ sym (∫-⊕ (restrict P μ) (restrict (notH P) μ) F) ⟩
      ∫ᴹ {XX} (restrict P μ ⊕ᴹ restrict (notH P) μ) F ∎
      where
        open SetoidReasoning setoid
        Fl = _∘H_ S F (inlQ {X} {X})
        Fr = _∘H_ S F (inrQ {X} {X})
        L = mulH {X} (ind P) Fl
        R = mulH {X} (ind (notH P)) Fr

    massP-restrict : ∀ P (μ : C.Pre (XW X)) → massP {X} μ ≈ massP {X} (restrict P μ) + massP {X} (restrict (notH P) μ)
    massP-restrict P μ = begin
      massP {X} μ
        ≈⟨ ∫ᴹ-cong {X} μ {constW 1#} {_∘H_ S (constW {XX} 1#) (tag P)} (λ _ → refl) ⟩
      ∫ᴹ {X} μ (_∘H_ S (constW {XX} 1#) (tag P))      ≈⟨ sym (∫ᴹ-map {X} {XX} (tag P) μ (constW 1#)) ⟩
      ∫ᴹ {XX} (mapM {X} {XX} (tag P) μ) (constW 1#)   ≈⟨ tag-split P μ (constW 1#) ⟩
      massP {XX} (restrict P μ ⊕ᴹ restrict (notH P) μ)  ≈⟨ massP-⊕ (restrict P μ) (restrict (notH P) μ) ⟩
      massP {X} (restrict P μ) + massP {X} (restrict (notH P) μ) ∎
      where open SetoidReasoning setoid

    restrict-bd : ∀ P (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → massP {X} (restrict P μ) ⊑ natE N
    restrict-bd P μ N b = ≤-trans ≤-+ʳ (≤-trans (≤-reflexive (sym (massP-restrict P μ))) b)

    restrictᶜ-bd : ∀ P (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → massP {X} (restrict (notH P) μ) ⊑ natE N
    restrictᶜ-bd P μ N b = ≤-trans ≤-+ʳ (≤-trans (≤-reflexive (+-comm _ _))
      (≤-trans (≤-reflexive (sym (massP-restrict P μ))) b))

    ----------------------------------------------------------------------------
    -- the two subsequences

    both : Hom S X BoolQ → Hom S LX (LL X X)
    both P = pairQ S (filterL P) (filterL (notH P))

    private
      both-tagged : ∀ P (p : C.Pre (XW LX)) → _≈ᴹ_ {LL X X} (mapM {LX} {LL X X} (both P) p)
        (mapM {XXL} {LL X X} (part {X} {X}) (mapM {LX} {XXL} (mapL (tag P)) p))
      both-tagged P p F = begin
        ∫ᴹ {LL X X} (mapM {LX} {LL X X} (both P) p) F       ≈⟨ ∫ᴹ-map {LX} {LL X X} (both P) p F ⟩
        ∫ᴹ {LX} p (_∘H_ S F (both P))
          ≈⟨ ∫ᴹ-cong {LX} p {_∘H_ S F (both P)} {_∘H_ S Fp (mapL (tag P))}
               (λ xs → Func.cong (map F) (Setoid.refl (Carrier LX) , Setoid.sym (Carrier LX) (filterL-not P xs))) ⟩
        ∫ᴹ {LX} p (_∘H_ S Fp (mapL (tag P)))                ≈⟨ sym (∫ᴹ-map {LX} {XXL} (mapL (tag P)) p Fp) ⟩
        ∫ᴹ {XXL} (mapM {LX} {XXL} (mapL (tag P)) p) Fp      ≈⟨ sym (∫ᴹ-map {XXL} {LL X X} (part {X} {X}) _ F) ⟩
        ∫ᴹ {LL X X} (mapM {XXL} {LL X X} (part {X} {X}) (mapM {LX} {XXL} (mapL (tag P)) p)) F ∎
        where
          open SetoidReasoning setoid
          Fp = _∘H_ S F (part {X} {X})

    PPP-restrict : ∀ P (μ : C.Pre (XW X)) →
      _≈ᴹ_ {LL X X} (mapM {LX} {LL X X} (both P) (PPP μ)) (prodPre (PPP (restrict P μ)) (PPP (restrict (notH P) μ)))
    PPP-restrict P μ F = begin
      ∫ᴹ {LL X X} (mapM {LX} {LL X X} (both P) (PPP μ)) F   ≈⟨ both-tagged P (PPP μ) F ⟩
      ∫ᴹ {LL X X} (mapM {XXL} {LL X X} (part {X} {X}) (mapM {LX} {XXL} (mapL (tag P)) (PPP μ))) F
        ≈⟨ ∫ᴹ-map {XXL} {LL X X} (part {X} {X}) _ F ⟩
      ∫ᴹ {XXL} (mapM {LX} {XXL} (mapL (tag P)) (PPP μ)) Fp   ≈⟨ sym (PPP-map (tag P) μ Fp) ⟩
      ∫ᴹ {XXL} (PPP (mapM {X} {XX} (tag P) μ)) Fp           ≈⟨ PPP-cong (tag-split P μ) Fp ⟩
      ∫ᴹ {XXL} (PPP ρ) Fp                                   ≈⟨ sym (∫ᴹ-map {XXL} {LL X X} (part {X} {X}) (PPP ρ) F) ⟩
      ∫ᴹ {LL X X} (mapM {XXL} {LL X X} (part {X} {X}) (PPP ρ)) F   ≈⟨ PPP-split (restrict P μ) (restrict (notH P) μ) F ⟩
      ∫ᴹ {LL X X} (prodPre (PPP (restrict P μ)) (PPP (restrict (notH P) μ))) F ∎
      where
        open SetoidReasoning setoid
        Fp = _∘H_ S F (part {X} {X})
        ρ = restrict P μ ⊕ᴹ restrict (notH P) μ

    ----------------------------------------------------------------------------
    -- one side, and independence

    PPP-filter : ∀ P (μ : C.Pre (XW X)) N → massP {X} (restrict (notH P) μ) ⊑ natE N →
      _≈ᴹ_ {LX} (mapM {LX} {LX} (filterL P) (PPP μ)) (PPP (restrict P μ))
    PPP-filter P μ N b F = begin
      ∫ᴹ {LX} (mapM {LX} {LX} (filterL P) (PPP μ)) F        ≈⟨ ∫ᴹ-map {LX} {LX} (filterL P) (PPP μ) F ⟩
      ∫ᴹ {LX} (PPP μ) (_∘H_ S F (filterL P))                ≈⟨ sym (∫ᴹ-map {LX} {LL X X} (both P) (PPP μ) F₁) ⟩
      ∫ᴹ {LL X X} (mapM {LX} {LL X X} (both P) (PPP μ)) F₁  ≈⟨ PPP-restrict P μ F₁ ⟩
      ∫ᴹ {LL X X} (prodPre p q) F₁                          ≈⟨ sym (∫ᴹ-map {LL X X} {LX} (fstQ S) (prodPre p q) F) ⟩
      ∫ᴹ {LX} (mapM {LL X X} {LX} (fstQ S) (prodPre p q)) F   ≈⟨ marg₁ {LX} {LX} p q F ⟩
      ∫ᴹ {LX} (scalePre {LX} (massP {LX} q) p) F            ≈⟨ ∫ᴹ-scale {LX} (massP {LX} q) p F ⟩
      massP {LX} q * ∫ᴹ {LX} p F
        ≈⟨ trans (OmegaSemiring.*-cong A (PPP-prob (restrict (notH P) μ) N b) refl) (*-identityˡ _) ⟩
      ∫ᴹ {LX} p F ∎
      where
        open SetoidReasoning setoid
        F₁ = _∘H_ S F (fstQ S {LX} {LX})
        p = PPP (restrict P μ)
        q = PPP (restrict (notH P) μ)

    -- laws under the process as a probability
    law-PPPᵖ : ∀ {Y : QBS S} (f : Hom S LX Y) (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) →
      _≈ᴹ_ {Y} (law (PPPᵖ μ N b) f) (mapM {LX} {Y} f (PPP μ))
    law-PPPᵖ {Y} f μ N b F = trans (∫ᴹ-map {LX} {Y} f (ιPre {LX} (PPPᵖ μ N b)) F)
      (trans (∫-PPPᵖ μ N b (_∘H_ S F f)) (sym (∫ᴹ-map {LX} {Y} f (PPP μ) F)))

    law-filter : ∀ P (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) →
      _≈ᴹ_ {LX} (law (PPPᵖ μ N b) (filterL P)) (PPP (restrict P μ))
    law-filter P μ N b F = trans (law-PPPᵖ (filterL P) μ N b F) (PPP-filter P μ N (restrictᶜ-bd P μ N b) F)

    law-filterᶜ : ∀ P (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) →
      _≈ᴹ_ {LX} (law (PPPᵖ μ N b) (filterL (notH P))) (PPP (restrict (notH P) μ))
    law-filterᶜ P μ N b F = law-filter (notH P) μ N b F

    restrict-Indep₂ : ∀ P (μ : C.Pre (XW X)) N (b : massP {X} μ ⊑ natE N) →
      Indep₂ (PPPᵖ μ N b) (filterL P) (filterL (notH P))
    restrict-Indep₂ P μ N b F = begin
      ∫ᴹ {LL X X} (law Pr (both P)) F                        ≈⟨ law-PPPᵖ (both P) μ N b F ⟩
      ∫ᴹ {LL X X} (mapM {LX} {LL X X} (both P) (PPP μ)) F    ≈⟨ PPP-restrict P μ F ⟩
      ∫ᴹ {LL X X} (prodPre (PPP (restrict P μ)) (PPP (restrict (notH P) μ))) F
        ≈⟨ prod-cong {LX} {LX} (λ G → sym (law-filter P μ N b G)) (λ G → sym (law-filterᶜ P μ N b G)) F ⟩
      ∫ᴹ {LL X X} (prodPre (law Pr (filterL P)) (law Pr (filterL (notH P)))) F ∎
      where
        open SetoidReasoning setoid
        Pr = PPPᵖ μ N b
