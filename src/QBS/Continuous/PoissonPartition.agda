{-# OPTIONS --safe --without-K #-}

-- The Poisson process on the cells of a finite partition (plan 08, item 74).  A family `P : Fin k → Hom S X BoolQ` of
-- decidable sets that is pairwise disjoint and covers μ-almost all of X (`Disjoint`, `Covers μ`), for s-finite μ:
--   * `PPP-cells`: (filterL P₀ , … , filterL P_{k−1})₊ (PPP μ) ≈ᴹ ⊗ᵢ PPP (1_{Pᵢ} · μ), at any mass;
--   * `cells-Indep`: for μ of bounded mass, the k subsequences are independent under `PPPᵖ μ`.
-- A partition given as a map c : X ⇒ `FinQ k`, the finite discrete space (the coproduct of k points), is the family
-- `cell c i`, which is disjoint and covers every μ (`cell-disjoint`, `cell-covers`).
-- Route: induction on k, splitting off P₀ with `PoissonRestrict.PPP-restrict`; the remaining subsequences are those of
-- the complement of P₀ (`filterL-sub`, by disjointness), and 1_{P₀ᶜ} · μ is covered by the other sets
-- (`rest-covers`).  The empty family covers only the zero measure, whose process is the point mass at nil (`PPP-prob`).
module QBS.Continuous.PoissonPartition where

open import Level using (Lift; lift; lower)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_; suc-injective)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Unit.Polymorphic.Base using (tt)
open import Relation.Nullary.Decidable.Core using (does; yes; no)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Relation.Binary.PropositionalEquality.Core as ≡
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ; pairQ; 1Q)
open import QBS.Complete using (ΣQ; copairΣ)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ProdMap using (module ProdMap)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Independence using (module Independence)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.PoissonKernel using (module PoissonKernel)
open import QBS.Continuous.ListSplit using (module ListSplit)
open import QBS.Continuous.PoissonRestrict using (module PoissonRestrict)

module PoissonPartition (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; *-identityˡ;
           *-identityʳ; setoid; _≤_; ≤-reflexive)
    renaming (Carrier to ∣A∣)
  open Exp A using (natE)
  open BoolOn S using (BoolQ; boolQ; trueQ; falseQ; constQ; ifQ)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; ∫ᴹ-η; _≈ᴹ_; mapM; module C)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open FatouAux lem₁ using (addX)
  open Product (lemOf lem₁) using (prodPre; prod-cong; cmul)
  open ProdMap (lemOf lem₁) using (_×H_; map-prod; mapM-id)
  open FinProd lem₁ using (ΠQ; tupleQ; prodⁿ; prodⁿ-cong)
  open Independence lem₁ using (Indep)
  open ListQ lem₁ using (Pow; ListQ; nilH; consH)
  open PoissonProcess lem₁ using (PPP; PPPᵖ; PPP-prob)
  open PoissonKernel lem₁ using (PPP-cong)
  open ListSplit lem₁ using (LL)
  open PoissonRestrict lem₁
    using (notH; ind; restrict; filterL; filterL-in; filterL-out; both; PPP-restrict; restrict-bd; law-PPPᵖ; law-filter)
  open QBS
  open Hom

  module _ {X : QBS S} where

    private
      LX = ListQ X

    Disjoint : ∀ {k} → (Fin k → Hom S X BoolQ) → Set₁
    Disjoint {k} P = ∀ x (i j : Fin k) → Setoid._≈_ (Carrier BoolQ) (map (P i) ⟨$⟩ x) trueQ →
      Setoid._≈_ (Carrier BoolQ) (map (P j) ⟨$⟩ x) trueQ → i ≡ j

    -- the number of the sets that contain x
    sumInd : ∀ k → (Fin k → Hom S X BoolQ) → Hom S X WQ
    sumInd zero P = constW 0#
    sumInd (suc k) P = addX (ind (P zero)) (sumInd k (λ i → P (suc i)))

    Covers : ∀ {k} → C.Pre (XW X) → (Fin k → Hom S X BoolQ) → Set₁
    Covers {k} μ P = _≈ᴹ_ {X} (restrictW μ) μ
      where restrictW = reweightPre {X} (sumInd k P)

    cells : ∀ k (P : Fin k → Hom S X BoolQ) → Hom S LX (ΠQ k (λ _ → LX))
    cells k P = tupleQ k (λ _ → LX) (λ i → filterL (P i))

    ----------------------------------------------------------------------------
    -- membership, as a Boolean

    private
      Is : ∣ BoolQ ∣ → ∣ BoolQ ∣ → Set₁
      Is = Setoid._≈_ (Carrier BoolQ)

      dichotomy : ∀ b → Is b trueQ ⊎ Is b falseQ
      dichotomy (inj₁ _) = inj₁ (Setoid.refl (Carrier BoolQ))
      dichotomy (inj₂ _) = inj₂ (Setoid.refl (Carrier BoolQ))

      ind-true : ∀ (Q : Hom S X BoolQ) x → Is (map Q ⟨$⟩ x) trueQ → map (ind Q) ⟨$⟩ x ≈ 1#
      ind-true Q x e = Func.cong (map (ifQ {WQ} 1# 0#)) e

      ind-false : ∀ (Q : Hom S X BoolQ) x → Is (map Q ⟨$⟩ x) falseQ → map (ind Q) ⟨$⟩ x ≈ 0#
      ind-false Q x e = Func.cong (map (ifQ {WQ} 1# 0#)) e

      notH-true : ∀ (Q : Hom S X BoolQ) x → Is (map Q ⟨$⟩ x) trueQ → Is (map (notH Q) ⟨$⟩ x) falseQ
      notH-true Q x e = Func.cong (map (ifQ {BoolQ} falseQ trueQ)) e

      notH-false : ∀ (Q : Hom S X BoolQ) x → Is (map Q ⟨$⟩ x) falseQ → Is (map (notH Q) ⟨$⟩ x) trueQ
      notH-false Q x e = Func.cong (map (ifQ {BoolQ} falseQ trueQ)) e

    -- in a disjoint family a point of one set is in no other
    first-false : ∀ {k} (P : Fin (suc k) → Hom S X BoolQ) → Disjoint P → ∀ i x →
      Setoid._≈_ (Carrier BoolQ) (map (P zero) ⟨$⟩ x) trueQ → Setoid._≈_ (Carrier BoolQ) (map (P (suc i)) ⟨$⟩ x) falseQ
    first-false P dis i x e₀ with dichotomy (map (P (suc i)) ⟨$⟩ x)
    ... | inj₂ e = e
    ... | inj₁ e with dis x zero (suc i) e₀ e
    ...   | ()

    other : ∀ {k} (P : Fin (suc k) → Hom S X BoolQ) → Disjoint P → ∀ j x →
      Setoid._≈_ (Carrier BoolQ) (map (P (suc j)) ⟨$⟩ x) trueQ → Setoid._≈_ (Carrier BoolQ) (map (P zero) ⟨$⟩ x) falseQ
    other P dis j x e with dichotomy (map (P zero) ⟨$⟩ x)
    ... | inj₂ e₀ = e₀
    ... | inj₁ e₀ with dis x zero (suc j) e₀ e
    ...   | ()

    ----------------------------------------------------------------------------
    -- the subsequence of a set inside the complement of a disjoint one

    module _ (P₀ Q : Hom S X BoolQ) (dis : ∀ x → Is (map P₀ ⟨$⟩ x) trueQ → Is (map Q ⟨$⟩ x) falseQ) where

      private
        outer = filterL (notH P₀)

        _≈ᴸ_ : ∣ LX ∣ → ∣ LX ∣ → Set₁
        _≈ᴸ_ = Setoid._≈_ (Carrier LX)

        open Setoid (Carrier LX) using () renaming (refl to reflᴸ; sym to symᴸ; trans to transᴸ)

        drop : ∀ x xs → Is (map P₀ ⟨$⟩ x) trueQ →
          (map (filterL Q) ⟨$⟩ (map outer ⟨$⟩ xs)) ≈ᴸ (map (filterL Q) ⟨$⟩ xs) →
          (map (filterL Q) ⟨$⟩ (map outer ⟨$⟩ (map consH ⟨$⟩ (x , xs)))) ≈ᴸ (map (filterL Q) ⟨$⟩ (map consH ⟨$⟩ (x , xs)))
        drop x xs e ih = transᴸ (Func.cong (map (filterL Q)) (filterL-out (notH P₀) x xs (notH-true P₀ x e)))
          (transᴸ ih (symᴸ (filterL-out Q x xs (dis x e))))

        keep : ∀ x xs → Is (map P₀ ⟨$⟩ x) falseQ →
          (map (filterL Q) ⟨$⟩ (map outer ⟨$⟩ xs)) ≈ᴸ (map (filterL Q) ⟨$⟩ xs) →
          (map (filterL Q) ⟨$⟩ (map outer ⟨$⟩ (map consH ⟨$⟩ (x , xs)))) ≈ᴸ (map (filterL Q) ⟨$⟩ (map consH ⟨$⟩ (x , xs)))
        keep x xs e ih = [ keep-in , keep-out ]′ (dichotomy (map Q ⟨$⟩ x))
          where
            outer-cons = Func.cong (map (filterL Q)) (filterL-in (notH P₀) x xs (notH-false P₀ x e))
            keep-in : Is (map Q ⟨$⟩ x) trueQ → _
            keep-in q = transᴸ outer-cons (transᴸ (filterL-in Q x (map outer ⟨$⟩ xs) q)
              (transᴸ (Func.cong (map consH) (Setoid.refl (Carrier X) , ih)) (symᴸ (filterL-in Q x xs q))))
            keep-out : Is (map Q ⟨$⟩ x) falseQ → _
            keep-out q = transᴸ outer-cons
              (transᴸ (filterL-out Q x (map outer ⟨$⟩ xs) q) (transᴸ ih (symᴸ (filterL-out Q x xs q))))

        sub-cons : ∀ x xs →
          (map (filterL Q) ⟨$⟩ (map outer ⟨$⟩ xs)) ≈ᴸ (map (filterL Q) ⟨$⟩ xs) →
          (map (filterL Q) ⟨$⟩ (map outer ⟨$⟩ (map consH ⟨$⟩ (x , xs)))) ≈ᴸ (map (filterL Q) ⟨$⟩ (map consH ⟨$⟩ (x , xs)))
        sub-cons x xs ih = [ (λ e → drop x xs e ih) , (λ e → keep x xs e ih) ]′ (dichotomy (map P₀ ⟨$⟩ x))

      filterL-sub : ∀ xs → Setoid._≈_ (Carrier LX)
        (map (filterL Q) ⟨$⟩ (map (filterL (notH P₀)) ⟨$⟩ xs)) (map (filterL Q) ⟨$⟩ xs)
      filterL-sub (n , p) = go (lower n) p
        where
          go : ∀ n (p : ∣ Pow X n ∣) → (map (filterL Q) ⟨$⟩ (map outer ⟨$⟩ (lift n , p))) ≈ᴸ (map (filterL Q) ⟨$⟩ (lift n , p))
          go zero p = reflᴸ
          go (suc n) (x , p) = sub-cons x (lift n , p) (go n p)

    cells-sub : ∀ k (P₀ : Hom S X BoolQ) (Q : Fin k → Hom S X BoolQ) →
      (∀ i x → Is (map P₀ ⟨$⟩ x) trueQ → Is (map (Q i) ⟨$⟩ x) falseQ) → ∀ xs →
      Setoid._≈_ (Carrier (ΠQ k (λ _ → LX)))
        (map (cells k Q) ⟨$⟩ (map (filterL (notH P₀)) ⟨$⟩ xs)) (map (cells k Q) ⟨$⟩ xs)
    cells-sub zero P₀ Q dis xs = Setoid.refl (Carrier (ΠQ zero (λ _ → LX)))
    cells-sub (suc k) P₀ Q dis xs =
      filterL-sub P₀ (Q zero) (dis zero) xs , cells-sub k P₀ (λ i → Q (suc i)) (λ i → dis (suc i)) xs

    ----------------------------------------------------------------------------
    -- the other sets partition the complement of the first

    module _ {k} (μ : C.Pre (XW X)) (P : Fin (suc k) → Hom S X BoolQ) (dis : Disjoint P) where

      private
        P′ : Fin k → Hom S X BoolQ
        P′ i = P (suc i)
        μ′ = restrict (notH (P zero)) μ

      rest-disjoint : Disjoint P′
      rest-disjoint x i j ei ej = suc-injective (dis x (suc i) (suc j) ei ej)

      private
        -- 1_{P₀ᶜ} · (s f) = (1_{P₀} + s) · (1_{P₀ᶜ} f)
        mask : ∀ (b : ∣ BoolQ ∣) s f →
          (map (ifQ {WQ} 1# 0#) ⟨$⟩ (map (ifQ {BoolQ} falseQ trueQ) ⟨$⟩ b)) * (s * f) ≈
          ((map (ifQ {WQ} 1# 0#) ⟨$⟩ b) + s) * ((map (ifQ {WQ} 1# 0#) ⟨$⟩ (map (ifQ {BoolQ} falseQ trueQ) ⟨$⟩ b)) * f)
        mask (inj₁ _) s f = trans (zeroˡ _) (sym (trans (*-cong refl (zeroˡ _)) (zeroʳ _)))
        mask (inj₂ _) s f = trans (*-identityˡ _) (sym (*-cong (+-identityˡ _) (*-identityˡ _)))

        -- 1_{P₀ᶜ} absorbs a factor that vanishes on P₀
        absorb-at : ∀ (b : ∣ BoolQ ∣) a f → (Setoid._≈_ (Carrier BoolQ) b trueQ → a ≈ 0#) →
          (map (ifQ {WQ} 1# 0#) ⟨$⟩ (map (ifQ {BoolQ} falseQ trueQ) ⟨$⟩ b)) * (a * f) ≈ a * f
        absorb-at (inj₁ _) a f h = trans (zeroˡ _) (sym (trans (*-cong (h (Setoid.refl (Carrier BoolQ))) refl) (zeroˡ _)))
        absorb-at (inj₂ _) a f h = *-identityˡ _

      rest-covers : Covers μ P → Covers μ′ P′
      rest-covers cov F = begin
        ∫ᴹ {X} (reweightPre {X} s′ μ′) F          ≈⟨ ∫ᴹ-reweight {X} s′ μ′ F ⟩
        ∫ᴹ {X} μ′ (mulH {X} s′ F)                 ≈⟨ ∫ᴹ-reweight {X} d μ (mulH {X} s′ F) ⟩
        ∫ᴹ {X} μ (mulH {X} d (mulH {X} s′ F))
          ≈⟨ ∫ᴹ-cong {X} μ {mulH {X} d (mulH {X} s′ F)} {mulH {X} sa dF}
               (λ x → mask (map (P zero) ⟨$⟩ x) (map s′ ⟨$⟩ x) (map F ⟨$⟩ x)) ⟩
        ∫ᴹ {X} μ (mulH {X} sa dF)                 ≈⟨ sym (∫ᴹ-reweight {X} sa μ dF) ⟩
        ∫ᴹ {X} (reweightPre {X} sa μ) dF          ≈⟨ cov dF ⟩
        ∫ᴹ {X} μ dF                               ≈⟨ sym (∫ᴹ-reweight {X} d μ F) ⟩
        ∫ᴹ {X} μ′ F ∎
        where
          open SetoidReasoning setoid
          s′ = sumInd k P′
          sa = sumInd (suc k) P
          d = ind (notH (P zero))
          dF = mulH {X} d F

      -- the measures of the other cells do not change
      rest-restrict : ∀ i → _≈ᴹ_ {X} (restrict (P′ i) μ′) (restrict (P′ i) μ)
      rest-restrict i F = begin
        ∫ᴹ {X} (restrict (P′ i) μ′) F             ≈⟨ ∫ᴹ-reweight {X} di μ′ F ⟩
        ∫ᴹ {X} μ′ (mulH {X} di F)                 ≈⟨ ∫ᴹ-reweight {X} d μ (mulH {X} di F) ⟩
        ∫ᴹ {X} μ (mulH {X} d (mulH {X} di F))
          ≈⟨ ∫ᴹ-cong {X} μ {mulH {X} d (mulH {X} di F)} {mulH {X} di F} absorb ⟩
        ∫ᴹ {X} μ (mulH {X} di F)                  ≈⟨ sym (∫ᴹ-reweight {X} di μ F) ⟩
        ∫ᴹ {X} (restrict (P′ i) μ) F ∎
        where
          open SetoidReasoning setoid
          di = ind (P′ i)
          d = ind (notH (P zero))
          absorb : ∀ x → map (mulH {X} d (mulH {X} di F)) ⟨$⟩ x ≈ map (mulH {X} di F) ⟨$⟩ x
          absorb x = absorb-at (map (P zero) ⟨$⟩ x) (map di ⟨$⟩ x) (map F ⟨$⟩ x)
            (λ e → ind-false (P′ i) x (first-false P dis i x e))

    ----------------------------------------------------------------------------
    -- the law of the subsequences

    private
      -- the empty family covers only the zero measure
      covers-nil : ∀ (P : Fin zero → Hom S X BoolQ) (μ : C.Pre (XW X)) → Covers μ P → massP {X} μ ≈ 0#
      covers-nil P μ cov = trans (sym (cov (constW 1#))) (trans (∫ᴹ-reweight {X} (constW 0#) μ (constW 1#))
        (trans (∫ᴹ-cong {X} μ {mulH {X} (constW 0#) (constW 1#)} {mulH {X} (constW 0#) (constW 1#)} (λ _ → refl))
          (trans (cmul μ 0# (constW 1#)) (zeroˡ _))))

      -- the empty family: μ is zero, so PPP μ has mass 1 and is concentrated anywhere
      cells-nil : ∀ (P : Fin zero → Hom S X BoolQ) (μ : C.Pre (XW X)) → Covers μ P →
        _≈ᴹ_ {ΠQ zero (λ _ → LX)} (mapM {LX} {ΠQ zero (λ _ → LX)} (cells zero P) (PPP μ))
          (prodⁿ zero (λ _ → LX) (λ i → PPP (restrict (P i) μ)))
      cells-nil P μ cov F = begin
        ∫ᴹ {Z} (mapM {LX} {Z} (cells zero P) (PPP μ)) F   ≈⟨ ∫ᴹ-map {LX} {Z} (cells zero P) (PPP μ) F ⟩
        ∫ᴹ {LX} (PPP μ) (_∘H_ S F (cells zero P))
          ≈⟨ ∫ᴹ-cong {LX} (PPP μ) {_∘H_ S F (cells zero P)} {mulH {LX} (constW {LX} c) (constW {LX} 1#)}
               (λ _ → sym (*-identityʳ c)) ⟩
        ∫ᴹ {LX} (PPP μ) (mulH {LX} (constW {LX} c) (constW {LX} 1#))   ≈⟨ cmul (PPP μ) c (constW {LX} 1#) ⟩
        c * massP {LX} (PPP μ)                    ≈⟨ trans (*-cong refl (PPP-prob μ 0 none)) (*-identityʳ c) ⟩
        c                                         ≈⟨ sym (∫ᴹ-η {Z} tt F) ⟩
        ∫ᴹ {Z} (prodⁿ zero (λ _ → LX) (λ i → PPP (restrict (P i) μ))) F ∎
        where
          open SetoidReasoning setoid
          Z = ΠQ zero (λ _ → LX)
          c = map F ⟨$⟩ tt
          none : massP {X} μ ≤ natE 0
          none = ≤-reflexive (covers-nil P μ cov)

    private
      -- integrating along (id × g) is integrating against the push-forward of the second factor
      push-snd : ∀ {Y Z : QBS S} (p : C.Pre (XW LX)) (q : C.Pre (XW Y)) (g : Hom S Y Z) (F : Hom S (_×Q_ S LX Z) WQ) →
        ∫ᴹ {_×Q_ S LX Y} (prodPre p q) (_∘H_ S F (idH S {LX} ×H g)) ≈
        ∫ᴹ {_×Q_ S LX Z} (prodPre p (mapM {Y} {Z} g q)) F
      push-snd {Y} {Z} p q g F = trans (sym (∫ᴹ-map {_×Q_ S LX Y} {_×Q_ S LX Z} (idH S {LX} ×H g) (prodPre p q) F))
        (trans (map-prod (idH S {LX}) g p q F) (prod-cong {LX} {Z} (mapM-id p) (λ _ → refl) F))

      -- the subsequences of P₀ … P_k, pointwise
      cells-pt : ∀ k (P : Fin (suc k) → Hom S X BoolQ) → Disjoint P → ∀ xs →
        Setoid._≈_ (Carrier (ΠQ (suc k) (λ _ → LX))) (map (cells (suc k) P) ⟨$⟩ xs)
          (map (_∘H_ S (idH S {LX} ×H cells k (λ i → P (suc i))) (both (P zero))) ⟨$⟩ xs)
      cells-pt k P dis xs = Setoid.refl (Carrier LX) ,
        Setoid.sym (Carrier (ΠQ k (λ _ → LX))) (cells-sub k (P zero) (λ i → P (suc i)) (first-false P dis) xs)

      -- the subsequences of P₀ … P_k are that of P₀ and those of the others among the rest
      cells-step : ∀ k (P : Fin (suc k) → Hom S X BoolQ) (μ : C.Pre (XW X)) → Disjoint P →
        (F : Hom S (ΠQ (suc k) (λ _ → LX)) WQ) →
        ∫ᴹ {LX} (PPP μ) (_∘H_ S F (cells (suc k) P)) ≈
        ∫ᴹ {LL X X} (prodPre (PPP (restrict (P zero) μ)) (PPP (restrict (notH (P zero)) μ)))
          (_∘H_ S F (idH S {LX} ×H cells k (λ i → P (suc i))))
      cells-step k P μ dis F = begin
        ∫ᴹ {LX} (PPP μ) (_∘H_ S F (cells (suc k) P))
          ≈⟨ ∫ᴹ-cong {LX} (PPP μ) {_∘H_ S F (cells (suc k) P)} {_∘H_ S G (both (P zero))}
               (λ xs → Func.cong (map F) (cells-pt k P dis xs)) ⟩
        ∫ᴹ {LX} (PPP μ) (_∘H_ S G (both (P zero)))            ≈⟨ sym (∫ᴹ-map {LX} {LL X X} (both (P zero)) (PPP μ) G) ⟩
        ∫ᴹ {LL X X} (mapM {LX} {LL X X} (both (P zero)) (PPP μ)) G    ≈⟨ PPP-restrict (P zero) μ G ⟩
        ∫ᴹ {LL X X} (prodPre (PPP (restrict (P zero) μ)) (PPP (restrict (notH (P zero)) μ))) G ∎
        where
          open SetoidReasoning setoid
          P′ : Fin k → Hom S X BoolQ
          P′ i = P (suc i)
          G = _∘H_ S F (idH S {LX} ×H cells k P′)

      -- the induction hypothesis on the rest, with the intensities of the other sets unchanged
      cells-tail : ∀ k (P : Fin (suc k) → Hom S X BoolQ) (μ : C.Pre (XW X)) → Disjoint P →
        _≈ᴹ_ {ΠQ k (λ _ → LX)}
          (mapM {LX} {ΠQ k (λ _ → LX)} (cells k (λ i → P (suc i))) (PPP (restrict (notH (P zero)) μ)))
          (prodⁿ k (λ _ → LX) (λ i → PPP (restrict (P (suc i)) (restrict (notH (P zero)) μ)))) →
        (F : Hom S (ΠQ (suc k) (λ _ → LX)) WQ) →
        ∫ᴹ {ΠQ (suc k) (λ _ → LX)} (prodPre (PPP (restrict (P zero) μ))
          (mapM {LX} {ΠQ k (λ _ → LX)} (cells k (λ i → P (suc i))) (PPP (restrict (notH (P zero)) μ)))) F ≈
        ∫ᴹ {ΠQ (suc k) (λ _ → LX)} (prodⁿ (suc k) (λ _ → LX) (λ i → PPP (restrict (P i) μ))) F
      cells-tail k P μ dis IH F = prod-cong {LX} {ΠQ k (λ _ → LX)} (λ _ → refl)
        (λ H → trans (IH H) (prodⁿ-cong k (λ _ → LX)
          (λ i → PPP (restrict (P (suc i)) (restrict (notH (P zero)) μ))) (λ i → PPP (restrict (P (suc i)) μ))
          (λ i → PPP-cong (rest-restrict μ P dis i)) H)) F

    PPP-cells : ∀ k (P : Fin k → Hom S X BoolQ) (μ : C.Pre (XW X)) → Disjoint P → Covers μ P →
      _≈ᴹ_ {ΠQ k (λ _ → LX)} (mapM {LX} {ΠQ k (λ _ → LX)} (cells k P) (PPP μ))
        (prodⁿ k (λ _ → LX) (λ i → PPP (restrict (P i) μ)))
    PPP-cells zero P μ dis cov F = cells-nil P μ cov F
    PPP-cells (suc k) P μ dis cov F = begin
      ∫ᴹ {Z} (mapM {LX} {Z} (cells (suc k) P) (PPP μ)) F    ≈⟨ ∫ᴹ-map {LX} {Z} (cells (suc k) P) (PPP μ) F ⟩
      ∫ᴹ {LX} (PPP μ) (_∘H_ S F (cells (suc k) P))
        ≈⟨ trans (cells-step k P μ dis F) (push-snd p q (cells k P′) F) ⟩
      ∫ᴹ {Z} (prodPre p (mapM {LX} {Z′} (cells k P′) q)) F  ≈⟨ cells-tail k P μ dis IH F ⟩
      ∫ᴹ {Z} (prodⁿ (suc k) (λ _ → LX) (λ i → PPP (restrict (P i) μ))) F ∎
      where
        open SetoidReasoning setoid
        Z = ΠQ (suc k) (λ _ → LX)
        Z′ = ΠQ k (λ _ → LX)
        P′ = λ i → P (suc i)
        p = PPP (restrict (P zero) μ)
        q = PPP (restrict (notH (P zero)) μ)
        IH = PPP-cells k P′ _ (rest-disjoint μ P dis) (rest-covers μ P dis cov)

    cells-Indep : ∀ k (P : Fin k → Hom S X BoolQ) (μ : C.Pre (XW X)) N (b : massP {X} μ ≤ natE N) →
      Disjoint P → Covers μ P → Indep (PPPᵖ μ N b) k (λ _ → LX) (λ i → filterL (P i))
    cells-Indep k P μ N b dis cov F = begin
      ∫ᴹ {Z} (mapM {LX} {Z} (cells k P) (ιPre {LX} Pr)) F   ≈⟨ law-PPPᵖ (cells k P) μ N b F ⟩
      ∫ᴹ {Z} (mapM {LX} {Z} (cells k P) (PPP μ)) F          ≈⟨ PPP-cells k P μ dis cov F ⟩
      ∫ᴹ {Z} (prodⁿ k (λ _ → LX) (λ i → PPP (restrict (P i) μ))) F
        ≈⟨ prodⁿ-cong k (λ _ → LX) _ (λ i → mapM {LX} {LX} (filterL (P i)) (ιPre {LX} Pr))
             (λ i G → sym (law-filter (P i) μ N b G)) F ⟩
      ∫ᴹ {Z} (prodⁿ k (λ _ → LX) (λ i → mapM {LX} {LX} (filterL (P i)) (ιPre {LX} Pr))) F ∎
      where
        open SetoidReasoning setoid
        Z = ΠQ k (λ _ → LX)
        Pr = PPPᵖ μ N b

    ----------------------------------------------------------------------------
    -- a partition given by a map to the finite discrete space

  -- the coproduct of k points
  FinQ : ℕ → QBS S
  FinQ k = ΣQ S {I = Lift _ (Fin k)} (λ _ → 1Q S)

  finQ : ∀ {k} → Fin k → ∣ FinQ k ∣
  finQ i = lift i , tt

  isQ : ∀ {k} → Fin k → Hom S (FinQ k) BoolQ
  isQ {k} i = copairΣ S {I = Lift _ (Fin k)} (λ _ → 1Q S) (λ j → constQ {1Q S} {BoolQ} (boolQ (does (i ≟ lower j))))

  module _ {X : QBS S} {k : ℕ} (c : Hom S X (FinQ k)) where

    cell : Fin k → Hom S X BoolQ
    cell i = _∘H_ S (isQ i) c

    private
      does-true : ∀ {i j : Fin k} → Setoid._≈_ (Carrier BoolQ) (boolQ (does (i ≟ j))) trueQ → i ≡ j
      does-true {i} {j} e with i ≟ j
      ... | yes p = p
      ... | no _ with e
      ...   | ()

    cell-disjoint : Disjoint cell
    cell-disjoint x i j ei ej = ≡.trans (does-true ei) (≡.sym (does-true ej))

    cell-true : ∀ x → Setoid._≈_ (Carrier BoolQ) (map (cell (lower (proj₁ (map c ⟨$⟩ x)))) ⟨$⟩ x) trueQ
    cell-true x with lower (proj₁ (map c ⟨$⟩ x)) ≟ lower (proj₁ (map c ⟨$⟩ x))
    ... | yes _ = Setoid.refl (Carrier BoolQ)
    ... | no ne = ⊥-elim (ne ≡.refl)

  -- the number of sets of a disjoint family containing a point of the j-th one is 1
  private
    sum-none : ∀ {X : QBS S} k (P : Fin k → Hom S X BoolQ) x →
      (∀ i → Setoid._≈_ (Carrier BoolQ) (map (P i) ⟨$⟩ x) falseQ) → map (sumInd k P) ⟨$⟩ x ≈ 0#
    sum-none zero P x f = refl
    sum-none (suc k) P x f = trans (+-cong (Func.cong (map (ifQ {WQ} 1# 0#)) (f zero)) (sum-none k _ x (λ i → f (suc i))))
      (+-identityˡ _)

    sum-one : ∀ {X : QBS S} k (P : Fin k → Hom S X BoolQ) x (j : Fin k) → Disjoint P →
      Setoid._≈_ (Carrier BoolQ) (map (P j) ⟨$⟩ x) trueQ → map (sumInd k P) ⟨$⟩ x ≈ 1#
    sum-one (suc k) P x zero dis e = trans
      (+-cong (Func.cong (map (ifQ {WQ} 1# 0#)) e) (sum-none k (λ i → P (suc i)) x (λ i → first-false P dis i x e)))
      (+-identityʳ _)
    sum-one (suc k) P x (suc j) dis e = trans
      (+-cong (Func.cong (map (ifQ {WQ} 1# 0#)) (other P dis j x e))
        (sum-one k (λ i → P (suc i)) x j (λ y i i′ a b → suc-injective (dis y (suc i) (suc i′) a b)) e))
      (+-identityˡ _)

  -- the cells of a map to `FinQ k` cover every measure: each point is in exactly one
  cell-covers : ∀ {X : QBS S} {k} (c : Hom S X (FinQ k)) (μ : C.Pre (XW X)) → Covers μ (cell c)
  cell-covers {X} {k} c μ F = trans (∫ᴹ-reweight {X} (sumInd k (cell c)) μ F)
    (∫ᴹ-cong {X} μ {mulH {X} (sumInd k (cell c)) F} {F}
      (λ x → trans (*-cong (sum-one k (cell c) x _ (cell-disjoint c) (cell-true c x)) refl) (*-identityˡ _)))
