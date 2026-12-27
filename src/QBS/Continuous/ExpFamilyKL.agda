{-# OPTIONS --safe --without-K #-}

-- KL divergence inside an exponential family, and convexity of the log-partition (plan 07, item 61).
-- Fix a family (h, k, T) of `Continuous/ExpFamily` with finite statistics, two parameters η₁, η₂ with partitions Zᵢ,
-- normalisers nᵢ (Zᵢ · nᵢ ≈ 1) and log-partitions Aᵢ, and write P_i for the members, p for the density
-- e^{⟨η₁ − η₂, T⟩ + (A₂ − A₁)}.
--   * `expW-logS`: e^{log x} ≈ x for 0 < x < ∞ (the converse of `ExpWeight.log-expW`), so e^{Aᵢ} ≈ Zᵢ, and
--     `expW-neg-logS`: e^{−log x} ≈ n if x · n ≈ 1, so e^{−Aᵢ} ≈ nᵢ;
--   * `density-expFam`: p · P₂ ≈ᴹ P₁;
--   * `KLInt-expFam` (P₂ is a probability), `KL-expFam-nonneg`, `KL-exponent` (the divergence is
--     E_{P₁} of the exponent) and `KL-expFam`: KL(P₁ ‖ P₂) ≃ A₂ − A₁ − ⟨η₂ − η₁, E_{P₁}[T]⟩, for each
--     Tⱼ integrable under P₁ (`SignedExpect.Int`);
--   * `convex-A`: A₁ + ⟨η₂ − η₁, E_{P₁}[T]⟩ ≤ A₂ in the order of `Analysis/SignedOrder`, from Gibbs' inequality
--     (`KLDiv.KL-nonneg`).
--   * for `Continuous/ExpFamilyProj`: `∫probPre`, the integral against a member as one against h, and `Mass`,
--     expectations under a measure of mass 1.
-- Route: `density-expFam` moves all constants under ∫ dh (`∫probPre`) and compares the weights pointwise, from
-- e^{s+t} ≈ e^{s} e^{t} at the signed values (`ExpFamilyPostAux.atSg-dot`; `ExpFamilyKLAlg.exponent-sum`,
-- `change`); log p is the exponent at each point (`ExpWeight.log-expW-eq`), which is integrated as it stands, so no
-- integrability of log p is assumed; the expectation of the exponent from `Ex-+`, `Ex-scale` by induction on k.
module QBS.Continuous.ExpFamilyKL where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.ExpLower using (expC)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.LogNeg using (module LogNeg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
import QBS.Continuous.ExpFamilyKLAlg as KLAlg
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

module ExpFamilyKL (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc; *-identityˡ;
    *-identityʳ; +-identityˡ; +-identityʳ; +-comm; ≤-trans; ≤-reflexive; commutativeSemiring; setoid)
  open Bounded A using (Sg; _≃_; mk≃; ≃-sym; ≃-trans; +S-cong; 0S; _+S_; -S_; finite; signedRing)
  open Sg
  open SubSemiring finite using (Is-0)
  open NegExp lem using (negExp)
  open Weights lem using (WQ; constW)
  open SignedTest lem₁ using (SgT; posT; negT; FinT; FinTs; _+T_; scaleT; constT; FinT-+T; FinT-constT)
  open SignedLog lem₁ using (PosQ; logS; logP; logN; logP-fin; logN-fin)
  open SignedInf lem₁ using (ι∞; _≃∞_; _≤∞_; mk≃∞; mk≤∞; fromPos; ≃∞-trans; ≤∞-trans; ≤∞-refl; ι∞-cong)
  open SignedExpect lem₁ using (Int; Ex; Int-+; Int-scale; Ex-+; Ex-scale; bnd≈)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (reweightPre; ∫ᴹ-reweight; mulH)
  open SFiniteSum lem using (scalePre; ∫ᴹ-scale)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open Product lem using (cmul)
  open Entropy lem₁ using (logT; densPre; logPH; logNH; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL; KLInt-fin; KL-nonneg)
  open LogNeg lem using (UD)
  open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; exp-inv; log-expW-eq)
  open ExpFamily lem₁ using (dotT; FinT-dotT; weight; partition; probPre; probPre-mass; logPartition)
  open ExpFamilyPostAux lem₁ using (atSg-dot; atSg-+; atSg-const)
  open SgLinAlg signedRing using (Vec; _·_)
  open SignedOrder A using (_≤S_; mk≤S; ≤S-resp; ≃⇒≤S)
  open KLAlg.ExpFamilyKLAlg signedRing using (_−V_; exponent-sum; kl-value; sub-sub)
  open KLAlg.Weights commutativeSemiring using (change)
  open Hom

  ----------------------------------------------------------------------------
  -- exponential of the logarithm

  expW-logS : ∀ x (px : PosQ x) (bx : BndQ x) → expW (logS x px bx) ≈ x
  expW-logS x px bx = begin
    expC lem (logP x) * negExp (logN x)          ≈⟨ *-cong (sym (UD px bx)) refl ⟩
    (x * expC lem (logN x)) * negExp (logN x)    ≈⟨ *-assoc x _ _ ⟩
    x * (expC lem (logN x) * negExp (logN x))    ≈⟨ *-cong refl (exp-inv (logN-fin x px)) ⟩
    x * 1#                                       ≈⟨ *-identityʳ x ⟩
    x                                            ∎
    where open SetoidReasoning setoid

  -- e^{−log x} is the reciprocal
  expW-neg-logS : ∀ x (px : PosQ x) (bx : BndQ x) n → x * n ≈ 1# → expW (-S logS x px bx) ≈ n
  expW-neg-logS x px bx n xn = begin
    e⁻                          ≈⟨ sym (*-identityˡ e⁻) ⟩
    1# * e⁻                     ≈⟨ *-cong (sym xn) refl ⟩
    (x * n) * e⁻                ≈⟨ *-cong (*-comm x n) refl ⟩
    (n * x) * e⁻                ≈⟨ *-assoc n x e⁻ ⟩
    n * (x * e⁻)                ≈⟨ *-cong refl (*-cong (sym (expW-logS x px bx)) refl) ⟩
    n * (expW l * e⁻)           ≈⟨ *-cong refl (sym (expW-+ l (-S l))) ⟩
    n * expW (l +S (-S l))
      ≈⟨ *-cong refl (trans (expW-cong {l +S (-S l)} {0S} (Bounded.+S-inverseʳ A l)) expW-0) ⟩
    n * 1#                      ≈⟨ *-identityʳ n ⟩
    n                           ∎
    where
      open SetoidReasoning setoid
      l = logS x px bx
      e⁻ = expW (-S l)

  ----------------------------------------------------------------------------
  -- the integral against a member, as an integral against h

  ∫probPre : ∀ {X : QBS S} (h : Pre (XW X)) (w g : Hom S X WQ) (n : Cut) →
    ∫ᴹ {X} (scalePre {X} n (reweightPre {X} w h)) g ≈ ∫ᴹ {X} h (mulH {X} (constW {X} n) (mulH {X} w g))
  ∫probPre {X} h w g n = trans (∫ᴹ-scale {X} n (reweightPre {X} w h) g)
    (trans (*-cong refl (∫ᴹ-reweight {X} w h g)) (sym (cmul h n (mulH {X} w g))))

  ----------------------------------------------------------------------------
  -- expectations under a measure of mass 1

  module Mass {X : QBS S} (P : Pre (XW X)) (P1 : ∫ᴹ {X} P (constW {X} 1#) ≈ 1#) where

    ∫const : ∀ a → ∫ᴹ {X} P (constW {X} a) ≈ a
    ∫const a = trans (∫ᴹ-cong {X} P {constW {X} a} {mulH {X} (constW {X} a) (constW {X} 1#)}
        (λ x → sym (*-identityʳ a)))
      (trans (cmul P a (constW {X} 1#)) (trans (*-cong refl P1) (*-identityʳ a)))

    Int-const : ∀ c → Int P (constT {X} c)
    Int-const c = bnd≈ {X} {∫ᴹ {X} P (constW {X} (pos c))} {pos c} (∫const (pos c)) (pos-fin c)
                , bnd≈ {X} {∫ᴹ {X} P (constW {X} (neg c))} {neg c} (∫const (neg c)) (neg-fin c)

    Ex-const : ∀ c → Ex P (constT {X} c) (Int-const c) ≃ c
    Ex-const c = mk≃ 0# Is-0 (+-cong (+-cong (∫const (pos c)) (sym (∫const (neg c)))) refl)

    -- E⟨η, T⟩ = ⟨η, E T⟩
    Int-dot : ∀ k (η : Vec k) (T : Fin k → SgT X) → (∀ j → Int P (T j)) → Int P (dotT k η T)
    Int-dot zero η T i = Int-const 0S
    Int-dot (suc k) η T i = Int-+ P {scaleT (η zero) (T zero)} {dotT k (λ j → η (suc j)) (λ j → T (suc j))}
      (Int-scale P (η zero) {T zero} (i zero))
      (Int-dot k (λ j → η (suc j)) (λ j → T (suc j)) (λ j → i (suc j)))

    Ex-dot : ∀ k (η : Vec k) (T : Fin k → SgT X) (i : ∀ j → Int P (T j)) →
      Ex P (dotT k η T) (Int-dot k η T i) ≃ η · (λ j → Ex P (T j) (i j))
    Ex-dot zero η T i = Ex-const 0S
    Ex-dot (suc k) η T i = ≃-trans (Ex-+ P (scaleT (η zero) (T zero)) (dotT k η′ T′)
        (Int-scale P (η zero) {T zero} (i zero)) (Int-dot k η′ T′ i′))
      (+S-cong (Ex-scale P (η zero) (T zero) (i zero)) (Ex-dot k η′ T′ i′))
      where
        η′ = λ j → η (suc j)
        T′ = λ j → T (suc j)
        i′ = λ j → i (suc j)

  ----------------------------------------------------------------------------
  -- the two orders

  private
    ι∞≤⇒≤S : ∀ x y → ι∞ x ≤∞ ι∞ y → x ≤S y
    ι∞≤⇒≤S x y (mk≤∞ κ κf le) = mk≤S κ κf le

    -- 0 ≤ b − a gives a ≤ b
    0≤-sub : ∀ a b → 0S ≤S b +S (-S a) → a ≤S b
    0≤-sub a b (mk≤S κ κf le) = mk≤S κ κf (≤-trans (≤-reflexive (+-cong
        (sym (trans (+-identityˡ (neg b + pos a)) (+-comm (neg b) (pos a)))) (refl {κ})))
      (≤-trans le (≤-reflexive (+-cong (+-identityʳ (pos b + neg a)) (refl {κ})))))

  ----------------------------------------------------------------------------
  -- two members of one family

  module Members {X : QBS S} (h : Pre (XW X)) (k : ℕ) (T : Fin k → SgT X) (fin : FinTs T)
    (η₁ η₂ : Vec k) (n₁ n₂ : Cut)
    (hn₁ : partition h k η₁ T * n₁ ≈ 1#) (hn₂ : partition h k η₂ T * n₂ ≈ 1#)
    (pz₁ : PosQ (partition h k η₁ T)) (bz₁ : BndQ (partition h k η₁ T))
    (pz₂ : PosQ (partition h k η₂ T)) (bz₂ : BndQ (partition h k η₂ T)) where

    P₁ P₂ : Pre (XW X)
    P₁ = probPre h k η₁ T n₁ hn₁
    P₂ = probPre h k η₂ T n₂ hn₂

    A₁ A₂ : Sg
    A₁ = logPartition h k η₁ T pz₁ bz₁
    A₂ = logPartition h k η₂ T pz₂ bz₂

    -- the exponent ⟨η₁ − η₂, T⟩ + (A₂ − A₁) and the density p of P₁ with respect to P₂
    exponent : SgT X
    exponent = dotT k (η₁ −V η₂) T +T constT (A₂ +S (-S A₁))

    density : Hom S X WQ
    density = expWT exponent

    private
      c : Sg
      c = A₂ +S (-S A₁)

      δ : Vec k
      δ = η₁ −V η₂

      Z₂ : Cut
      Z₂ = partition h k η₂ T

      w₁ w₂ : Hom S X WQ
      w₁ = weight k η₁ T
      w₂ = weight k η₂ T

      fe : FinT exponent
      fe = FinT-+T {f = dotT k δ T} {constT c} (FinT-dotT k δ T fin) (FinT-constT c)

      -- the signed exponents: (⟨δ, T⟩ + c) + ⟨η₂, T⟩ ≃ ⟨η₁, T⟩ + c, at each point
      sExp : X .QBS.∣_∣ → Sg
      sExp x = atSg exponent fe x

      sDot : Vec k → X .QBS.∣_∣ → Sg
      sDot η x = atSg (dotT k η T) (FinT-dotT k η T fin) x

      exponents : ∀ x → sExp x +S sDot η₂ x ≃ sDot η₁ x +S c
      exponents x = ≃-trans (+S-cong es (atSg-dot k η₂ fin x))
        (≃-trans (exponent-sum k η₁ η₂ v c) (+S-cong (≃-sym (atSg-dot k η₁ fin x)) (Bounded.≃-refl A {c})))
        where
          v : Vec k
          v j = atSg (T j) (fin j) x
          es : sExp x ≃ δ · v +S c
          es = ≃-trans (atSg-+ (FinT-dotT k δ T fin) (FinT-constT c) x)
            (+S-cong (atSg-dot k δ fin x) (atSg-const {X} c x))

      expW-c : expW c ≈ Z₂ * n₁
      expW-c = trans (expW-+ A₂ (-S A₁))
        (*-cong (expW-logS Z₂ pz₂ bz₂) (expW-neg-logS (partition h k η₁ T) pz₁ bz₁ n₁ hn₁))

      -- p · w₂ = w₁ · (Z₂ n₁), at each point
      density-weight : ∀ x → (map density ⟨$⟩ x) * (map w₂ ⟨$⟩ x) ≈ (map w₁ ⟨$⟩ x) * (Z₂ * n₁)
      density-weight x = begin
        expW (sExp x) * expW (sDot η₂ x)      ≈⟨ sym (expW-+ (sExp x) (sDot η₂ x)) ⟩
        expW (sExp x +S sDot η₂ x)
          ≈⟨ expW-cong {sExp x +S sDot η₂ x} {sDot η₁ x +S c} (exponents x) ⟩
        expW (sDot η₁ x +S c)                 ≈⟨ expW-+ (sDot η₁ x) c ⟩
        expW (sDot η₁ x) * expW c             ≈⟨ *-cong refl expW-c ⟩
        expW (sDot η₁ x) * (Z₂ * n₁)          ∎
        where open SetoidReasoning setoid

      changed : ∀ f → ∫ᴹ {X} h (mulH {X} (constW {X} n₂) (mulH {X} w₂ (mulH {X} density f))) ≈
                      ∫ᴹ {X} h (mulH {X} (constW {X} n₁) (mulH {X} w₁ f))
      changed f = ∫ᴹ-cong {X} h {mulH {X} (constW {X} n₂) (mulH {X} w₂ (mulH {X} density f))}
        {mulH {X} (constW {X} n₁) (mulH {X} w₁ f)}
        (λ x → change n₁ n₂ Z₂ (map w₁ ⟨$⟩ x) (map w₂ ⟨$⟩ x) (map density ⟨$⟩ x) (map f ⟨$⟩ x)
          (density-weight x) hn₂)

    -- ∫ d P₂-density = ∫ dP₁
    density-expFam : _≈ᴹ_ {X} (densPre P₂ density) P₁
    density-expFam f = trans (∫-dens P₂ density f) (trans (∫probPre h w₂ (mulH {X} density f) n₂)
      (trans (changed f) (sym (∫probPre h w₁ f n₁))))

    private
      P₁-mass : ∫ᴹ {X} P₁ (constW {X} 1#) ≈ 1#
      P₁-mass = probPre-mass h k η₁ T n₁ hn₁

      P₂-mass : ∫ᴹ {X} P₂ (constW {X} 1#) ≈ 1#
      P₂-mass = probPre-mass h k η₂ T n₂ hn₂

      density-norm : ∫ᴹ {X} P₂ density ≈ 1#
      density-norm = trans (∫ᴹ-cong {X} P₂ {density} {mulH {X} density (constW {X} 1#)} (λ x → sym (*-identityʳ _)))
        (trans (sym (∫-dens P₂ density (constW {X} 1#))) (trans (density-expFam (constW {X} 1#)) P₁-mass))

    KLInt-expFam : KLInt P₂ density
    KLInt-expFam = KLInt-fin P₂ density (bnd≈ {X} {∫ᴹ {X} P₂ (constW {X} 1#)} {1#} P₂-mass (SubSemiring.Is-1 finite))

    -- KL(P₁ ‖ P₂) ≥ 0, with no integrability of T
    KL-expFam-nonneg : (i : KLInt P₂ density) → fromPos 0# ≤∞ KL P₂ density i
    KL-expFam-nonneg i = KL-nonneg P₂ density i P₂-mass density-norm

    -- KL(P₁ ‖ P₂) is the expectation under P₁ of the exponent
    KL-exponent : (i : KLInt P₂ density) (ie : Int P₁ exponent) → KL P₂ density i ≃∞ ι∞ (Ex P₁ exponent ie)
    KL-exponent i ie = mk≃∞ 0# Is-0 (+-cong integrated refl)
      where
        l⁺ = _∘H_ S logPH density
        l⁻ = _∘H_ S logNH density
        e⁺ = posT exponent
        e⁻ = negT exponent
        -- log p is the exponent at each point; integrate the cross-added equality
        pt : ∀ x → map (addX l⁺ e⁻) ⟨$⟩ x ≈ map (addX e⁺ l⁻) ⟨$⟩ x
        pt x = log-expW-eq (atSg exponent fe x)
        integrated : ∫ᴹ {X} (densPre P₂ density) l⁺ + ∫ᴹ {X} P₁ e⁻ ≈
                     ∫ᴹ {X} P₁ e⁺ + ∫ᴹ {X} (densPre P₂ density) l⁻
        integrated = trans (+-cong (density-expFam l⁺) refl) (trans (sym (∫ᴹ-addX {X} P₁ l⁺ e⁻))
          (trans (∫ᴹ-cong {X} P₁ {addX l⁺ e⁻} {addX e⁺ l⁻} pt) (trans (∫ᴹ-addX {X} P₁ e⁺ l⁻)
          (+-cong refl (sym (density-expFam l⁻))))))

    module _ (int : ∀ j → Int P₁ (T j)) where

      open Mass P₁ P₁-mass

      -- E_{P₁}[T] and D = ⟨η₂ − η₁, E_{P₁}[T]⟩
      ET : Vec k
      ET j = Ex P₁ (T j) (int j)

      D : Sg
      D = (η₂ −V η₁) · ET

      private
        Int-exponent : Int P₁ exponent
        Int-exponent = Int-+ P₁ {dotT k δ T} {constT c} (Int-dot k δ T int) (Int-const c)

        Ex-exponent : Ex P₁ exponent Int-exponent ≃ (A₂ +S (-S A₁)) +S (-S D)
        Ex-exponent = ≃-trans (Ex-+ P₁ (dotT k δ T) (constT c) (Int-dot k δ T int) (Int-const c))
          (≃-trans (+S-cong (Ex-dot k δ T int) (Ex-const c)) (kl-value k η₁ η₂ ET c))

      KL-expFam : (i : KLInt P₂ density) → KL P₂ density i ≃∞ ι∞ ((A₂ +S (-S A₁)) +S (-S D))
      KL-expFam i = ≃∞-trans {KL P₂ density i} {ι∞ (Ex P₁ exponent Int-exponent)}
        (KL-exponent i Int-exponent) (ι∞-cong Ex-exponent)

      -- the same for a computed value v: users of this need not compare signed values that come out of this module with
      -- ones they write, which is expensive (`ExpFamilyKLOne`)
      KL-value : (v : Sg) → (A₂ +S (-S A₁)) +S (-S D) ≃ v → (i : KLInt P₂ density) → KL P₂ density i ≃∞ ι∞ v
      KL-value v e i = ≃∞-trans {KL P₂ density i} {ι∞ ((A₂ +S (-S A₁)) +S (-S D))} {ι∞ v} (KL-expFam i) (ι∞-cong e)

      convex-A : A₁ +S D ≤S A₂
      convex-A = 0≤-sub (A₁ +S D) A₂ (≤S-resp {0S} {0S} {(A₂ +S (-S A₁)) +S (-S D)} {A₂ +S (-S (A₁ +S D))}
          (Bounded.≃-refl A {0S}) (sub-sub A₂ A₁ D) nonneg)
        where
          nonneg : 0S ≤S (A₂ +S (-S A₁)) +S (-S D)
          nonneg = ι∞≤⇒≤S 0S ((A₂ +S (-S A₁)) +S (-S D))
            (≤∞-trans {fromPos 0#} {KL P₂ density KLInt-expFam} {ι∞ ((A₂ +S (-S A₁)) +S (-S D))}
              (KL-expFam-nonneg KLInt-expFam)
              (≤∞-refl {KL P₂ density KLInt-expFam} {ι∞ ((A₂ +S (-S A₁)) +S (-S D))} (KL-expFam KLInt-expFam)))
