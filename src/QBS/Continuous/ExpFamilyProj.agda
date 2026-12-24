{-# OPTIONS --safe --without-K #-}

-- The moment-matching member of an exponential family is the closest one (plan 07, item 62).
-- Fix a family (h, k, T) of `Continuous/ExpFamily` with finite statistics and a density q against the base h, and write
-- P = q · h and P_η for the member at η, with log-partition A(η).
--   * `ratio` = q e^{−⟨η,T⟩ + A(η)} is a density of P against P_η (`Against.ratio-expFam`: `ratio` · P_η ≈ᴹ P), so
--     D(P ‖ P_η) is `KL P_η ratio`, defined with no condition on q (`KLInt-ratio`);
--   * let q have mass 1, each Tⱼ be integrable under P and under P*, the member at η*, and E_{P*}[T] ≃ E_P[T].  Then for
--     every η, `pythagorean-expFam`: D(P ‖ P_η) ≃ D(P ‖ P*) + D(P* ‖ P_η), with D(P* ‖ P_η) the divergence of
--     `ExpFamilyKL.Members`, and `moment-matching-opt`: D(P ‖ P*) ≤ D(P ‖ P_η).
-- q may vanish and be unbounded, and the divergences from P may be +∞.  Existence of P* is not claimed.
-- Route: `ratio-expFam` from e^{⟨η,T⟩} e^{−⟨η,T⟩ + A} ≈ Z (`ExpFamilyKLAlg.Weights.cancel-weight`).  The two ratios of
-- P differ by the density of P* against P_η (`ExpFamilyKLAlg.shift-exponent`), so their logarithms differ by its
-- exponent u, also where q is 0 or ∞ (`ExpFamilyProjAux.log-expW-mul`); this identity is integrated against P as it
-- stands, and E_P[u] = E_{P*}[u] (`ExpFamilyKL.Mass`) = D(P* ‖ P_η) (`KL-exponent`).  Then `KL-expFam-nonneg`.
module QBS.Continuous.ExpFamilyProj where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpFamilyProjAux using (module ExpFamilyProjAux)
import QBS.Continuous.ExpFamilyKLAlg as KLAlg

module ExpFamilyProj (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-assoc; *-identityʳ;
    commutativeSemiring)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-sym; ≃-trans; +S-cong; 0S; _+S_; -S_; finite; signedRing)
  open SubSemiring finite using (Is-0; Is-1)
  open Weights lem using (WQ; constW)
  open SignedTest lem₁ using (SgT; posT; negT; FinT; FinTs; _+T_; -T_; constT; FinT-+T; FinT-negT; FinT-constT)
  open SignedLog lem₁ using (PosQ; logP; logN; logP-cong; logN-cong)
  open SignedInf lem₁ using (Sg∞; ι∞; _≃∞_; _≤∞_; _+∞_; mk≃∞; fromPos; ≃∞-refl; ≃∞-sym; ≃∞-trans; ≤∞-refl; ≤∞-trans;
    ι∞-cong; +∞-cong; +∞-comm; +∞-identityˡ; +∞-mono)
  open SignedExpect lem₁ using (Int; Ex; bnd≈)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (mulH)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open Entropy lem₁ using (logT; densPre; logPH; logNH; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL; KLInt-fin)
  open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-cong)
  open ExpFamily lem₁ using (dotT; FinT-dotT; weight; partition; probPre; probPre-mass; logPartition)
  open ExpFamilyPostAux lem₁ using (atSg-dot; atSg-+; atSg-neg; atSg-const)
  open ExpFamilyKL lem₁ using (expW-logS; ∫probPre; module Mass; module Members)
  open ExpFamilyProjAux lem₁ using (log-expW-mul)
  open SgLinAlg signedRing using (Vec; _·_)
  open KLAlg.ExpFamilyKLAlg signedRing using (_−V_; shift-values; dot-congʳ)
  open KLAlg.Weights commutativeSemiring using (cancel-weight)
  open import Algebra.Bundles using (CommutativeRing)
  open CommutativeRing signedRing using () renaming (+-assoc to +S-assoc; -‿inverseʳ to -S-inverseʳ;
    +-identityˡ to +S-identityˡ)
  open QBS
  open Hom

  private
    expW-shift : ∀ a (s t r : Sg) → s +S t ≃ r → (a * expW s) * expW t ≈ a * expW r
    expW-shift a s t r e = trans (*-assoc a (expW s) (expW t))
      (*-cong (refl {a}) (trans (sym (expW-+ s t)) (expW-cong {s +S t} {r} e)))

  ----------------------------------------------------------------------------
  -- the density of q · h against a member

  module Against {X : QBS S} (h : Pre (XW X)) (q : Hom S X WQ) (k : ℕ) (T : Fin k → SgT X) (fin : FinTs T)
    (η : Vec k) (n : Cut) (hn : partition h k η T * n ≈ 1#)
    (pz : PosQ (partition h k η T)) (bz : BndQ (partition h k η T)) where

    P Pη : Pre (XW X)
    P = densPre h q
    Pη = probPre h k η T n hn

    Aη : Sg
    Aη = logPartition h k η T pz bz

    -- −⟨η, T⟩ + A(η), and the density q e^{−⟨η,T⟩ + A(η)} of P against P_η
    tilt : SgT X
    tilt = (-T (dotT k η T)) +T constT Aη

    ratio : Hom S X WQ
    ratio = mulH {X} q (expWT tilt)

    fDot : FinT (dotT k η T)
    fDot = FinT-dotT k η T fin

    fTilt : FinT tilt
    fTilt = FinT-+T {f = -T (dotT k η T)} {constT Aη} (FinT-negT {f = dotT k η T} fDot) (FinT-constT Aη)

    tilt-at : ∀ x → atSg tilt fTilt x ≃ (-S atSg (dotT k η T) fDot x) +S Aη
    tilt-at x = ≃-trans (atSg-+ (FinT-negT {f = dotT k η T} fDot) (FinT-constT Aη) x)
      (+S-cong (atSg-neg fDot x) (atSg-const {X} Aη x))

    private
      cancel : ∀ s → s +S ((-S s) +S Aη) ≃ Aη
      cancel s = ≃-trans (≃-sym (+S-assoc s (-S s) Aη))
        (≃-trans (+S-cong (-S-inverseʳ s) (≃-refl {Aη})) (+S-identityˡ Aη))

      -- e^{⟨η, T⟩} e^{−⟨η,T⟩ + A} ≈ Z
      weight-tilt : ∀ x → (map (weight k η T) ⟨$⟩ x) * (map (expWT tilt) ⟨$⟩ x) ≈ partition h k η T
      weight-tilt x = trans (sym (expW-+ s t)) (trans (expW-cong {s +S t} {Aη} sum) (expW-logS _ pz bz))
        where
          s = atSg (dotT k η T) fDot x
          t = atSg tilt fTilt x
          sum : s +S t ≃ Aη
          sum = ≃-trans (+S-cong (≃-refl {s}) (tilt-at x)) (cancel s)

    ratio-expFam : _≈ᴹ_ {X} (densPre Pη ratio) P
    ratio-expFam f = trans (∫-dens Pη ratio f) (trans (∫probPre h (weight k η T) (mulH {X} ratio f) n)
      (trans (∫ᴹ-cong {X} h {mulH {X} (constW {X} n) (mulH {X} (weight k η T) (mulH {X} ratio f))} {mulH {X} q f}
        (λ x → cancel-weight n (partition h k η T) (map (weight k η T) ⟨$⟩ x) (map (expWT tilt) ⟨$⟩ x)
          (map q ⟨$⟩ x) (map f ⟨$⟩ x) (weight-tilt x) hn))
        (sym (∫-dens h q f))))

    KLInt-ratio : KLInt Pη ratio
    KLInt-ratio = KLInt-fin Pη ratio
      (bnd≈ {X} {∫ᴹ {X} Pη (constW {X} 1#)} {1#} (probPre-mass h k η T n hn) Is-1)

  ----------------------------------------------------------------------------
  -- the projection

  module Projection {X : QBS S} (h : Pre (XW X)) (q : Hom S X WQ) (q-mass : ∫ᴹ {X} h q ≈ 1#)
    (k : ℕ) (T : Fin k → SgT X) (fin : FinTs T)
    (η* : Vec k) (n* : Cut) (hn* : partition h k η* T * n* ≈ 1#)
    (pz* : PosQ (partition h k η* T)) (bz* : BndQ (partition h k η* T))
    (int : ∀ j → Int (densPre h q) (T j)) (int* : ∀ j → Int (probPre h k η* T n* hn*) (T j))
    (moments : ∀ j → Ex (densPre h q) (T j) (int j) ≃ Ex (probPre h k η* T n* hn*) (T j) (int* j)) where

    module Star = Against h q k T fin η* n* hn* pz* bz*
    open Star using (P) renaming (Pη to P*; ratio to ratio*)

    private
      P-mass : ∫ᴹ {X} P (constW {X} 1#) ≈ 1#
      P-mass = trans (∫-dens h q (constW {X} 1#))
        (trans (∫ᴹ-cong {X} h {mulH {X} q (constW {X} 1#)} {q} (λ x → *-identityʳ _)) q-mass)

    module _ (η : Vec k) (n : Cut) (hn : partition h k η T * n ≈ 1#)
      (pz : PosQ (partition h k η T)) (bz : BndQ (partition h k η T)) where

      module To = Against h q k T fin η n hn pz bz
      module M = Members h k T fin η* η n* n hn* hn pz* bz* pz bz
      open To using (Pη; ratio)
      open M using (exponent; density)

      private
        δ : Vec k
        δ = η* −V η

        c : Sg
        c = M.A₂ +S (-S M.A₁)

        fe : FinT exponent
        fe = FinT-+T {f = dotT k δ T} {constT c} (FinT-dotT k δ T fin) (FinT-constT c)

        u : X .∣_∣ → Sg
        u x = atSg exponent fe x

        -- the exponents against P* and against P_η differ by that of P* against P_η
        exponents : ∀ x → atSg Star.tilt Star.fTilt x +S u x ≃ atSg To.tilt To.fTilt x
        exponents x = shift-values k η* η v Star.Aη To.Aη
          {atSg Star.tilt Star.fTilt x} {u x} {atSg To.tilt To.fTilt x}
          {atSg (dotT k η* T) Star.fDot x} {atSg (dotT k η T) To.fDot x}
          (Star.tilt-at x) (atSg-dot k η* fin x) eu (To.tilt-at x) (atSg-dot k η fin x)
          where
            v : Vec k
            v j = atSg (T j) (fin j) x
            eu : u x ≃ δ · v +S c
            eu = ≃-trans {u x} {atSg (dotT k δ T) (FinT-dotT k δ T fin) x +S atSg (constT {X} c) (FinT-constT c) x}
              {δ · v +S c} (atSg-+ (FinT-dotT k δ T fin) (FinT-constT c) x)
              (+S-cong {atSg (dotT k δ T) (FinT-dotT k δ T fin) x} {δ · v} {atSg (constT {X} c) (FinT-constT c) x} {c}
                (atSg-dot k δ fin x) (atSg-const {X} c x))

        ratios : ∀ x → (map ratio* ⟨$⟩ x) * expW (u x) ≈ map ratio ⟨$⟩ x
        ratios x = expW-shift (map q ⟨$⟩ x) (atSg Star.tilt Star.fTilt x) (u x) (atSg To.tilt To.fTilt x)
          (exponents x)

        l⁺ l⁻ m⁺ m⁻ e⁺ e⁻ : Hom S X WQ
        l⁺ = _∘H_ S logPH ratio
        l⁻ = _∘H_ S logNH ratio
        m⁺ = _∘H_ S logPH ratio*
        m⁻ = _∘H_ S logNH ratio*
        e⁺ = posT exponent
        e⁻ = negT exponent

        -- log ratio = log ratio* + u, cross-added
        logs : ∀ x → map (addX l⁺ (addX m⁻ e⁻)) ⟨$⟩ x ≈ map (addX (addX m⁺ e⁺) l⁻) ⟨$⟩ x
        logs x = trans (+-cong (logP-cong (sym (ratios x))) refl)
          (trans (log-expW-mul (map ratio* ⟨$⟩ x) (u x)) (+-cong refl (logN-cong (ratios x))))

        integrated : ∫ᴹ {X} (densPre Pη ratio) l⁺ + (∫ᴹ {X} (densPre P* ratio*) m⁻ + ∫ᴹ {X} P e⁻) ≈
                     (∫ᴹ {X} (densPre P* ratio*) m⁺ + ∫ᴹ {X} P e⁺) + ∫ᴹ {X} (densPre Pη ratio) l⁻
        integrated = trans (+-cong (To.ratio-expFam l⁺) (+-cong (Star.ratio-expFam m⁻) refl))
          (trans (sym (trans (∫ᴹ-addX {X} P l⁺ (addX m⁻ e⁻)) (+-cong refl (∫ᴹ-addX {X} P m⁻ e⁻))))
          (trans (∫ᴹ-cong {X} P {addX l⁺ (addX m⁻ e⁻)} {addX (addX m⁺ e⁺) l⁻} logs)
          (trans (trans (∫ᴹ-addX {X} P (addX m⁺ e⁺) l⁻) (+-cong (∫ᴹ-addX {X} P m⁺ e⁺) refl))
          (+-cong (+-cong (sym (Star.ratio-expFam m⁺)) refl) (sym (To.ratio-expFam l⁻))))))

        open Mass P P-mass

        Int-u : Int P exponent
        Int-u = SignedExpect.Int-+ lem₁ P {dotT k δ T} {constT c} (Int-dot k δ T int) (Int-const c)

        -- E_P u ≃ ⟨δ, E_{P*}[T]⟩ + c ≃ E_{P*} u
        module Ms = Mass P* (probPre-mass h k η* T n* hn*)

        Int-u* : Int P* exponent
        Int-u* = SignedExpect.Int-+ lem₁ P* {dotT k δ T} {constT c} (Ms.Int-dot k δ T int*) (Ms.Int-const c)

        E* : Vec k
        E* j = Ex P* (T j) (int* j)

        Ex-u : Ex P exponent Int-u ≃ δ · E* +S c
        Ex-u = ≃-trans (SignedExpect.Ex-+ lem₁ P (dotT k δ T) (constT c) (Int-dot k δ T int) (Int-const c))
          (+S-cong (≃-trans (Ex-dot k δ T int) (dot-congʳ k δ moments)) (Ex-const c))

        Ex-u* : Ex P* exponent Int-u* ≃ δ · E* +S c
        Ex-u* = ≃-trans (SignedExpect.Ex-+ lem₁ P* (dotT k δ T) (constT c) (Ms.Int-dot k δ T int*) (Ms.Int-const c))
          (+S-cong (Ms.Ex-dot k δ T int*) (Ms.Ex-const c))

        Ex-same : Ex P exponent Int-u ≃ Ex P* exponent Int-u*
        Ex-same = ≃-trans Ex-u (≃-sym Ex-u*)

      pythagorean-expFam : (i : KLInt Pη ratio) (i* : KLInt P* ratio*) (j : KLInt M.P₂ density) →
        KL Pη ratio i ≃∞ KL P* ratio* i* +∞ KL M.P₂ density j
      pythagorean-expFam i i* j = ≃∞-trans {KL Pη ratio i} {KL P* ratio* i* +∞ ι∞ (Ex P exponent Int-u)} split
        (+∞-cong {KL P* ratio* i*} {KL P* ratio* i*} {ι∞ (Ex P exponent Int-u)} {KL M.P₂ density j}
          (≃∞-refl {KL P* ratio* i*}) value)
        where
          split : KL Pη ratio i ≃∞ KL P* ratio* i* +∞ ι∞ (Ex P exponent Int-u)
          split = mk≃∞ 0# Is-0 (+-cong integrated refl)
          value : ι∞ (Ex P exponent Int-u) ≃∞ KL M.P₂ density j
          value = ≃∞-trans {ι∞ (Ex P exponent Int-u)} {ι∞ (Ex P* exponent Int-u*)}
            (ι∞-cong {Ex P exponent Int-u} {Ex P* exponent Int-u*} Ex-same)
            (≃∞-sym {KL M.P₂ density j} (M.KL-exponent j Int-u*))

      moment-matching-opt : (i* : KLInt P* ratio*) (i : KLInt Pη ratio) → KL P* ratio* i* ≤∞ KL Pη ratio i
      moment-matching-opt i* i = ≤∞-trans {D*} {D* +∞ ι∞ 0S} {KL Pη ratio i}
        (≤∞-refl {D*} {D* +∞ ι∞ 0S} (≃∞-sym {D* +∞ ι∞ 0S} {D*}
          (≃∞-trans {D* +∞ ι∞ 0S} {ι∞ 0S +∞ D*} (+∞-comm D* (ι∞ 0S)) (+∞-identityˡ D*))))
        (≤∞-trans {D* +∞ ι∞ 0S} {D* +∞ K} {KL Pη ratio i}
          (+∞-mono {D*} {D*} {ι∞ 0S} {K} (≤∞-refl {D*} {D*} (≃∞-refl {D*})) (M.KL-expFam-nonneg j))
          (≤∞-refl {D* +∞ K} {KL Pη ratio i}
            (≃∞-sym {KL Pη ratio i} {D* +∞ K} (pythagorean-expFam i i* j))))
        where
          j = M.KLInt-expFam
          D* = KL P* ratio* i*
          K = KL M.P₂ density j
