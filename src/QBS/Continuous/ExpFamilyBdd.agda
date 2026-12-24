{-# OPTIONS --safe --without-K #-}

-- Exponential families with bounded statistics on a probability base (plan 07, item 66 (b), first half).
-- h is a base measure of mass 1 and T : Fin k → SgT X are statistics with |T_j| ≤ b at every point, for a finite b
-- (`bounded` : T_j⁺ + T_j⁻ ≤ b).  Then, for EVERY parameter η:
--   * `bdd-fin`, `int-bdd`: the statistics are finite, and integrable under every measure of finite mass;
--   * `partition-bdd`: 0 < Z(η) < ∞, so there are a normaliser (`norm`, `norm-mul`) and a member (`member`,
--     `member-mass`) with no hypothesis on η; `member-0`: the member at η = 0 is h;
--   * `int-member`, `int-density`: each T_j is integrable under every member and under every probability q · h;
--   * `Projection`: item 62 (`ExpFamilyProj`) with every side condition discharged.  For a density q of mass 1 against
--     h and a member η* with the moments of q · h: q · h has the density `ratio η` against the member at η, the
--     member at η* has the density `gap η`, and D(q·h ‖ P_η) ≃ D(q·h ‖ P_η*) + D(P_η* ‖ P_η) (`pythagorean`), so that
--     D(q·h ‖ P_η*) ≤ D(q·h ‖ P_η) (`moment-matching`).  Existence of η* is not claimed.
-- Route: |⟨η, T⟩| ≤ Σⱼ (|ηⱼ⁺| + |ηⱼ⁻|) · b =: c at every point (`dot-le`, by induction on k), so
-- `ExpSieve.partition-pos-bnd` compares Z(η) with Z(0) = 1; the normaliser is the reciprocal cut (`LogRecip.recC-mul`);
-- integrability is domination by the constant b (`SignedExpect.Int-dom`).
module QBS.Continuous.ExpFamilyBdd where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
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
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.LogRecip using (recC; module LogRecip)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyAux using (module ExpFamilyAux)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpFamilyProj using (module ExpFamilyProj)

module ExpFamilyBdd (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-identityˡ;
    *-identityʳ; +-identityˡ; +-identityʳ; +-mono; *-mono; distribʳ; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ)
  open Bounded A using (Sg; _≃_; _+S_; 0S; Bnd; finite; signedRing)
  open Sg
  open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
  open Weights lem using (WQ; constW)
  open SignedTest lem₁ using (SgT; at⁺; at⁻; FinT; FinTs; constT; FinT-constT)
  open SignedLog lem₁ using (PosQ; PosQ-one; BndQ-one)
  open SignedInf lem₁ using (_≃∞_; _≤∞_; _+∞_)
  open SignedExpect lem₁ using (Int; Ex; Int-dom; bnd≈)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (∫ᴹ-reweight; mulH)
  open SFiniteSum lem using (∫ᴹ-scale)
  open Product lem using (cmul)
  open LogRecip lem using (recC-mul)
  open Entropy lem₁ using (densPre; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL)
  open ExpWeight lem₁ using (expWT; atSg; expW-0)
  open ExpFamily lem₁ using (dotT; FinT-dotT; weight; partition; probPre; probPre-mass; weight-0S)
  open ExpFamilyAux lem₁ using (PosQ-resp; BndQ-resp)
  open ExpSieve lem₁ using (partition-pos-bnd)
  private module EP = ExpFamilyProj lem₁
  open SgLinAlg signedRing using (Vec)
  open SignedOrder A using (_≤S_; mk≤S)
  open QBS
  open Hom

  private
    -- c⁺ u + c⁻ v ≤ (c⁺ + c⁻) b when u, v ≤ b
    term-le : ∀ c d u v b → u ≤ b → v ≤ b → c * u + d * v ≤ (c + d) * b
    term-le c d u v b hu hv = ≤-trans (+-mono (*-mono c hu) (*-mono d hv)) (≤-reflexive (sym (distribʳ b c d)))

    -- the two inequalities of `ExpSieve.partition-pos-bnd` against the zero exponent
    zero-upper : ∀ n c → n ≤ c → ∀ p → 0# + (n + 0#) + 0# ≤ (p + c) + 0# + 0#
    zero-upper n c le p = ≤-trans (≤-reflexive (trans (+-identityʳ _) (trans (+-identityˡ _) (+-identityʳ n))))
      (≤-trans le (≤-trans (≤-trans ≤-+ʳ (≤-reflexive (OmegaSemiring.+-comm A c p)))
        (≤-reflexive (sym (trans (+-identityʳ _) (+-identityʳ _))))))

    zero-lower : ∀ p c → p ≤ c → ∀ n → p + (0# + 0#) + 0# ≤ (0# + c) + n + 0#
    zero-lower p c le n = ≤-trans (≤-reflexive (trans (+-identityʳ _) (trans (+-cong refl (+-identityʳ 0#))
        (+-identityʳ p))))
      (≤-trans le (≤-trans ≤-+ʳ (≤-reflexive (sym (trans (+-identityʳ _) (+-cong (+-identityˡ c) refl))))))

  module Bdd {X : QBS S} (h : Pre (XW X)) (h-mass : ∫ᴹ {X} h (constW {X} 1#) ≈ 1#) (k : ℕ) (T : Fin k → SgT X)
    (b : Cut) (b-fin : Bnd b) (bounded : ∀ j x → at⁺ (T j) x + at⁻ (T j) x ≤ b) where

    private
      T⁺ : ∀ j x → at⁺ (T j) x ≤ b
      T⁺ j x = ≤-trans ≤-+ʳ (bounded j x)

      T⁻ : ∀ j x → at⁻ (T j) x ≤ b
      T⁻ j x = ≤-trans (≤-trans ≤-+ʳ (≤-reflexive (OmegaSemiring.+-comm A _ _))) (bounded j x)

      bnd-below : ∀ {a} → a ≤ b → Bnd a
      bnd-below le = proj₁ b-fin , ≤-trans le (proj₂ b-fin)

    bdd-fin : FinTs T
    bdd-fin j x = bnd-below (T⁺ j x) , bnd-below (T⁻ j x)

    -- integrability under any measure of finite mass
    int-bdd : (p : Pre (XW X)) → Bnd (∫ᴹ {X} p (constW {X} 1#)) → ∀ j → Int {X} p (T j)
    int-bdd p mass j = Int-dom {X} p (T j) (mulH {X} (constW {X} b) (constW {X} 1#))
      (bnd≈ {X} (cmul {X} p b (constW {X} 1#)) (Is-* b-fin mass))
      (λ x → ≤-trans (bounded j x) (≤-reflexive (sym (*-identityʳ b))))

    -- the bound on the exponent ⟨η, T⟩
    bound : (m : ℕ) → Vec m → Cut
    bound zero η = 0#
    bound (suc m) η = (pos (η zero) + neg (η zero)) * b + bound m (λ j → η (suc j))

    private
      bound-fin : ∀ m (η : Vec m) → Bnd (bound m η)
      bound-fin zero η = Is-0
      bound-fin (suc m) η = Is-+ (Is-* (Is-+ (pos-fin (η zero)) (neg-fin (η zero))) b-fin)
        (bound-fin m (λ j → η (suc j)))

      dot-le : ∀ m (η : Vec m) (U : Fin m → SgT X) → (∀ j x → at⁺ (U j) x ≤ b) → (∀ j x → at⁻ (U j) x ≤ b) →
        ∀ x → (at⁺ (dotT m η U) x ≤ bound m η) × (at⁻ (dotT m η U) x ≤ bound m η)
      dot-le zero η U u⁺ u⁻ x = ≤-refl , ≤-refl
      dot-le (suc m) η U u⁺ u⁻ x =
        +-mono (term-le (pos (η zero)) (neg (η zero)) _ _ b (u⁺ zero x) (u⁻ zero x)) (proj₁ rest) ,
        +-mono (term-le (pos (η zero)) (neg (η zero)) _ _ b (u⁻ zero x) (u⁺ zero x)) (proj₂ rest)
        where rest = dot-le m (λ j → η (suc j)) (λ j → U (suc j)) (λ j → u⁺ (suc j)) (λ j → u⁻ (suc j)) x

      zeroT : SgT X
      zeroT = constT {X} 0S

      Z₀≈1 : ∫ᴹ {X} h (expWT zeroT) ≈ 1#
      Z₀≈1 = trans (∫ᴹ-cong {X} h {expWT zeroT} {constW {X} 1#} (λ x → expW-0)) h-mass

    -- 0 < Z(η) < ∞ for every η
    partition-bdd : (η : Vec k) → PosQ (partition h k η T) × BndQ (partition h k η T)
    partition-bdd η = partition-pos-bnd h zeroT (dotT k η T) (FinT-constT 0S) fg c upper lower
      (PosQ-resp (sym Z₀≈1) PosQ-one) (BndQ-resp (sym Z₀≈1) BndQ-one)
      where
        fg : FinT (dotT k η T)
        fg = FinT-dotT k η T bdd-fin
        c : Sg
        c = record { pos = bound k η ; neg = 0# ; pos-fin = bound-fin k η ; neg-fin = Is-0 }
        upper : ∀ x → atSg zeroT (FinT-constT 0S) x ≤S atSg (dotT k η T) fg x +S c
        upper x = mk≤S 0# Is-0 (zero-upper _ (bound k η) (proj₂ (dot-le k η T T⁺ T⁻ x)) _)
        lower : ∀ x → atSg (dotT k η T) fg x ≤S atSg zeroT (FinT-constT 0S) x +S c
        lower x = mk≤S 0# Is-0 (zero-lower _ (bound k η) (proj₁ (dot-le k η T T⁺ T⁻ x)) _)

    pz : (η : Vec k) → PosQ (partition h k η T)
    pz η = proj₁ (partition-bdd η)

    bz : (η : Vec k) → BndQ (partition h k η T)
    bz η = proj₂ (partition-bdd η)

    norm : Vec k → Cut
    norm η = recC (partition h k η T)

    norm-mul : (η : Vec k) → partition h k η T * norm η ≈ 1#
    norm-mul η = trans (*-comm (partition h k η T) (norm η))
      (recC-mul (partition h k η T) (proj₁ (bz η)) (proj₂ (bz η)) (proj₁ (proj₂ (pz η))) (proj₂ (proj₂ (pz η))))

    member : Vec k → Pre (XW X)
    member η = probPre h k η T (norm η) (norm-mul η)

    member-mass : (η : Vec k) → ∫ᴹ {X} (member η) (constW {X} 1#) ≈ 1#
    member-mass η = probPre-mass h k η T (norm η) (norm-mul η)

    private
      weight0 : ∀ x → map (weight k (λ _ → 0S) T) ⟨$⟩ x ≈ 1#
      weight0 = weight-0S k T

      norm0 : norm (λ _ → 0S) ≈ 1#
      norm0 = trans (sym (*-identityˡ _)) (trans (*-cong (sym Z≈1) refl) (norm-mul (λ _ → 0S)))
        where
          Z≈1 : partition h k (λ _ → 0S) T ≈ 1#
          Z≈1 = trans (∫ᴹ-cong {X} h {weight k (λ _ → 0S) T} {constW {X} 1#} weight0) h-mass

    -- the member at η = 0 is the base
    member-0 : _≈ᴹ_ {X} (member (λ _ → 0S)) h
    member-0 f = trans (∫ᴹ-scale (norm (λ _ → 0S)) _ f)
      (trans (*-cong norm0 (trans (∫ᴹ-reweight {X} (weight k (λ _ → 0S) T) h f)
        (∫ᴹ-cong {X} h {mulH {X} (weight k (λ _ → 0S) T) f} {f}
          (λ x → trans (*-cong (weight0 x) refl) (*-identityˡ _)))))
        (*-identityˡ _))

    int-base : ∀ j → Int {X} h (T j)
    int-base = int-bdd h (bnd≈ {X} h-mass Is-1)

    int-member : (η : Vec k) → ∀ j → Int {X} (member η) (T j)
    int-member η = int-bdd (member η) (bnd≈ {X} (member-mass η) Is-1)

    density-mass : (q : Hom S X WQ) → ∫ᴹ {X} h q ≈ 1# → ∫ᴹ {X} (densPre h q) (constW {X} 1#) ≈ 1#
    density-mass q q-mass = trans (∫-dens h q (constW {X} 1#))
      (trans (∫ᴹ-cong {X} h {mulH {X} q (constW {X} 1#)} {q} (λ x → *-identityʳ _)) q-mass)

    int-density : (q : Hom S X WQ) → ∫ᴹ {X} h q ≈ 1# → ∀ j → Int {X} (densPre h q) (T j)
    int-density q q-mass = int-bdd (densPre h q) (bnd≈ {X} (density-mass q q-mass) Is-1)

    --------------------------------------------------------------------------
    -- the projection onto the family

    module Projection (q : Hom S X WQ) (q-mass : ∫ᴹ {X} h q ≈ 1#) (η* : Vec k)
      (moments : ∀ j → Ex {X} (densPre h q) (T j) (int-density q q-mass j)
                        ≃ Ex {X} (member η*) (T j) (int-member η* j)) where

      private
        module P = EP.Projection h q q-mass k T bdd-fin η* (norm η*) (norm-mul η*) (pz η*) (bz η*)
          (int-density q q-mass) (int-member η*) moments
        module Q (η : Vec k) = EP.Against h q k T bdd-fin η (norm η) (norm-mul η) (pz η) (bz η)
        module G (η : Vec k) = P.M η (norm η) (norm-mul η) (pz η) (bz η)

      -- the densities of q · h and of the member at η* against the member at η
      ratio gap : Vec k → Hom S X WQ
      ratio η = Q.ratio η
      gap η = G.density η

      ratio-density : (η : Vec k) → _≈ᴹ_ {X} (densPre (member η) (ratio η)) (densPre h q)
      ratio-density η = Q.ratio-expFam η

      gap-density : (η : Vec k) → _≈ᴹ_ {X} (densPre (member η) (gap η)) (member η*)
      gap-density η = G.density-expFam η

      ratio-int : (η : Vec k) → KLInt (member η) (ratio η)
      ratio-int η = Q.KLInt-ratio η

      gap-int : (η : Vec k) → KLInt (member η) (gap η)
      gap-int η = G.KLInt-expFam η

      pythagorean : (η : Vec k) → KL (member η) (ratio η) (ratio-int η) ≃∞
        KL (member η*) (ratio η*) (ratio-int η*) +∞ KL (member η) (gap η) (gap-int η)
      pythagorean η = P.pythagorean-expFam η (norm η) (norm-mul η) (pz η) (bz η)
        (ratio-int η) (ratio-int η*) (gap-int η)

      moment-matching : (η : Vec k) → KL (member η*) (ratio η*) (ratio-int η*) ≤∞ KL (member η) (ratio η) (ratio-int η)
      moment-matching η = P.moment-matching-opt η (norm η) (norm-mul η) (pz η) (bz η) (ratio-int η*) (ratio-int η)
