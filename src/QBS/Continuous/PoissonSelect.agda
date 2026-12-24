{-# OPTIONS --safe --without-K #-}

-- Keeping and relabelling the points of a Poisson process.  For `k : X ⇒ Y + Z` (keep a point under its new name in Y,
-- or set it aside in Z) and s-finite μ on X:
--   * `keepˡ : ListQ (Y + Z) ⇒ ListQ Y`, the left side of `ListSplit.part`; `selectL k = keepˡ ∘ mapL k`;
--   * `PPP-select-joint`: if k₊ μ ≈ᴹ ν ⊕ᴹ ρ then (part ∘ mapL k)₊ (PPP μ) ≈ᴹ PPP ν ⊗ PPP ρ, for any s-finite ν, ρ;
--   * `PPP-select`: if moreover ρ has bounded mass, then (selectL k)₊ (PPP μ) ≈ᴹ PPP ν.  Without a bound this is false,
--     as for `PoissonRestrict.PPP-filter`.  ν and ρ are given, since an empty space has no measure and the selected part
--     of μ cannot be defined for every Y;
--   * for Z = 1Q and a point y₀ of Y: `selectM y₀ k μ` on Y and `restM k μ` on 1Q, with `∫-selectM` (the integral of F
--     is that of F ∘ k on the left side and of 0 on the right), `∫-restM`, `select-⊕`: k₊ μ ≈ᴹ selectM ⊕ restM, and
--     `PPP-selectM`, which only asks that μ has bounded mass;
--   * `selectL-nil`, `selectL-in` (k x on the left), `selectL-out` (k x on the right).
-- Route: `PoissonProcess.PPP-map` along k, `PoissonKernel.PPP-cong` and `PoissonSplit.PPP-split`; the first marginal is
-- `Product.marg₁` with `PPP-prob`.  `select-⊕` is by cases on the side of k x.
module QBS.Continuous.PoissonSelect where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; 1Q; !Q)
open import QBS.Colimits using (_+Q_; copair)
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
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.PoissonKernel using (module PoissonKernel)
open import QBS.Continuous.SumMeasure using (module SumMeasure)
open import QBS.Continuous.ListSplit using (module ListSplit)
open import QBS.Continuous.PoissonSplit using (module PoissonSplit)

module PoissonSelect (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-identityˡ; +-identityʳ; *-cong; *-identityˡ;
           ≤-trans; ≤-reflexive; ≤-+ʳ; +-comm; setoid)
  open Exp A using (natE)
  open BoolOn S using (constQ)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteSum (lemOf lem₁) using (scalePre; ∫ᴹ-scale)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open Product (lemOf lem₁) using (prodPre; marg₁)
  open ListQ lem₁ using (ListQ; nilH; consH; mapL)
  open PoissonProcess lem₁ using (PPP; PPP-map; PPP-prob; massP-map)
  open PoissonKernel lem₁ using (PPP-cong)
  open SumMeasure lem₁ using (_⊕ᴹ_; ∫-⊕; massP-⊕; inlQ; inrQ)
  open ListSplit lem₁ using (LL; consS; consX; part)
  open PoissonSplit lem₁ using (PPP-split)
  open QBS
  open Hom

  keepˡ : ∀ {Y Z : QBS S} → Hom S (ListQ (_+Q_ S Y Z)) (ListQ Y)
  keepˡ {Y} {Z} = _∘H_ S (fstQ S) (part {Y} {Z})

  selectL : ∀ {X Y Z : QBS S} → Hom S X (_+Q_ S Y Z) → Hom S (ListQ X) (ListQ Y)
  selectL {X} {Y} {Z} k = _∘H_ S (keepˡ {Y} {Z}) (mapL k)

  ----------------------------------------------------------------------------
  -- the values of selectL

  selectL-nil : ∀ {X Y Z : QBS S} (k : Hom S X (_+Q_ S Y Z)) u → Setoid._≈_ (Carrier (ListQ Y))
    (map (selectL k) ⟨$⟩ (map (nilH {X}) ⟨$⟩ u)) (map (nilH {Y}) ⟨$⟩ u)
  selectL-nil {Y = Y} k u = Setoid.refl (Carrier (ListQ Y))

  private
    -- the two parts of x ∷ xs, when the side of k x is known
    parts-cons : ∀ {X Y Z : QBS S} (k : Hom S X (_+Q_ S Y Z)) x xs s →
      Setoid._≈_ (Carrier (_+Q_ S Y Z)) (map k ⟨$⟩ x) s → Setoid._≈_ (Carrier (LL Y Z))
      (map (part {Y} {Z}) ⟨$⟩ (map (mapL k) ⟨$⟩ (map (consH {X}) ⟨$⟩ (x , xs))))
      (map (consS {Y} {Z}) ⟨$⟩ (s , map (part {Y} {Z}) ⟨$⟩ (map (mapL k) ⟨$⟩ xs)))
    parts-cons {Y = Y} {Z} k x (n , p) s e =
      Func.cong (map (consS {Y} {Z})) (e , Setoid.refl (Carrier (LL Y Z)))

  selectL-in : ∀ {X Y Z : QBS S} (k : Hom S X (_+Q_ S Y Z)) x xs y →
    Setoid._≈_ (Carrier (_+Q_ S Y Z)) (map k ⟨$⟩ x) (inj₁ y) → Setoid._≈_ (Carrier (ListQ Y))
    (map (selectL k) ⟨$⟩ (map consH ⟨$⟩ (x , xs))) (map consH ⟨$⟩ (y , map (selectL k) ⟨$⟩ xs))
  selectL-in k x xs y e = proj₁ (parts-cons k x xs (inj₁ y) e)

  selectL-out : ∀ {X Y Z : QBS S} (k : Hom S X (_+Q_ S Y Z)) x xs z →
    Setoid._≈_ (Carrier (_+Q_ S Y Z)) (map k ⟨$⟩ x) (inj₂ z) → Setoid._≈_ (Carrier (ListQ Y))
    (map (selectL k) ⟨$⟩ (map consH ⟨$⟩ (x , xs))) (map (selectL k) ⟨$⟩ xs)
  selectL-out k x xs z e = proj₁ (parts-cons k x xs (inj₂ z) e)

  ----------------------------------------------------------------------------
  -- the general statement: k₊ μ given as a coproduct of measures

  module _ {X Y Z : QBS S} (k : Hom S X (_+Q_ S Y Z)) (μ : C.Pre (XW X)) (ν : C.Pre (XW Y)) (ρ : C.Pre (XW Z))
    (e : _≈ᴹ_ {_+Q_ S Y Z} (mapM {X} {_+Q_ S Y Z} k μ) (_⊕ᴹ_ {Y} {Z} ν ρ)) where

    private
      YZ = _+Q_ S Y Z
      LX = ListQ X
      LY = ListQ Y
      LZ = ListQ Z
      LYZ = ListQ YZ
      L2 = LL Y Z
      σ = _⊕ᴹ_ {Y} {Z} ν ρ

    PPP-select-joint : _≈ᴹ_ {L2} (mapM {LX} {L2} (_∘H_ S (part {Y} {Z}) (mapL k)) (PPP μ)) (prodPre (PPP ν) (PPP ρ))
    PPP-select-joint F = begin
      ∫ᴹ {L2} (mapM {LX} {L2} (_∘H_ S (part {Y} {Z}) (mapL k)) (PPP μ)) F
        ≈⟨ ∫ᴹ-map {LX} {L2} (_∘H_ S (part {Y} {Z}) (mapL k)) (PPP μ) F ⟩
      ∫ᴹ {LX} (PPP μ) (_∘H_ S Fp (mapL k))                    ≈⟨ sym (∫ᴹ-map {LX} {LYZ} (mapL k) (PPP μ) Fp) ⟩
      ∫ᴹ {LYZ} (mapM {LX} {LYZ} (mapL k) (PPP μ)) Fp           ≈⟨ sym (PPP-map k μ Fp) ⟩
      ∫ᴹ {LYZ} (PPP (mapM {X} {YZ} k μ)) Fp                    ≈⟨ PPP-cong e Fp ⟩
      ∫ᴹ {LYZ} (PPP σ) Fp                                      ≈⟨ sym (∫ᴹ-map {LYZ} {L2} (part {Y} {Z}) (PPP σ) F) ⟩
      ∫ᴹ {L2} (mapM {LYZ} {L2} (part {Y} {Z}) (PPP σ)) F       ≈⟨ PPP-split ν ρ F ⟩
      ∫ᴹ {L2} (prodPre (PPP ν) (PPP ρ)) F ∎
      where
        open SetoidReasoning setoid
        Fp = _∘H_ S F (part {Y} {Z})

    PPP-select : ∀ N → massP {Z} ρ ⊑ natE N → _≈ᴹ_ {LY} (mapM {LX} {LY} (selectL k) (PPP μ)) (PPP ν)
    PPP-select N b F = begin
      ∫ᴹ {LY} (mapM {LX} {LY} (selectL k) (PPP μ)) F      ≈⟨ ∫ᴹ-map {LX} {LY} (selectL k) (PPP μ) F ⟩
      ∫ᴹ {LX} (PPP μ) (_∘H_ S F (selectL k))
        ≈⟨ sym (∫ᴹ-map {LX} {L2} (_∘H_ S (part {Y} {Z}) (mapL k)) (PPP μ) F₁) ⟩
      ∫ᴹ {L2} (mapM {LX} {L2} (_∘H_ S (part {Y} {Z}) (mapL k)) (PPP μ)) F₁   ≈⟨ PPP-select-joint F₁ ⟩
      ∫ᴹ {L2} (prodPre p q) F₁                            ≈⟨ sym (∫ᴹ-map {L2} {LY} (fstQ S) (prodPre p q) F) ⟩
      ∫ᴹ {LY} (mapM {L2} {LY} (fstQ S) (prodPre p q)) F    ≈⟨ marg₁ {LY} {LZ} p q F ⟩
      ∫ᴹ {LY} (scalePre {LY} (massP {LZ} q) p) F          ≈⟨ ∫ᴹ-scale {LY} (massP {LZ} q) p F ⟩
      massP {LZ} q * ∫ᴹ {LY} p F                          ≈⟨ trans (*-cong (PPP-prob ρ N b) refl) (*-identityˡ _) ⟩
      ∫ᴹ {LY} p F ∎
      where
        open SetoidReasoning setoid
        F₁ = _∘H_ S F (fstQ S {LY} {LZ})
        p = PPP ν
        q = PPP ρ

  ----------------------------------------------------------------------------
  -- the usable case: the points set aside lie in 1Q, and Y has a point

  -- a test on Y + 1Q that is F on the left and 0 on the right, and one that is 0 on the left and G on the right
  onˡ : ∀ {Y : QBS S} → Hom S Y WQ → Hom S (_+Q_ S Y (1Q S)) WQ
  onˡ {Y} F = copair S {Y} {1Q S} {WQ} F (constW {1Q S} 0#)

  onʳ : ∀ {Y : QBS S} → Hom S (1Q S) WQ → Hom S (_+Q_ S Y (1Q S)) WQ
  onʳ {Y} G = copair S {Y} {1Q S} {WQ} (constW {Y} 0#) G

  selectM : ∀ {X Y : QBS S} → ∣ Y ∣ → Hom S X (_+Q_ S Y (1Q S)) → C.Pre (XW X) → C.Pre (XW Y)
  selectM {X} {Y} y₀ k μ = mapM {X} {Y} (_∘H_ S (copair S {Y} {1Q S} {Y} (idH S {Y}) (constQ {1Q S} {Y} y₀)) k)
    (reweightPre {X} (_∘H_ S (onˡ {Y} (constW {Y} 1#)) k) μ)

  restM : ∀ {X Y : QBS S} → Hom S X (_+Q_ S Y (1Q S)) → C.Pre (XW X) → C.Pre (XW (1Q S))
  restM {X} {Y} k μ = mapM {X} {1Q S} (!Q S) (reweightPre {X} (_∘H_ S (onʳ {Y} (constW {1Q S} 1#)) k) μ)

  module _ {X Y : QBS S} where

    private
      Y1 = _+Q_ S Y (1Q S)

      -- by cases on the side s of k x
      atˡ : ∀ (y₀ : ∣ Y ∣) (F : Hom S Y WQ) (s : ∣ Y1 ∣) →
        (map (onˡ {Y} (constW {Y} 1#)) ⟨$⟩ s) *
          (map F ⟨$⟩ (map (copair S {Y} {1Q S} {Y} (idH S {Y}) (constQ {1Q S} {Y} y₀)) ⟨$⟩ s))
        ≈ map (onˡ {Y} F) ⟨$⟩ s
      atˡ y₀ F (inj₁ _) = *-identityˡ _
      atˡ y₀ F (inj₂ _) = OmegaSemiring.zeroˡ A _

      atʳ : ∀ (G : Hom S (1Q S) WQ) (s : ∣ Y1 ∣) u →
        (map (onʳ {Y} (constW {1Q S} 1#)) ⟨$⟩ s) * (map G ⟨$⟩ u) ≈ map (onʳ {Y} G) ⟨$⟩ s
      atʳ G (inj₁ _) u = OmegaSemiring.zeroˡ A _
      atʳ G (inj₂ _) u = *-identityˡ _

      at-sides : ∀ (F : Hom S Y1 WQ) (s : ∣ Y1 ∣) → map F ⟨$⟩ s ≈
        (map (onˡ {Y} (_∘H_ S F (inlQ {Y} {1Q S}))) ⟨$⟩ s) + (map (onʳ {Y} (_∘H_ S F (inrQ {Y} {1Q S}))) ⟨$⟩ s)
      at-sides F (inj₁ _) = sym (+-identityʳ _)
      at-sides F (inj₂ _) = sym (+-identityˡ _)

    ∫-selectM : ∀ y₀ (k : Hom S X Y1) (μ : C.Pre (XW X)) (F : Hom S Y WQ) →
      ∫ᴹ {Y} (selectM y₀ k μ) F ≈ ∫ᴹ {X} μ (_∘H_ S (onˡ {Y} F) k)
    ∫-selectM y₀ k μ F = begin
      ∫ᴹ {Y} (selectM y₀ k μ) F                     ≈⟨ ∫ᴹ-map {X} {Y} h (reweightPre {X} w μ) F ⟩
      ∫ᴹ {X} (reweightPre {X} w μ) (_∘H_ S F h)     ≈⟨ ∫ᴹ-reweight {X} w μ (_∘H_ S F h) ⟩
      ∫ᴹ {X} μ (mulH {X} w (_∘H_ S F h))
        ≈⟨ ∫ᴹ-cong {X} μ {mulH {X} w (_∘H_ S F h)} {_∘H_ S (onˡ {Y} F) k} (λ x → atˡ y₀ F (map k ⟨$⟩ x)) ⟩
      ∫ᴹ {X} μ (_∘H_ S (onˡ {Y} F) k) ∎
      where
        open SetoidReasoning setoid
        w = _∘H_ S (onˡ {Y} (constW {Y} 1#)) k
        h = _∘H_ S (copair S {Y} {1Q S} {Y} (idH S {Y}) (constQ {1Q S} {Y} y₀)) k

    ∫-restM : ∀ (k : Hom S X Y1) (μ : C.Pre (XW X)) (G : Hom S (1Q S) WQ) →
      ∫ᴹ {1Q S} (restM k μ) G ≈ ∫ᴹ {X} μ (_∘H_ S (onʳ {Y} G) k)
    ∫-restM k μ G = begin
      ∫ᴹ {1Q S} (restM k μ) G                              ≈⟨ ∫ᴹ-map {X} {1Q S} (!Q S) (reweightPre {X} w μ) G ⟩
      ∫ᴹ {X} (reweightPre {X} w μ) (_∘H_ S G (!Q S))       ≈⟨ ∫ᴹ-reweight {X} w μ (_∘H_ S G (!Q S)) ⟩
      ∫ᴹ {X} μ (mulH {X} w (_∘H_ S G (!Q S)))
        ≈⟨ ∫ᴹ-cong {X} μ {mulH {X} w (_∘H_ S G (!Q S))} {_∘H_ S (onʳ {Y} G) k} (λ x → atʳ G (map k ⟨$⟩ x) _) ⟩
      ∫ᴹ {X} μ (_∘H_ S (onʳ {Y} G) k) ∎
      where
        open SetoidReasoning setoid
        w = _∘H_ S (onʳ {Y} (constW {1Q S} 1#)) k

    select-⊕ : ∀ y₀ (k : Hom S X Y1) (μ : C.Pre (XW X)) →
      _≈ᴹ_ {Y1} (mapM {X} {Y1} k μ) (_⊕ᴹ_ {Y} {1Q S} (selectM y₀ k μ) (restM k μ))
    select-⊕ y₀ k μ F = begin
      ∫ᴹ {Y1} (mapM {X} {Y1} k μ) F                  ≈⟨ ∫ᴹ-map {X} {Y1} k μ F ⟩
      ∫ᴹ {X} μ (_∘H_ S F k)
        ≈⟨ ∫ᴹ-cong {X} μ {_∘H_ S F k} {addX L R} (λ x → at-sides F (map k ⟨$⟩ x)) ⟩
      ∫ᴹ {X} μ (addX L R)                            ≈⟨ ∫ᴹ-addX {X} μ L R ⟩
      ∫ᴹ {X} μ L + ∫ᴹ {X} μ R                        ≈⟨ +-cong (sym (∫-selectM y₀ k μ Fl)) (sym (∫-restM k μ Fr)) ⟩
      ∫ᴹ {Y} (selectM y₀ k μ) Fl + ∫ᴹ {1Q S} (restM k μ) Fr
        ≈⟨ sym (∫-⊕ (selectM y₀ k μ) (restM k μ) F) ⟩
      ∫ᴹ {Y1} (_⊕ᴹ_ {Y} {1Q S} (selectM y₀ k μ) (restM k μ)) F ∎
      where
        open SetoidReasoning setoid
        Fl = _∘H_ S F (inlQ {Y} {1Q S})
        Fr = _∘H_ S F (inrQ {Y} {1Q S})
        L = _∘H_ S (onˡ {Y} Fl) k
        R = _∘H_ S (onʳ {Y} Fr) k

    private
      restM-bd : ∀ y₀ (k : Hom S X Y1) (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → massP {1Q S} (restM k μ) ⊑ natE N
      restM-bd y₀ k μ N b = ≤-trans (≤-+ʳ {b = massP {Y} (selectM y₀ k μ)})
        (≤-trans (≤-reflexive (trans (+-comm _ _) (sym total))) b)
        where
          total : massP {X} μ ≈ massP {Y} (selectM y₀ k μ) + massP {1Q S} (restM k μ)
          total = trans (sym (massP-map {X} {Y1} k μ))
            (trans (select-⊕ y₀ k μ (constW {Y1} 1#)) (massP-⊕ {Y} {1Q S} (selectM y₀ k μ) (restM k μ)))

    PPP-selectM : ∀ y₀ (k : Hom S X Y1) (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N →
      _≈ᴹ_ {ListQ Y} (mapM {ListQ X} {ListQ Y} (selectL k) (PPP μ)) (PPP (selectM y₀ k μ))
    PPP-selectM y₀ k μ N b =
      PPP-select k μ (selectM y₀ k μ) (restM k μ) (select-⊕ y₀ k μ) N (restM-bd y₀ k μ N b)
