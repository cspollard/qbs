{-# OPTIONS --safe --without-K #-}

-- KL divergences in the Gaussian exponential family (`Continuous/ExpFamilyGauss`; plan 07, item 79):
-- KL(P_{η₁} ‖ P_{η₂}) = (η₂ − η₁)²/2 (`KL-gauss`, with its density `density-gauss`), for every pair of signed η.
-- `ExpFamilyKL` asks for a statistic that is finite at every point, and x is not finite at the infinite points of `RQ`.
-- So it is applied to `idF`, x made 0 there: the two families agree up to `≈ᴹ`, since e^{−x²/2} = 0 at infinity.
-- The statements are over arbitrary measures `Q₁`, `Q₂` that are `≈ᴹ` to the members.
module QBS.Continuous.ExpFamilyGaussKL where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Analysis.ExpLower using (expC-cong)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyAux using (module ExpFamilyAux)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.RealLine using (module RealLine)
open import QBS.Continuous.Intervals using (module Intervals)
open import QBS.Continuous.ChangeOfVariablesAlg using (module ChangeOfVariablesAlg)
open import QBS.Continuous.ExpDist using (module ExpDist)
open import QBS.Continuous.ExpFamilyGauss using (module ExpFamilyGauss)
import QBS.Continuous.ExpFamilyGaussAlg as GaussAlg

module ExpFamilyGaussKL (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-identityˡ; *-identityʳ;
    zeroˡ) renaming (Carrier to ∣A∣)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-trans; mk≃; _+S_; _*S_; -S_; 0S; Bnd; finite; signedRing; +S-cong; -S-cong;
    *S-congʳ)
  open Sg
  open SubSemiring finite using (Is-0)
  open Weights lem using (WQ; constW)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (reweightPre; ∫ᴹ-reweight; mulH)
  open SFiniteSum lem using (∫ᴹ-scale)
  open SignedTest lem₁ using (SgT; idT; FinTs; at⁺; at⁻)
  open SignedLog lem₁ using (PosQ)
  open SignedInf lem₁ using (ι∞; _≃∞_; mk≃∞; ≃∞-trans; ι∞-cong)
  open SignedExpect lem₁ using (Int; Ex; bnd≈)
  open Entropy lem₁ using (densPre; logPH; logNH; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL)
  open NegExp lem using (negExp-cong)
  open ExpFamily lem₁ using (partition; weight; probPre; gaussBase; gaussFam; logPartition)
  open ExpFamilyKL lem₁ using (module Members)
  open RealLine lem₁ using (RQ; copairH; lebR)
  open Exp A using (natE)
  open Intervals lem using (InInf; InInf-resp; ge-borel; indH; tv-in; tv-out)
  open ChangeOfVariablesAlg lem₁ using (inf-bnd; bnd-notinf)
  open ExpDist lem₁ using (idW)
  open ExpFamilyGauss lem₁
    using (H; φ; w; Fin; lebR-ae; partition-pos; partition-bnd; log-value; A₀; mean-gauss; int-gauss; H+H)
  open ExpFamilyAux lem₁ using (PosQ-resp; BndQ-resp)
  open GaussAlg signedRing using (kl-square)
  open import QBS.Borel.Core using (⋂; compl)
  open QBS
  open Hom

  ----------------------------------------------------------------------------
  -- x, made 0 at infinity

  private
    finiteH : Hom S WQ WQ
    finiteH = indH (λ x → InInf x → ⊥) (λ e no i → no (InInf-resp (OmegaSemiring.sym A e) i))
      (λ m → compl (⋂ (λ k → ge-borel (natE k) m)))

    zeroW : Hom S WQ WQ
    zeroW = constW {WQ} 0#

    fid : Hom S WQ WQ
    fid = mulH {WQ} finiteH idW

    fid-fin : ∀ x → Bnd x → map fid ⟨$⟩ x ≈ x
    fid-fin x bx = trans (*-cong (tv-in (bnd-notinf x bx)) refl) (*-identityˡ x)

    fid-bnd : ∀ x → Bnd (map fid ⟨$⟩ x)
    fid-bnd x = [ infinite , finite-case ]′ (lem (InInf x))
      where
        infinite : InInf x → Bnd (map fid ⟨$⟩ x)
        infinite i = bnd≈ {WQ} {map fid ⟨$⟩ x} {0#} (trans (*-cong (tv-out (λ no → no i)) refl) (zeroˡ x)) Is-0
        finite-case : (InInf x → ⊥) → Bnd (map fid ⟨$⟩ x)
        finite-case no = bnd≈ {WQ} {map fid ⟨$⟩ x} {x} (fid-fin x (inf-bnd x no)) (inf-bnd x no)

  idF : SgT RQ
  idF = copairH fid zeroW , copairH zeroW fid

  idF-fin : FinTs {RQ} {1} (λ _ → idF)
  idF-fin _ (inj₁ x) = fid-bnd x , Is-0
  idF-fin _ (inj₂ x) = Is-0 , fid-bnd x

  private
    wF : Sg → Hom S RQ WQ
    wF η = weight 1 (λ _ → η) (λ _ → idF)

    -- over variable statistics, so that neither is unfolded
    weight-cong : ∀ η (T T′ : SgT RQ) y → at⁺ T y ≈ at⁺ T′ y → at⁻ T y ≈ at⁻ T′ y →
      map (weight {RQ} 1 (λ _ → η) (λ _ → T)) ⟨$⟩ y ≈ map (weight {RQ} 1 (λ _ → η) (λ _ → T′)) ⟨$⟩ y
    weight-cong η T T′ y e⁺ e⁻ = *-cong
      (expC-cong lem (+-cong (+-cong (*-cong refl e⁺) (*-cong refl e⁻)) refl))
      (negExp-cong (+-cong (+-cong (*-cong refl e⁻) (*-cong refl e⁺)) refl))

    idF⁺ : ∀ y → Fin y → at⁺ idF y ≈ at⁺ idT y
    idF⁺ (inj₁ x) fy = fid-fin x (proj₁ fy)
    idF⁺ (inj₂ x) fy = refl

    idF⁻ : ∀ y → Fin y → at⁻ idF y ≈ at⁻ idT y
    idF⁻ (inj₁ x) fy = refl
    idF⁻ (inj₂ x) fy = fid-fin x (proj₂ fy)

    weights-agree : ∀ η y → Fin y → map (wF η) ⟨$⟩ y ≈ map (w η) ⟨$⟩ y
    weights-agree η y fy = weight-cong η idF idT y (idF⁺ y fy) (idF⁻ y fy)

    -- integrals against h = e^{−x²/2} dλ, for tests that agree at the finite points
    base-ae : ∀ (g g′ : Hom S RQ WQ) → (∀ y → Fin y → map g ⟨$⟩ y ≈ map g′ ⟨$⟩ y) →
      ∫ᴹ {RQ} gaussBase g ≈ ∫ᴹ {RQ} gaussBase g′
    base-ae g g′ e = trans (∫ᴹ-reweight {RQ} φ lebR g)
      (trans (lebR-ae g g′ e) (sym (∫ᴹ-reweight {RQ} φ lebR g′)))

    -- over variables, so that the weights are not unfolded
    mul-agree : ∀ (a a′ g g′ : Hom S RQ WQ) y → map a ⟨$⟩ y ≈ map a′ ⟨$⟩ y → map g ⟨$⟩ y ≈ map g′ ⟨$⟩ y →
      map (mulH {RQ} a g) ⟨$⟩ y ≈ map (mulH {RQ} a′ g′) ⟨$⟩ y
    mul-agree a a′ g g′ y e f = *-cong e f

    wF-int : ∀ η g → ∫ᴹ {RQ} gaussBase (mulH {RQ} (wF η) g) ≈ ∫ᴹ {RQ} gaussBase (mulH {RQ} (w η) g)
    wF-int η g = base-ae (mulH {RQ} (wF η) g) (mulH {RQ} (w η) g)
      (λ y fy → mul-agree (wF η) (w η) g g y (weights-agree η y fy) refl)

  partition-idF : ∀ η →
    partition gaussBase 1 (λ _ → η) (λ _ → idF) ≈ partition gaussBase 1 (λ _ → η) (λ _ → idT)
  partition-idF η = trans (∫ᴹ-cong {RQ} gaussBase {wF η} {mulH {RQ} (wF η) (constW {RQ} 1#)}
      (λ y → sym (*-identityʳ _)))
    (trans (wF-int η (constW {RQ} 1#))
      (∫ᴹ-cong {RQ} gaussBase {mulH {RQ} (w η) (constW {RQ} 1#)} {w η} (λ y → *-identityʳ _)))

  ----------------------------------------------------------------------------
  -- the members of the finite family are the members of `gaussFam`

  module Member (η : Sg) (c : Cut) (hc : partition gaussBase 1 (λ _ → η) (λ _ → idT) * c ≈ 1#) where

    hF : partition gaussBase 1 (λ _ → η) (λ _ → idF) * c ≈ 1#
    hF = trans (*-cong (partition-idF η) refl) hc

    F : Pre (XW RQ)
    F = probPre gaussBase 1 (λ _ → η) (λ _ → idF) c hF

    F-agree : ∀ g → ∫ᴹ {RQ} F g ≈ ∫ᴹ {RQ} (gaussFam η c hc) g
    F-agree g = trans (∫ᴹ-scale {RQ} c (reweightPre {RQ} (wF η) gaussBase) g)
      (trans (*-cong (refl {c}) (trans (∫ᴹ-reweight {RQ} (wF η) gaussBase g)
        (trans (wF-int η g) (sym (∫ᴹ-reweight {RQ} (w η) gaussBase g)))))
        (sym (∫ᴹ-scale {RQ} c (reweightPre {RQ} (w η) gaussBase) g)))

    posF : PosQ (partition gaussBase 1 (λ _ → η) (λ _ → idF))
    posF = PosQ-resp (sym (partition-idF η)) (partition-pos η)

    bndF : BndQ (partition gaussBase 1 (λ _ → η) (λ _ → idF))
    bndF = BndQ-resp (sym (partition-idF η)) (partition-bnd η)

    private
      -- two tests that agree at the finite points have the same integral under the member
      ae : ∀ (g g′ : Hom S RQ WQ) → (∀ y → Fin y → map g ⟨$⟩ y ≈ map g′ ⟨$⟩ y) →
        ∫ᴹ {RQ} (gaussFam η c hc) g ≈ ∫ᴹ {RQ} (gaussFam η c hc) g′
      ae g g′ e = trans (∫ᴹ-scale {RQ} c (reweightPre {RQ} (w η) gaussBase) g)
        (trans (*-cong (refl {c}) (trans (∫ᴹ-reweight {RQ} (w η) gaussBase g)
          (trans (base-ae (mulH {RQ} (w η) g) (mulH {RQ} (w η) g′)
            (λ y fy → mul-agree (w η) (w η) g g′ y refl (e y fy)))
            (sym (∫ᴹ-reweight {RQ} (w η) gaussBase g′)))))
          (sym (∫ᴹ-scale {RQ} c (reweightPre {RQ} (w η) gaussBase) g′)))

      pos-eq : ∫ᴹ {RQ} F (proj₁ idF) ≈ ∫ᴹ {RQ} (gaussFam η c hc) (proj₁ idT)
      pos-eq = trans (F-agree (proj₁ idF)) (ae (proj₁ idF) (proj₁ idT) idF⁺)

      neg-eq : ∫ᴹ {RQ} F (proj₂ idF) ≈ ∫ᴹ {RQ} (gaussFam η c hc) (proj₂ idT)
      neg-eq = trans (F-agree (proj₂ idF)) (ae (proj₂ idF) (proj₂ idT) idF⁻)

    -- x is integrable for the finite statistic too, with E x = η
    int-F : Int {RQ} (probPre gaussBase 1 (λ _ → η) (λ _ → idF) c hF) idF
    int-F = bnd≈ {RQ} pos-eq (proj₁ (int-gauss η c hc)) , bnd≈ {RQ} neg-eq (proj₂ (int-gauss η c hc))

    mean-F : Ex {RQ} (probPre gaussBase 1 (λ _ → η) (λ _ → idF) c hF) idF int-F ≃ η
    mean-F = ≃-trans {Ex {RQ} (probPre gaussBase 1 (λ _ → η) (λ _ → idF) c hF) idF int-F}
      {Ex {RQ} (gaussFam η c hc) idT (int-gauss η c hc)} {η}
      (mk≃ 0# Is-0 (+-cong (+-cong pos-eq (sym neg-eq)) refl)) (mean-gauss η c hc)

  ----------------------------------------------------------------------------
  -- KL(P_{η₁} ‖ P_{η₂})

  private
    -- KL does not see the measure beyond its integrals
    KL-base : ∀ (Q Q′ : Pre (XW RQ)) (e : _≈ᴹ_ {RQ} Q Q′) (p : Hom S RQ WQ) (i : KLInt {RQ} Q p) (j : KLInt {RQ} Q′ p) →
      KL {RQ} Q p i ≃∞ KL {RQ} Q′ p j
    KL-base Q Q′ e p i j = mk≃∞ 0# Is-0 (+-cong (+-cong (same logPH) (sym (same logNH))) refl)
      where
        same : ∀ (h : Hom S WQ WQ) → ∫ᴹ {RQ} (densPre Q p) (_∘H_ S h p) ≈ ∫ᴹ {RQ} (densPre Q′ p) (_∘H_ S h p)
        same h = trans (∫-dens Q p (_∘H_ S h p))
          (trans (e (mulH {RQ} p (_∘H_ S h p))) (sym (∫-dens Q′ p (_∘H_ S h p))))

    half-square : Sg → Sg → Sg
    half-square η₁ η₂ = H *S ((η₂ +S (-S η₁)) *S (η₂ +S (-S η₁)))

    -- A(η₂) − A(η₁) − D = (η₂ − η₁)²/2, over variables
    value-alg : ∀ (η₁ η₂ z a₁ a₂ d : Sg) → a₁ ≃ (H *S (η₁ *S η₁)) +S z → a₂ ≃ (H *S (η₂ *S η₂)) +S z →
      d ≃ ((η₂ +S (-S η₁)) *S η₁) +S 0S → (a₂ +S (-S a₁)) +S (-S d) ≃ half-square η₁ η₂
    value-alg η₁ η₂ z a₁ a₂ d e₁ e₂ ed = ≃-trans {(a₂ +S (-S a₁)) +S (-S d)}
      {(((H *S (η₂ *S η₂)) +S z) +S (-S ((H *S (η₁ *S η₁)) +S z))) +S (-S (((η₂ +S (-S η₁)) *S η₁) +S 0S))}
      {half-square η₁ η₂}
      (+S-cong {a₂ +S (-S a₁)} {((H *S (η₂ *S η₂)) +S z) +S (-S ((H *S (η₁ *S η₁)) +S z))}
        { -S d} { -S (((η₂ +S (-S η₁)) *S η₁) +S 0S)}
        (+S-cong {a₂} {(H *S (η₂ *S η₂)) +S z} { -S a₁} { -S ((H *S (η₁ *S η₁)) +S z)}
          e₂ (-S-cong {a₁} {(H *S (η₁ *S η₁)) +S z} e₁))
        (-S-cong {d} {((η₂ +S (-S η₁)) *S η₁) +S 0S} ed))
      (kl-square H η₁ η₂ z H+H)

    -- `ExpFamilyKL.Members.KL-expFam` for one statistic whose family has A(η) = η²/2 + z and E_{η₁} = η₁.  It is done
    -- over a variable base and statistic: at `gaussBase` and `idF`, comparing the signed values that come out of
    -- `ExpFamilyKL` with ones written here does not finish
    module One {X : QBS S} (h : Pre (XW X)) (T : SgT X) (fin : FinTs {X} {1} (λ _ → T)) (η₁ η₂ : Sg) (n₁ n₂ : Cut)
      (hn₁ : partition h 1 (λ _ → η₁) (λ _ → T) * n₁ ≈ 1#) (hn₂ : partition h 1 (λ _ → η₂) (λ _ → T) * n₂ ≈ 1#)
      (pz₁ : PosQ (partition h 1 (λ _ → η₁) (λ _ → T))) (bz₁ : BndQ (partition h 1 (λ _ → η₁) (λ _ → T)))
      (pz₂ : PosQ (partition h 1 (λ _ → η₂) (λ _ → T))) (bz₂ : BndQ (partition h 1 (λ _ → η₂) (λ _ → T))) where

      module F = Members {X} h 1 (λ _ → T) fin (λ _ → η₁) (λ _ → η₂) n₁ n₂ hn₁ hn₂ pz₁ bz₁ pz₂ bz₂

      -- `int`, `mean` are stated for the family as written, not for the copy `F.P₁`
      KL-one : (int : Int {X} (probPre h 1 (λ _ → η₁) (λ _ → T) n₁ hn₁) T) →
        Ex {X} (probPre h 1 (λ _ → η₁) (λ _ → T) n₁ hn₁) T int ≃ η₁ → (z : Sg) →
        logPartition h 1 (λ _ → η₁) (λ _ → T) pz₁ bz₁ ≃ (H *S (η₁ *S η₁)) +S z →
        logPartition h 1 (λ _ → η₂) (λ _ → T) pz₂ bz₂ ≃ (H *S (η₂ *S η₂)) +S z →
        (i : KLInt {X} F.P₂ F.density) → KL {X} F.P₂ F.density i ≃∞ ι∞ (half-square η₁ η₂)
      KL-one int mean z e₁ e₂ i = ≃∞-trans {KL {X} F.P₂ F.density i} {ι∞ (a +S (-S ((δ *S E) +S 0S)))}
        {ι∞ (half-square η₁ η₂)} (F.KL-expFam (λ _ → int) i) (ι∞-cong
          (value-alg η₁ η₂ z A₁ A₂ ((δ *S E) +S 0S) e₁ e₂
            (+S-cong {δ *S E} {δ *S η₁} {0S} {0S} (*S-congʳ δ {E} {η₁} mean) (≃-refl {0S}))))
        where
          δ = η₂ +S (-S η₁)
          E = Ex {X} (probPre h 1 (λ _ → η₁) (λ _ → T) n₁ hn₁) T int
          A₁ = logPartition h 1 (λ _ → η₁) (λ _ → T) pz₁ bz₁
          A₂ = logPartition h 1 (λ _ → η₂) (λ _ → T) pz₂ bz₂
          a = A₂ +S (-S A₁)

  module _ (η₁ η₂ : Sg) (c₁ c₂ : Cut)
    (hc₁ : partition gaussBase 1 (λ _ → η₁) (λ _ → idT) * c₁ ≈ 1#)
    (hc₂ : partition gaussBase 1 (λ _ → η₂) (λ _ → idT) * c₂ ≈ 1#) where

    private
      module M₁ = Member η₁ c₁ hc₁
      module M₂ = Member η₂ c₂ hc₂
      module G = One {RQ} gaussBase idF idF-fin η₁ η₂ c₁ c₂ M₁.hF M₂.hF M₁.posF M₁.bndF M₂.posF M₂.bndF
      module F = G.F

      eA₁ : logPartition gaussBase 1 (λ _ → η₁) (λ _ → idF) M₁.posF M₁.bndF ≃ (H *S (η₁ *S η₁)) +S A₀
      eA₁ = log-value η₁ (partition gaussBase 1 (λ _ → η₁) (λ _ → idF)) M₁.posF M₁.bndF (partition-idF η₁)

      eA₂ : logPartition gaussBase 1 (λ _ → η₂) (λ _ → idF) M₂.posF M₂.bndF ≃ (H *S (η₂ *S η₂)) +S A₀
      eA₂ = log-value η₂ (partition gaussBase 1 (λ _ → η₂) (λ _ → idF)) M₂.posF M₂.bndF (partition-idF η₂)

    -- the density of P_{η₁} with respect to P_{η₂}
    density : Hom S RQ WQ
    density = F.density

    module _ (Q₁ Q₂ : Pre (XW RQ)) (e₁ : _≈ᴹ_ {RQ} Q₁ (gaussFam η₁ c₁ hc₁))
      (e₂ : _≈ᴹ_ {RQ} Q₂ (gaussFam η₂ c₂ hc₂)) where

      private
        e₂F : _≈ᴹ_ {RQ} Q₂ F.P₂
        e₂F g = trans (e₂ g) (sym (M₂.F-agree g))

      density-gauss : _≈ᴹ_ {RQ} (densPre Q₂ density) Q₁
      density-gauss g = trans (∫-dens Q₂ density g) (trans (e₂F (mulH {RQ} density g))
        (trans (sym (∫-dens F.P₂ density g)) (trans (F.density-expFam g) (trans (M₁.F-agree g) (sym (e₁ g))))))

      KLInt-gauss : KLInt {RQ} Q₂ density
      KLInt-gauss = bnd≈ {RQ} (trans (∫-dens Q₂ density (_∘H_ S logNH density))
        (trans (e₂F (mulH {RQ} density (_∘H_ S logNH density))) (sym (∫-dens F.P₂ density (_∘H_ S logNH density)))))
        F.KLInt-expFam

      KL-gauss : (i : KLInt {RQ} Q₂ density) → KL {RQ} Q₂ density i ≃∞ ι∞ (half-square η₁ η₂)
      KL-gauss i = ≃∞-trans {KL {RQ} Q₂ density i} {KL {RQ} F.P₂ density F.KLInt-expFam} {ι∞ (half-square η₁ η₂)}
        (KL-base Q₂ F.P₂ e₂F density i F.KLInt-expFam)
        (G.KL-one M₁.int-F M₁.mean-F A₀ eA₁ eA₂ F.KLInt-expFam)
