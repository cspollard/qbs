{-# OPTIONS --safe --without-K #-}

-- Sums of signed tests and shifted log-likelihoods (plan 07, items 84 and 85; used by `Inference/EmbeddingSize`):
--   * `FinT-sumT`, `atSg-sumT`: the value of `sumT` is the sum of the values;
--   * `Σ-mono-≤`: finite sums of signed values are monotone;  `Σ-single`: a sum with one term that is not zero;
--   * `KLBound-resp`: `KLBound` depends on the two measures only up to `≈ᴹ`;
--   * `KLWithin-shift`: a log-likelihood g may be replaced by g + B for a constant B, since the normalised measures
--     are the same, while the mass is multiplied by e^{B}.
-- Route: induction on the number of terms; the integrals of `KLBound` are rewritten along `≈ᴹ`; `expW-+`.
module QBS.Inference.EmbeddingSizeAux where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≢_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.SgMoments using (module SgMoments)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

module EmbeddingSizeAux (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open EmbeddingSizeStatements lem₁
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc;
    *-identityˡ; ≤-reflexive; ≤-trans)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-trans; +S-cong; _+S_; -S_; 0S; signedRing)
  open SignedOrder A using (_≤S_; ≤S-refl; +S-mono-≤)
  open SgLinAlg signedRing using () renaming (Σ to ΣS; Σ-0 to ΣS-0; Σ-cong to ΣS-cong)
  open Bounded A using (+S-identityˡ)
  open import Algebra.Bundles using (CommutativeRing)
  open CommutativeRing signedRing using () renaming (+-identityʳ to +S-identityʳ)
  open Weights lem using (WQ; constW)
  open SFiniteReweight lem using (mulH; reweightPre)
  open SFiniteSum lem using (scalePre)
  open SignedTest lem₁ using (SgT; posT; negT; FinT; FinTs; FinT-+T; FinT-constT)
  open SignedLog lem₁ using (PosQ)
  open SignedInf lem₁ using (mk≤∞; module _≤∞_)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open Product lem using (cmul)
  open Entropy lem₁ using (logT; densPre; ∫-dens)
  open KLDiv lem₁ using (KLInt)
  open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-pos; expW-bnd)
  open ExpFamilyPostAux lem₁ using (atSg-+; atSg-const)
  open ExpFamilyKL lem₁ using (∫probPre)
  open ExpWeightLower lem₁ using (expW-inverse)
  open MonusAlg lem₁ using (BndQ-≈)
  open SignedLog lem₁ using (PosQ-mul; BndQ-mul)
  open SgMoments lem₁ using (sumT)
  open QBS
  open Hom
  open _⊑_ using (ap)

  ----------------------------------------------------------------------------
  -- sums

  FinT-sumT : ∀ {X : QBS S} N (F : Fin N → SgT X) → FinTs F → FinT (sumT N F)
  FinT-sumT zero F fF = FinT-constT 0S
  FinT-sumT (suc N) F fF = FinT-+T {f = F zero} {sumT N (λ i → F (suc i))} (fF zero)
    (FinT-sumT N (λ i → F (suc i)) (λ i → fF (suc i)))

  atSg-sumT : ∀ {X : QBS S} N (F : Fin N → SgT X) (fF : FinTs F) x →
    atSg (sumT N F) (FinT-sumT N F fF) x ≃ ΣS N (λ i → atSg (F i) (fF i) x)
  atSg-sumT {X} zero F fF x = atSg-const {X} 0S x
  atSg-sumT (suc N) F fF x = ≃-trans (atSg-+ (fF zero) (FinT-sumT N (λ i → F (suc i)) (λ i → fF (suc i))) x)
    (+S-cong (≃-refl {atSg (F zero) (fF zero) x}) (atSg-sumT N (λ i → F (suc i)) (λ i → fF (suc i)) x))

  Σ-mono-≤ : ∀ N (u v : Fin N → Sg) → (∀ i → u i ≤S v i) → ΣS N u ≤S ΣS N v
  Σ-mono-≤ zero u v le = ≤S-refl
  Σ-mono-≤ (suc N) u v le = +S-mono-≤ (le zero) (Σ-mono-≤ N (λ i → u (suc i)) (λ i → v (suc i)) (λ i → le (suc i)))

  Σ-single : ∀ N (u : Fin N → Sg) j → (∀ i → i ≢ j → u i ≃ 0S) → ΣS N u ≃ u j
  Σ-single (suc N) u zero z = ≃-trans (+S-cong (≃-refl {u zero})
    (≃-trans (ΣS-cong N (λ i → z (suc i) (λ ()))) (ΣS-0 N))) (+S-identityʳ (u zero))
  Σ-single (suc N) u (suc j) z = ≃-trans (+S-cong (z zero (λ ()))
    (Σ-single N (λ i → u (suc i)) j (λ i ne → z (suc i) (λ e → ne (suc-inj e))))) (+S-identityˡ (u (suc j)))
    where
      suc-inj : ∀ {n} {a b : Fin n} → Fin.suc a ≡.≡ Fin.suc b → a ≡.≡ b
      suc-inj ≡.refl = ≡.refl

  ----------------------------------------------------------------------------
  -- KL bounds up to equality of measures

  KLBound-resp : ∀ {X : QBS S} (P P′ Q Q′ : Pre (XW X)) (c : Sg) → _≈ᴹ_ {X} P P′ → _≈ᴹ_ {X} Q Q′ →
    KLBound {X} P Q c → KLBound {X} P′ Q′ c
  KLBound-resp {X} P P′ Q Q′ c eP eQ (p , dens , i , le) =
    p , (λ k → trans (move k) (trans (dens k) (eP k))) , i′ , mk≤∞ (_≤∞_.k le) (_≤∞_.k-fin le)
      (≤-trans (≤-reflexive (+-cong (+-cong (move (posT (logT p))) refl) refl))
      (≤-trans (_≤∞_.le le) (≤-reflexive (+-cong (+-cong refl (sym (move (negT (logT p))))) refl))))
    where
      move : ∀ k → ∫ᴹ {X} (densPre Q′ p) k ≈ ∫ᴹ {X} (densPre Q p) k
      move k = trans (∫-dens Q′ p k) (trans (sym (eQ _)) (sym (∫-dens Q p k)))
      i′ : KLInt Q′ p
      i′ = let n , b = i in n , ≤-trans (≤-reflexive (move (negT (logT p)))) b

  ----------------------------------------------------------------------------
  -- a constant added to a log-likelihood

  private
    PosQ-≈ : ∀ {a b} → a ≈ b → PosQ a → PosQ b
    PosQ-≈ e (q , 0<q , m) = q , 0<q , ap (≤-reflexive e) q m

  -- a weight multiplied by a constant, and the scale divided by it
  private
    normal-scale : ∀ {X : QBS S} (h : Pre (XW X)) (w w′ : Hom S X WQ) (n m up : Cut) →
      (∀ x → map w′ ⟨$⟩ x ≈ up * (map w ⟨$⟩ x)) → m * up ≈ n →
      _≈ᴹ_ {X} (scalePre {X} m (reweightPre {X} w′ h)) (scalePre {X} n (reweightPre {X} w h))
    normal-scale {X} h w w′ n m up ww mu k = trans (∫probPre {X} h w′ k m)
      (trans (cmul h m (mulH {X} w′ k))
      (trans (*-cong refl (trans (∫ᴹ-cong {X} h {mulH {X} w′ k} {mulH {X} (constW {X} up) (mulH {X} w k)}
          (λ x → trans (*-cong (ww x) refl) (*-assoc up _ _))) (cmul h up (mulH {X} w k))))
      (trans (trans (sym (*-assoc m up _)) (*-cong mu refl))
      (sym (trans (∫probPre {X} h w k n) (cmul h n (mulH {X} w k)))))))

  module Shifted {X : QBS S} (h : Pre (XW X)) (g g′ : SgT X) (fg : FinT g) (fg′ : FinT g′) (B : Sg)
    (eq : ∀ x → atSg g′ fg′ x ≃ atSg g fg x +S B) where

    private
      down up : Cut
      down = expW (-S B)
      up = expW B

      weights : ∀ x → map (expWT g′) ⟨$⟩ x ≈ up * (map (expWT g) ⟨$⟩ x)
      weights x = trans (ExpWeight.expW-cong lem₁ {atSg g′ fg′ x} {atSg g fg x +S B} (eq x))
        (trans (expW-+ (atSg g fg x) B) (*-comm _ _))

      cancel : ∀ a → down * (up * a) ≈ a
      cancel a = trans (sym (*-assoc down up a)) (trans (*-cong (trans (*-comm down up) (expW-inverse B)) refl)
        (*-identityˡ a))

    mass-up : mass h g′ ≈ up * mass h g
    mass-up = trans (∫ᴹ-cong {X} h {expWT g′} {mulH {X} (constW {X} up) (expWT g)} weights)
      (cmul h up (expWT g))

    mass-down : mass h g ≈ down * mass h g′
    mass-down = sym (trans (*-cong refl mass-up) (cancel (mass h g)))

    normal-eq : ∀ n → _≈ᴹ_ {X} (normal h g′ (down * n)) (normal h g n)
    normal-eq n = normal-scale h (expWT g) (expWT g′) n (down * n) up weights
      (trans (*-comm _ up) (trans (sym (*-assoc up down n)) (trans (*-cong (expW-inverse B) refl) (*-identityˡ n))))

    normaliser : ∀ n → mass h g′ * n ≈ 1# → mass h g * (up * n) ≈ 1#
    normaliser n e = trans (sym (*-assoc _ up n)) (trans (*-cong (trans (*-comm _ up) (sym mass-up)) refl) e)

    normaliser′ : ∀ n → mass h g * n ≈ 1# → mass h g′ * (down * n) ≈ 1#
    normaliser′ n e = trans (*-cong mass-up refl) (trans (*-assoc up _ _)
      (trans (*-cong refl (trans (sym (*-assoc _ down n)) (trans (*-cong (*-comm _ down) refl) (*-assoc down _ n))))
      (trans (sym (*-assoc up down _)) (trans (*-cong (expW-inverse B) refl) (trans (*-identityˡ _) e)))))

  KLWithin-shift : ∀ {X : QBS S} (h : Pre (XW X)) (f g g′ : SgT X) (fg : FinT g) (fg′ : FinT g′) (B c : Sg) →
    (∀ x → atSg g′ fg′ x ≃ atSg g fg x +S B) → KLWithin h f g′ c → KLWithin h f g c
  KLWithin-shift {X} h f g g′ fg fg′ B c eq ((pg , bg) , ((nf , hnf) , (ng , hng)) , bounds) =
    (pos-g , bnd-g) , ((nf , hnf) , (expW B * ng , M.normaliser ng hng)) , λ mf mg hmf hmg →
      let ng′ = expW (-S B) * mg
          P-Q , Q-P = bounds mf ng′ hmf (M.normaliser′ mg hmg)
      in KLBound-resp (normal h f mf) (normal h f mf) (normal h g′ ng′) (normal h g mg) c (λ _ → refl) (M.normal-eq mg) P-Q ,
         KLBound-resp (normal h g′ ng′) (normal h g mg) (normal h f mf) (normal h f mf) c (M.normal-eq mg) (λ _ → refl) Q-P
    where
      module M = Shifted h g g′ fg fg′ B eq
      pos-g : PosQ (mass h g)
      pos-g = PosQ-≈ (sym M.mass-down) (PosQ-mul {expW (-S B)} {mass h g′} (expW-pos (-S B)) pg)
      bnd-g : BndQ (mass h g)
      bnd-g = BndQ-≈ M.mass-down (BndQ-mul {expW (-S B)} {mass h g′} (expW-bnd (-S B)) bg)
