{-# OPTIONS --safe --without-K #-}

-- Quadratic KL from a sup-norm error (plan 07, item 83): `quadratic-KL : QuadraticKL`.  If two log-likelihoods are
-- within e of each other at every point, cosh²(e) ≤ e^c and e^f · h has a mass in (0, ∞), then e^g · h has one too,
-- both have normalisers, and KL(P ‖ Q) ≤ c and KL(Q ‖ P) ≤ c for the normalised measures P and Q.  That
-- c = e² will do is not proved here (`reals/QBS/Reals/EmbeddingSize`).  The constant is not the sharp one of
-- Hoeffding's lemma (c = e²/2).
-- Route: let u = f − g and p = dP/dQ (`ExpSieve.Normalised.ratio`).  Then E_P p = E_P e^{u} · E_P e^{−u}
-- (`Core.mean-ratio`), e^{u} + e^{−u} ≤ e^{e} + e^{−e} at every point (`Core.cosh-pt`), so by the inequality of
-- the means E_P p ≤ cosh²(e) ≤ e^c (`ExpSieveQuadAlg.product-bound`).  Then KL(P ‖ Q) = E_P[log p] ≤ c, since
-- log p ≤ c − 1 + p e^{−c} (`ExpWeightLower.1+≤expW`) and E_P of the right side is at most c.
module QBS.Continuous.ExpSieveQuad where

open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpSieveAlg using (module ExpSieveAlg)
open import QBS.Continuous.ExpSieveQuadAlg using (module ExpSieveQuadAlg; module ExpSieveQuadRing)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

module ExpSieveQuad (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open EmbeddingSizeStatements lem₁
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm;
    +-mono; *-mono; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ; +-comm; commutativeSemiring)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open Bounded A using (Sg; _−_[_,_]; _≃_; ≃-refl; ≃-sym; ≃-trans; +S-cong; _+S_; -S_; 1S; Bnd; finite;
    signedRing)
  open Sg
  open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
  open Weights lem using (WQ; constW)
  open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; constT; fromW)
  open SignedLog lem₁ using (PosQ; logS; logP; logN)
  open SignedInf lem₁ using (ι∞; _≤∞_; mk≤∞; ≤∞-trans)
  open SignedExpect lem₁ using (Int; Ex; Ex∞; Ex∞-ι; Ex∞-mono; ∫+; bnd≈; bnd≤)
  open SignedLimitsAlg lem₁ using (cancel-le)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (mulH)
  open SupTest lem using (∫ᴹ-monoX)
  open Product lem using (cmul)
  open FatouAux lem₁ using (addX)
  open Entropy lem₁ using (logT; densPre)
  open KLDiv lem₁ using (KLInt; KL)
  open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-cong; expW-fin; expW-pos; log-expW; expW-bnd)
  open ExpFamilyPostAux lem₁ using (atSg-+; atSg-const)
  open ExpFamilyKL lem₁ using (expW-logS; expW-neg-logS; ∫probPre; module Mass)
  open MonusAlg lem₁ using (cut-total)
  open Monus lem₁ using (monus; monus-add)
  open SignedOrder A using (_≤S_; mk≤S; ≃⇒≤S; ≤S-refl; ≤S-trans; ≤S-resp; +S-mono-≤)
  open ExpSieve lem₁ using (module Exponents; module Normalised; expW-mono; partition-pos-bnd)
  open ExpSieveAlg signedRing using (neg-cancel)
  open ExpSieveQuadRing signedRing using (recentre; back; split-ratio; swap-diff)
  open ExpWeightLower lem₁ using (posS; 1+≤expW; expW-inverse)
  open import Algebra.Properties.Ring (CommutativeRing.ring signedRing) using () renaming (-‿involutive to -S-involutive)
  open CommutativeRing signedRing using () renaming (+-comm to +S-comm; -‿cong to -S-cong)
  open QBS
  open Hom

  private
    split : ∀ a b → Bnd a → a ≤ b → Σ Cut (λ d → b ≈ a + d)
    split a b fa le = monus b a , sym (monus-add b a fa le)

    module Q = ExpSieveQuadAlg A Bnd cut-total split (λ c a b fc → cancel-le {c} {a} {b} fc) Is-1
      (λ a b → Is-+ {a} {b}) (λ a b → Is-* {a} {b})

    -- s ≤ t without the witness
    unk : ∀ s t → s ≤S t → pos s + neg t ≤ pos t + neg s
    unk s t (mk≤S k bk le) = cancel-le {k} bk
      (≤-trans (≤-reflexive (+-comm k _)) (≤-trans le (≤-reflexive (+-comm _ k))))

    neg-mono : ∀ s t → s ≤S t → -S t ≤S -S s
    neg-mono s t le = mk≤S 0# Is-0 (+-mono (≤-trans (≤-reflexive (+-comm (neg t) (pos s)))
      (≤-trans (unk s t le) (≤-reflexive (+-comm (pos t) (neg s))))) ≤-refl)

    -- a − b ≤ e when a ≤ b + e
    diff≤ : ∀ a b e → a ≤S b +S e → a +S (-S b) ≤S e
    diff≤ a b e le = ≤S-resp (+S-comm (-S b) a) (neg-cancel b e) (+S-mono-≤ (≤S-refl { -S b}) le)

  -- log p ≤ c − 1 + t, for log p = w and t = e^{w − c}
  private
    log-bound : ∀ (p t : Cut) (ft : Bnd t) (pp : PosQ p) (bp : BndQ p) (w c : Sg) → logS p pp bp ≃ w →
      expW (w +S (-S c)) ≈ t →
      logP p + neg ((c +S (-S 1S)) +S posS t ft) ≤ pos ((c +S (-S 1S)) +S posS t ft) + logN p
    log-bound p t ft pp bp w c lw et = unk (logS p pp bp) ((c +S (-S 1S)) +S posS t ft)
      (≤S-resp (≃-sym lw) ≃-refl (≤S-resp (recentre c 1S w) ≃-refl
        (+S-mono-≤ (≤S-refl {c +S (-S 1S)}) (≤S-trans (1+≤expW (w +S (-S c))) value))))
      where
        value : posS (expW (w +S (-S c))) (expW-fin (w +S (-S c))) ≤S posS t ft
        value = ≃⇒≤S (Bounded.mk≃ 0# Is-0 (+-cong (+-cong et refl) refl))

  -- two exponents within e of each other, normalised
  module Core {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) (nf ng : Cut)
    (hnf : ∫ᴹ {X} h (expWT f) * nf ≈ 1#) (hng : ∫ᴹ {X} h (expWT g) * ng ≈ 1#)
    (pf : PosQ (∫ᴹ {X} h (expWT f))) (bf : BndQ (∫ᴹ {X} h (expWT f)))
    (pg : PosQ (∫ᴹ {X} h (expWT g))) (bg : BndQ (∫ᴹ {X} h (expWT g)))
    (e c : Sg) (cb : CoshBound e c) (upper : ∀ x → atSg f ff x ≤S atSg g fg x +S e)
    (lower : ∀ x → atSg g fg x ≤S atSg f ff x +S e) where

    module N = Normalised h f g ff fg nf ng hnf hng pf bf pg bg
    module U = Exponents h f g ff fg
    open N.E using (ratio)
    open N.F using (P)
    open N.G using () renaming (P to Q′)
    module M = Mass P N.F.mass

    u : ∣ X ∣ → Sg
    u x = atSg U.diff U.fDiff x

    up down : Hom S X WQ
    up = U.ratio
    down = expWT (-T U.diff)

    upI downI m : Cut
    upI = ∫ᴹ {X} P up
    downI = ∫ᴹ {X} P down
    m = expW e + expW (-S e)

    cosh-pt : ∀ x → expW (u x) + expW (-S u x) ≤ m
    cosh-pt x = Q.cosh-mono (expW (u x)) (expW (-S u x)) (expW e) (expW (-S e))
      (expW-fin (u x)) (expW-fin (-S u x)) (expW-fin (-S e)) (expW-inverse (u x)) (expW-inverse e)
      (expW-mono u≤) (expW-mono -u≤) (expW-mono (≤S-resp ≃-refl
        (-S-involutive (u x)) (neg-mono (-S u x) e -u≤))) (expW-mono (neg-mono (u x) e u≤))
      where
        a = atSg f ff x
        b = atSg g fg x
        u≤ : u x ≤S e
        u≤ = ≤S-resp (≃-sym (U.diff-at x)) ≃-refl (diff≤ a b e (upper x))
        -u≤ : -S u x ≤S e
        -u≤ = ≤S-resp (≃-sym (≃-trans (-S-cong (U.diff-at x)) (swap-diff a b))) ≃-refl (diff≤ b a e (lower x))

    sum≤ : upI + downI ≤ m
    sum≤ = ≤-trans (≤-reflexive (sym (∫+ P up down)))
      (≤-trans (∫ᴹ-monoX P {addX up down} {constW {X} m} cosh-pt) (≤-reflexive (M.∫const m)))

    private
      m-fin : Bnd m
      m-fin = Is-+ {expW e} {expW (-S e)} (expW-fin e) (expW-fin (-S e))

    product≤ : upI * downI ≤ expW c
    product≤ = Q.product-bound upI downI m (expW c) (bnd≤ {X} (≤-trans (≤-+ʳ {upI} {downI}) sum≤) m-fin)
      (bnd≤ {X} (≤-trans (≤-trans (≤-+ʳ {downI} {upI}) (≤-reflexive (+-comm downI upI))) sum≤) m-fin)
      (expW-fin c) sum≤ cb

    -- E_P e^{−u} = Z_g / Z_f
    down-value : downI ≈ nf * U.Zg
    down-value = trans (∫probPre h (expWT f) down nf)
      (trans (cmul h nf (mulH {X} (expWT f) down))
      (*-cong refl (∫ᴹ-cong {X} h {mulH {X} (expWT f) down} {expWT g} pt)))
      where
        pt : ∀ x → expW (atSg f ff x) * expW (-S u x) ≈ expW (atSg g fg x)
        pt x = trans (sym (expW-+ a (-S u x))) (expW-cong {a +S (-S u x)} {b}
          (≃-trans (+S-cong (≃-refl {a}) (-S-cong (U.diff-at x))) (back a b)))
          where
            a = atSg f ff x
            b = atSg g fg x

    -- p = e^{u} E_P e^{−u}
    ratio-pt : ∀ x → map ratio ⟨$⟩ x ≈ downI * (map up ⟨$⟩ x)
    ratio-pt x = trans (expW-cong {atSg N.E.diff N.E.fDiff x} {u x +S ((-S lf) +S lg)} value)
      (trans (expW-+ (u x) ((-S lf) +S lg)) (trans (*-comm _ _) (*-cong factor refl)))
      where
        a = atSg f ff x
        b = atSg g fg x
        lf = N.F.logZ
        lg = N.G.logZ
        value : atSg N.E.diff N.E.fDiff x ≃ u x +S ((-S lf) +S lg)
        value = ≃-trans (N.E.diff-at x) (≃-trans (+S-cong (N.F.shifted-at x) (-S-cong (N.G.shifted-at x)))
          (≃-trans (split-ratio a b lf lg) (+S-cong (≃-sym (U.diff-at x)) (≃-refl {(-S lf) +S lg}))))
        factor : expW ((-S lf) +S lg) ≈ downI
        factor = trans (expW-+ (-S lf) lg) (trans (*-cong (expW-neg-logS U.Zf pf bf nf hnf) (expW-logS U.Zg pg bg))
          (sym down-value))

    mean-ratio : ∫ᴹ {X} P ratio ≈ upI * downI
    mean-ratio = trans (∫ᴹ-cong {X} P {ratio} {mulH {X} (constW {X} downI) up} ratio-pt)
      (trans (cmul P downI up) (*-comm downI upI))

    -- the test c − 1 + p e^{−c}
    shift : SgT X
    shift = N.E.diff +T constT (-S c)

    tail : Hom S X WQ
    tail = expWT shift

    c-1 : Sg
    c-1 = c +S (-S 1S)

    T : SgT X
    T = constT c-1 +T fromW tail

    private
      shift-value : ∀ x → map tail ⟨$⟩ x ≈ expW (atSg N.E.diff N.E.fDiff x +S (-S c))
      shift-value x = expW-cong {atSg shift fs x} {atSg N.E.diff N.E.fDiff x +S (-S c)}
        (≃-trans (atSg-+ N.E.fDiff (SignedTest.FinT-constT lem₁ (-S c)) x)
          (+S-cong (≃-refl {atSg N.E.diff N.E.fDiff x}) (atSg-const {X} (-S c) x)))
        where
          fs = SignedTest.FinT-+T lem₁ {f = N.E.diff} {constT (-S c)} N.E.fDiff (SignedTest.FinT-constT lem₁ (-S c))

      tail-pt : ∀ x → map tail ⟨$⟩ x ≈ expW (-S c) * (map ratio ⟨$⟩ x)
      tail-pt x = trans (shift-value x) (trans (expW-+ (atSg N.E.diff N.E.fDiff x) (-S c)) (*-comm _ _))

    tail≤ : ∫ᴹ {X} P tail ≤ 1#
    tail≤ = ≤-trans (≤-reflexive (trans (∫ᴹ-cong {X} P {tail} {mulH {X} (constW {X} (expW (-S c))) ratio} tail-pt)
      (cmul P (expW (-S c)) ratio)))
      (≤-trans (*-mono (expW (-S c)) (≤-trans (≤-reflexive mean-ratio) product≤))
      (≤-reflexive (trans (*-comm _ _) (expW-inverse c))))

    private
      tail-fin : ∀ x → Bnd (map tail ⟨$⟩ x)
      tail-fin x = expW-fin (atSg shift (SignedTest.FinT-+T lem₁ {f = N.E.diff} {constT (-S c)} N.E.fDiff
        (SignedTest.FinT-constT lem₁ (-S c))) x)

    T-at : ∣ X ∣ → Sg
    T-at x = c-1 +S posS (map tail ⟨$⟩ x) (tail-fin x)

    log≤T : ∀ x → logP (map ratio ⟨$⟩ x) + neg (T-at x) ≤ pos (T-at x) + logN (map ratio ⟨$⟩ x)
    log≤T x = log-bound (map ratio ⟨$⟩ x) (map tail ⟨$⟩ x) (tail-fin x) (expW-pos w) (expW-bnd w) w c (log-expW w)
      (sym (shift-value x))
      where
        w = atSg N.E.diff N.E.fDiff x

    D : Pre (XW X)
    D = densPre Q′ ratio

    private
      posI : ∫ᴹ {X} D (posT T) ≈ pos c-1 + ∫ᴹ {X} P tail
      posI = trans (N.ratio-density (posT T))
        (trans (∫+ P (constW {X} (pos c-1)) tail) (+-cong (M.∫const (pos c-1)) refl))

      negI : ∫ᴹ {X} D (negT T) ≈ neg c-1 + 0#
      negI = trans (N.ratio-density (negT T))
        (trans (∫+ P (constW {X} (neg c-1)) (constW {X} 0#)) (+-cong (M.∫const (neg c-1)) (M.∫const 0#)))

    int-T : Int D T
    int-T = bnd≈ {X} posI (Is-+ {pos c-1} {∫ᴹ {X} P tail} (pos-fin c-1) (bnd≤ {X} tail≤ Is-1)) ,
      bnd≈ {X} negI (Is-+ {neg c-1} {0#} (neg-fin c-1) Is-0)

    value≤ : Ex D T int-T ≤S c
    value≤ = mk≤S 0# Is-0 (≤-trans (≤-reflexive (trans (+-cong (+-cong posI refl) refl)
      (solve 3 (λ p j n → ((p :+ con 0) :+ j) :+ n :+ con 0 := (p :+ n) :+ j) refl (pos c) (∫ᴹ {X} P tail) (neg c))))
      (≤-trans (+-mono (≤-refl {pos c + neg c}) tail≤)
      (≤-reflexive (trans (solve 2 (λ p n → (p :+ n) :+ con 1 := p :+ ((n :+ con 1) :+ con 0) :+ con 0) refl
        (pos c) (neg c)) (+-cong (+-cong refl (sym negI)) refl)))))

    KL≤ : (i : KLInt Q′ ratio) → KL Q′ ratio i ≤∞ ι∞ c
    KL≤ i = ≤∞-trans {KL Q′ ratio i} {Ex∞ D T (proj₂ int-T)} {ι∞ c}
      (Ex∞-mono D (logT ratio) T i (proj₂ int-T) log≤T)
      (≤∞-trans {Ex∞ D T (proj₂ int-T)} {ι∞ (Ex D T int-T)} {ι∞ c}
        (SignedInf.≤∞-refl lem₁ {Ex∞ D T (proj₂ int-T)} {ι∞ (Ex D T int-T)} (Ex∞-ι D T int-T))
        (mk≤∞ (_≤S_.k value≤) (_≤S_.k-fin value≤) (_≤S_.le value≤)))

    bound : KLBound {X} P Q′ c
    bound = ratio , N.ratio-density , N.KLInt-ratio , KL≤ N.KLInt-ratio

  private
    inverse : ∀ Z (p : PosQ Z) (b : BndQ Z) → Σ Cut (λ n → Z * n ≈ 1#)
    inverse Z p b = expW (-S logS Z p b) ,
      trans (*-cong (sym (expW-logS Z p b)) refl) (expW-inverse (logS Z p b))

  quadratic-KL : QuadraticKL
  quadratic-KL h f g ff fg e c cb within pf bf =
    (pg , bg) , (inverse _ pf bf , inverse _ pg bg) , λ nf ng hnf hng →
      Core.bound h f g ff fg nf ng hnf hng pf bf pg bg e c cb upper lower ,
      Core.bound h g f fg ff ng nf hng hnf pg bg pf bf e c cb lower upper
    where
      upper = λ x → proj₁ (within x)
      lower = λ x → proj₂ (within x)
      mass-g = partition-pos-bnd h f g ff fg e upper lower pf bf
      pg = proj₁ mass-g
      bg = proj₂ mass-g
