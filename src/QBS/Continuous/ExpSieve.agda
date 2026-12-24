{-# OPTIONS --safe --without-K #-}

-- KL divergence from a sup-norm error in the exponent (plan 07, item 66 (a)).  h is a base measure, f and g are finite
-- signed tests (`FinT`, not assumed bounded), ε is a signed value, and e^f · h is h reweighted by `expWT f`.
-- "f − g ≤ ε" means `f x ≤S g x +S ε` at every point x, in the order of `Analysis/SignedOrder` on the values
-- `ExpWeight.atSg`; |f − g| ≤ ε is this together with `g x ≤S f x +S ε` (so ε ≥ 0 wherever X has a point).
--   * `KL-le-exponent`: if the log of a density p is at most c everywhere and p · Q has mass 1, then KL(p·Q ‖ Q) ≤ c;
--   * `Exponents`: e^{f−g} is a density of e^f · h against e^g · h (`ratio-density`, `KLInt-ratio`), and if f − g ≤ ε
--     and both have mass 1, KL(e^f·h ‖ e^g·h) ≤ ε (`KL-sup`; only this one-sided bound is used);
--   * `Nearby.partition-le`, `Nearby.logZ-le`, `logZ-sup`: with partitions Z_f, Z_g ∈ (0, ∞), |f − g| ≤ ε gives |log Z_f − log Z_g| ≤ ε, and
--     `partition-pos-bnd`: then Z_g ∈ (0, ∞) follows from Z_f ∈ (0, ∞);
--   * `Normalised`: for normalisers n_f, n_g, P = n_f e^f · h and Q = n_g e^g · h, the ratio
--     e^{(f − log Z_f) − (g − log Z_g)} is a density of P against Q (`ratio-density`), and |f − g| ≤ ε gives
--     KL(P ‖ Q) ≤ 2ε (`KL-sup-norm`).
--   * `logS-mono`, `expW-mono`.
-- Route: `KL-le-exponent` compares log p with the constant c by `SignedExpect.Ex∞-mono` (`ExpWeight.log-expW-eq`,
-- cancelling the witnesses).  `Nearby.logZ-le` integrates e^f ≤ e^ε e^g and takes logarithms (`SignedLog.log-mul`,
-- `ExpWeight.log-expW`).  P is e^{f − log Z_f} · h (`ExpFamilyKL.expW-neg-logS`), which has mass 1, so `KL-sup-norm`
-- is `KL-le-exponent` for the shifted exponents (`ExpSieveAlg.ratio-split`, `ratio-bound`).
module QBS.Continuous.ExpSieve where

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut; _⊑_)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.ExpLower using (expC; expC-mono)
open import QBS.Analysis.NegExp using (module NegExp)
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
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.ExpSieveAlg using (module ExpSieveAlg)

module ExpSieve (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc;
    *-identityˡ; *-identityʳ; +-comm; +-assoc; +-mono; *-mono; ≤-refl; ≤-trans; ≤-reflexive; commutativeSemiring)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-sym; ≃-trans; +S-cong; _+S_; -S_; 0S; Bnd; finite; signedRing)
  open Sg
  open SubSemiring finite using (Is-0; Is-1; Is-+)
  open NegExp lem using (negExp)
  open Weights lem using (WQ; constW)
  open SignedTest lem₁ using (SgT; posT; negT; FinT; _+T_; -T_; constT; FinT-+T; FinT-negT; FinT-constT)
  open SignedLog lem₁ using (PosQ; logS; logP-mono; logN-anti; log-mul; PosQ-mul; BndQ-mul)
  open SignedInf lem₁ using (ι∞; _≃∞_; _≤∞_; ≃∞-trans; ≤∞-refl; ≤∞-trans; ι∞-cong)
  open SignedExpect lem₁ using (Int⁻; Ex∞; Ex∞-ι; Ex∞-mono; bnd≈)
  open SignedLimitsAlg lem₁ using (cancel-le)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (reweightPre; ∫ᴹ-reweight; mulH)
  open SFiniteSum lem using (scalePre; ∫ᴹ-scale)
  open SupTest lem using (∫ᴹ-monoX)
  open Product lem using (cmul)
  open Entropy lem₁ using (logT; densPre; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL; KLInt-fin)
  open ExpWeight lem₁ using (expW; expWT; atSg; expC-add; expW-+; expW-0; expW-cong; expW-pos; expW-bnd; exp-inv;
    log-expW; log-expW-eq)
  open ExpFamilyPostAux lem₁ using (atSg-+; atSg-neg; atSg-const; reweight-reweight; reweight-cong)
  open ExpFamilyKL lem₁ using (expW-neg-logS; module Mass)
  open LebesgueShiftAlg lem using (bnd-rat)
  open MonusAlg lem₁ using (rat-bnd)
  open SignedOrder A using (_≤S_; mk≤S; ≃⇒≤S; ≤S-refl; ≤S-trans; ≤S-resp; +S-mono-≤)
  open ExpSieveAlg signedRing using (add-diff; neg-cancel; ratio-split; ratio-bound)
  open CommutativeRing signedRing using () renaming (+-comm to +S-comm; -‿inverseˡ to +S-inverseˡ; -‿cong to -S-cong)
  open QBS
  open Hom
  open _⊑_

  ----------------------------------------------------------------------------
  -- a density whose logarithm is bounded

  private
    -- a = log⁺, b = log⁻ of e^{p − n}; p − n ≤ q − m, with witness k
    le-pt : ∀ a b p n q m k → Bnd n → Bnd k → a + n ≈ p + b → p + m + k ≤ q + n + k → a + m ≤ q + b
    le-pt a b p n q m k bn bk eq le = cancel-le {n + k} (Is-+ {n} {k} bn bk)
      (≤-trans (≤-reflexive (trans (solve 4 (λ n k a m → (n :+ k) :+ (a :+ m) := (a :+ n) :+ (m :+ k)) refl n k a m)
          (trans (+-cong eq refl)
            (solve 4 (λ p b m k → (p :+ b) :+ (m :+ k) := b :+ (p :+ m :+ k)) refl p b m k))))
        (≤-trans (+-mono (≤-refl {b}) le)
          (≤-reflexive (solve 4 (λ b q n k → b :+ (q :+ n :+ k) := (n :+ k) :+ (q :+ b)) refl b q n k))))

  module _ {X : QBS S} (Q : Pre (XW X)) (e : SgT X) (fe : FinT e) (c : Sg) where

    KL-le-exponent : (∀ x → atSg e fe x ≤S c) → ∫ᴹ {X} (densPre Q (expWT e)) (constW {X} 1#) ≈ 1# →
      (i : KLInt Q (expWT e)) → KL Q (expWT e) i ≤∞ ι∞ c
    KL-le-exponent le mass i = ≤∞-trans {KL Q (expWT e) i} {Ex∞ P (constT c) (proj₂ ic)} {ι∞ c}
      (Ex∞-mono P (logT (expWT e)) (constT c) i (proj₂ ic) pt)
      (≤∞-refl {Ex∞ P (constT c) (proj₂ ic)} {ι∞ c}
        (≃∞-trans {Ex∞ P (constT c) (proj₂ ic)} {ι∞ (SignedExpect.Ex lem₁ P (constT c) ic)} {ι∞ c}
          (Ex∞-ι P (constT c) ic) (ι∞-cong (M.Ex-const c))))
      where
        P = densPre Q (expWT e)
        module M = Mass P mass
        ic = M.Int-const c
        pt : ∀ x → _
        pt x = le-pt _ _ (pos s) (neg s) (pos c) (neg c) (_≤S_.k (le x)) (neg-fin s) (_≤S_.k-fin (le x))
          (log-expW-eq s) (_≤S_.le (le x))
          where s = atSg e fe x

  ----------------------------------------------------------------------------
  -- two exponents against one base

  module Exponents {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) where

    -- e^f · h and e^g · h, their partitions, and the ratio e^{f−g}
    Pf Pg : Pre (XW X)
    Pf = reweightPre {X} (expWT f) h
    Pg = reweightPre {X} (expWT g) h

    Zf Zg : Cut
    Zf = ∫ᴹ {X} h (expWT f)
    Zg = ∫ᴹ {X} h (expWT g)

    diff : SgT X
    diff = f +T (-T g)

    fDiff : FinT diff
    fDiff = FinT-+T {f = f} { -T g} ff (FinT-negT {f = g} fg)

    ratio : Hom S X WQ
    ratio = expWT diff

    diff-at : ∀ x → atSg diff fDiff x ≃ atSg f ff x +S (-S atSg g fg x)
    diff-at x = ≃-trans (atSg-+ ff (FinT-negT {f = g} fg) x) (+S-cong (≃-refl {atSg f ff x}) (atSg-neg fg x))

    private
      weights : ∀ x → (map (expWT g) ⟨$⟩ x) * (map ratio ⟨$⟩ x) ≈ map (expWT f) ⟨$⟩ x
      weights x = trans (sym (expW-+ t d)) (expW-cong {t +S d} {s}
          (≃-trans (+S-cong (≃-refl {t}) (diff-at x)) (add-diff s t)))
        where
          s = atSg f ff x
          t = atSg g fg x
          d = atSg diff fDiff x

    ratio-density : _≈ᴹ_ {X} (densPre Pg ratio) Pf
    ratio-density k = trans (reweight-reweight ratio (expWT g) h k)
      (reweight-cong {X} {mulH {X} (expWT g) ratio} {expWT f} h weights k)

    KLInt-ratio : Zg ≈ 1# → KLInt Pg ratio
    KLInt-ratio g1 = KLInt-fin Pg ratio (bnd≈ {X} {∫ᴹ {X} Pg (constW {X} 1#)} {1#}
      (trans (∫ᴹ-reweight {X} (expWT g) h (constW {X} 1#))
        (trans (∫ᴹ-cong {X} h {mulH {X} (expWT g) (constW {X} 1#)} {expWT g} (λ x → *-identityʳ _)) g1)) Is-1)

    private
      mass-f : ∫ᴹ {X} Pf (constW {X} 1#) ≈ Zf
      mass-f = trans (∫ᴹ-reweight {X} (expWT f) h (constW {X} 1#))
        (∫ᴹ-cong {X} h {mulH {X} (expWT f) (constW {X} 1#)} {expWT f} (λ x → *-identityʳ _))

    -- KL(e^f·h ‖ e^g·h) ≤ ε when f − g ≤ ε and e^f · h is a probability
    KL-sup : (ε : Sg) → (∀ x → atSg f ff x ≤S atSg g fg x +S ε) → Zf ≈ 1# →
      (i : KLInt Pg ratio) → KL Pg ratio i ≤∞ ι∞ ε
    KL-sup ε le f1 i = KL-le-exponent Pg diff fDiff ε bound
      (trans (ratio-density (constW {X} 1#)) (trans mass-f f1)) i
      where
        bound : ∀ x → atSg diff fDiff x ≤S ε
        bound x = ≤S-resp (≃-sym (≃-trans (diff-at x) (+S-comm (atSg f ff x) (-S t)))) (neg-cancel t ε)
          (+S-mono-≤ (≤S-refl { -S t}) (le x))
          where t = atSg g fg x

  ----------------------------------------------------------------------------
  -- the partitions

  -- log is monotone
  logS-mono : ∀ {x y} (px : PosQ x) (bx : BndQ x) (py : PosQ y) (by : BndQ y) → x ≤ y → logS x px bx ≤S logS y py by
  logS-mono px bx py by le = mk≤S 0# Is-0 (+-mono (+-mono (logP-mono le) (logN-anti le)) ≤-refl)

  private
    -- e^{a − b} as e^{a + m} e^{−b} e^{−m}, for finite m
    widen : ∀ a b m → expC lem m * negExp m ≈ 1# → expC lem (a + m) * (negExp b * negExp m) ≈ expC lem a * negExp b
    widen a b m e = trans (*-cong (expC-add a m) refl)
      (trans (solve 4 (λ p q r s → (p :* q) :* (r :* s) := (p :* r) :* (q :* s)) refl
               (expC lem a) (expC lem m) (negExp b) (negExp m))
        (trans (*-cong refl e) (*-identityʳ _)))

  -- e^s ≤ e^t for s ≤ t
  expW-mono : ∀ {s t} → s ≤S t → expW s ≤ expW t
  expW-mono {s} {t} (mk≤S k bk le) = ≤-trans (≤-reflexive (sym left)) (≤-trans (≤-reflexive (*-comm _ N))
    (≤-trans (*-mono N (expC-mono lem parts)) (≤-reflexive (trans (*-comm N _) right))))
    where
      N = negExp (neg s) * negExp (neg t)
      parts : pos s + neg t ≤ pos t + neg s
      parts = cancel-le {k} bk (≤-trans (≤-reflexive (+-comm k (pos s + neg t)))
        (≤-trans le (≤-reflexive (+-comm (pos t + neg s) k))))
      left : expC lem (pos s + neg t) * N ≈ expW s
      left = widen (pos s) (neg s) (neg t) (exp-inv (neg-fin t))
      right : expC lem (pos t + neg s) * N ≈ expW t
      right = trans (*-cong refl (*-comm (negExp (neg s)) (negExp (neg t))))
        (widen (pos t) (neg t) (neg s) (exp-inv (neg-fin s)))

  -- the partitions Z_f and Z_g when the exponents are close
  module Nearby {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) (ε : Sg) where
    open Exponents h f g ff fg using (Zf; Zg)

    -- Z_f ≤ e^{ε} Z_g
    partition-le : (∀ x → atSg f ff x ≤S atSg g fg x +S ε) → Zf ≤ expW ε * Zg
    partition-le le = ≤-trans (∫ᴹ-monoX h {expWT f} {mulH {X} (constW {X} (expW ε)) (expWT g)} pt)
      (≤-reflexive (cmul h (expW ε) (expWT g)))
      where
        pt : ∀ x → map (expWT f) ⟨$⟩ x ≤ expW ε * (map (expWT g) ⟨$⟩ x)
        pt x = ≤-trans (expW-mono (le x))
          (≤-reflexive (trans (expW-+ (atSg g fg x) ε) (*-comm (expW (atSg g fg x)) (expW ε))))

    -- log Z_f ≤ log Z_g + ε
    logZ-le : (∀ x → atSg f ff x ≤S atSg g fg x +S ε) →
      (pf : PosQ Zf) (bf : BndQ Zf) (pg : PosQ Zg) (bg : BndQ Zg) → logS Zf pf bf ≤S logS Zg pg bg +S ε
    logZ-le le pf bf pg bg = ≤S-trans (logS-mono {Zf} {expW ε * Zg} pf bf pe be (partition-le le))
      (≃⇒≤S (≃-trans (log-mul (expW ε) Zg (expW-pos ε) pg (expW-bnd ε) bg)
        (≃-trans (+S-cong (log-expW ε) (≃-refl {logS Zg pg bg})) (+S-comm ε (logS Zg pg bg)))))
      where
        pe = PosQ-mul {expW ε} {Zg} (expW-pos ε) pg
        be = BndQ-mul {expW ε} {Zg} (expW-bnd ε) bg

  -- |log Z_f − log Z_g| ≤ ε
  logZ-sup : ∀ {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) (ε : Sg) →
    (∀ x → atSg f ff x ≤S atSg g fg x +S ε) → (∀ x → atSg g fg x ≤S atSg f ff x +S ε) →
    let open Exponents h f g ff fg in (pf : PosQ Zf) (bf : BndQ Zf) (pg : PosQ Zg) (bg : BndQ Zg) →
    (logS Zf pf bf ≤S logS Zg pg bg +S ε) × (logS Zg pg bg ≤S logS Zf pf bf +S ε)
  logZ-sup h f g ff fg ε upper lower pf bf pg bg =
    Nearby.logZ-le h f g ff fg ε upper pf bf pg bg , Nearby.logZ-le h g f fg ff ε lower pg bg pf bf

  private
    -- e^{−ε} e^{ε} ≈ 1, so z ≤ e^{ε} w gives e^{−ε} z ≤ w
    unshift : ∀ (ε : Sg) z w → z ≤ expW ε * w → expW (-S ε) * z ≤ w
    unshift ε z w le = ≤-trans (*-mono (expW (-S ε)) le)
      (≤-reflexive (trans (sym (*-assoc (expW (-S ε)) (expW ε) w)) (trans (*-cong unit refl) (*-identityˡ w))))
      where
        unit : expW (-S ε) * expW ε ≈ 1#
        unit = trans (sym (expW-+ (-S ε) ε)) (trans (expW-cong {(-S ε) +S ε} {0S} (+S-inverseˡ ε)) expW-0)

  -- Z_g ∈ (0, ∞) follows from Z_f ∈ (0, ∞)
  partition-pos-bnd : ∀ {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) (ε : Sg) →
    (∀ x → atSg f ff x ≤S atSg g fg x +S ε) → (∀ x → atSg g fg x ≤S atSg f ff x +S ε) →
    let open Exponents h f g ff fg in PosQ Zf → BndQ Zf → PosQ Zg × BndQ Zg
  partition-pos-bnd h f g ff fg ε upper lower pf bf = pos-g , bnd-rat Zg fin-g
    where
      open Exponents h f g ff fg using (Zf; Zg)
      fin-zg : Bnd (expW ε * Zf)
      fin-zg = SubSemiring.Is-* finite {expW ε} {Zf} (rat-bnd (expW ε) (expW-bnd ε)) (rat-bnd Zf bf)
      fin-g : Bnd Zg
      fin-g = proj₁ fin-zg , ≤-trans (Nearby.partition-le h g f fg ff ε lower) (proj₂ fin-zg)
      pos-g : PosQ Zg
      pos-g = let q , 0<q , m = PosQ-mul {expW (-S ε)} {Zf} (expW-pos (-S ε)) pf
              in q , 0<q , ap (unshift ε Zf Zg (Nearby.partition-le h f g ff fg ε upper)) q m

  ----------------------------------------------------------------------------
  -- normalising an exponent: n e^{f} = e^{f − log Z_f}

  module Shift {X : QBS S} (h : Pre (XW X)) (f : SgT X) (ff : FinT f) (n : Cut)
    (hn : ∫ᴹ {X} h (expWT f) * n ≈ 1#) (pz : PosQ (∫ᴹ {X} h (expWT f))) (bz : BndQ (∫ᴹ {X} h (expWT f))) where

    Z : Cut
    Z = ∫ᴹ {X} h (expWT f)

    P : Pre (XW X)
    P = scalePre n (reweightPre {X} (expWT f) h)

    logZ : Sg
    logZ = logS Z pz bz

    shifted : SgT X
    shifted = f +T constT (-S logZ)

    fShifted : FinT shifted
    fShifted = FinT-+T {f = f} {constT (-S logZ)} ff (FinT-constT (-S logZ))

    shifted-at : ∀ x → atSg shifted fShifted x ≃ atSg f ff x +S (-S logZ)
    shifted-at x = ≃-trans (atSg-+ ff (FinT-constT (-S logZ)) x)
      (+S-cong (≃-refl {atSg f ff x}) (atSg-const {X} (-S logZ) x))

    private
      weight : ∀ x → map (expWT shifted) ⟨$⟩ x ≈ n * (map (expWT f) ⟨$⟩ x)
      weight x = trans (expW-cong {atSg shifted fShifted x} {atSg f ff x +S (-S logZ)} (shifted-at x))
        (trans (expW-+ (atSg f ff x) (-S logZ))
          (trans (*-cong refl (expW-neg-logS Z pz bz n hn)) (*-comm (expW (atSg f ff x)) n)))

    normal : _≈ᴹ_ {X} P (reweightPre {X} (expWT shifted) h)
    normal k = trans (∫ᴹ-scale {X} n (reweightPre {X} (expWT f) h) k)
      (trans (*-cong refl (∫ᴹ-reweight {X} (expWT f) h k))
      (trans (sym (cmul h n (mulH {X} (expWT f) k)))
      (trans (∫ᴹ-cong {X} h {mulH {X} (constW {X} n) (mulH {X} (expWT f) k)} {mulH {X} (expWT shifted) k} pt)
      (sym (∫ᴹ-reweight {X} (expWT shifted) h k)))))
      where
        pt : ∀ x → n * ((map (expWT f) ⟨$⟩ x) * (map k ⟨$⟩ x)) ≈ (map (expWT shifted) ⟨$⟩ x) * (map k ⟨$⟩ x)
        pt x = trans (sym (*-assoc n _ _)) (*-cong (sym (weight x)) refl)

    mass : ∫ᴹ {X} P (constW {X} 1#) ≈ 1#
    mass = trans (∫ᴹ-scale {X} n (reweightPre {X} (expWT f) h) (constW {X} 1#))
      (trans (*-cong refl (trans (∫ᴹ-reweight {X} (expWT f) h (constW {X} 1#))
        (∫ᴹ-cong {X} h {mulH {X} (expWT f) (constW {X} 1#)} {expWT f} (λ x → *-identityʳ _))))
      (trans (*-comm n Z) hn))

  ----------------------------------------------------------------------------
  -- the two normalised measures

  module Normalised {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) (nf ng : Cut)
    (hnf : ∫ᴹ {X} h (expWT f) * nf ≈ 1#) (hng : ∫ᴹ {X} h (expWT g) * ng ≈ 1#)
    (pf : PosQ (∫ᴹ {X} h (expWT f))) (bf : BndQ (∫ᴹ {X} h (expWT f)))
    (pg : PosQ (∫ᴹ {X} h (expWT g))) (bg : BndQ (∫ᴹ {X} h (expWT g))) where

    module F = Shift h f ff nf hnf pf bf
    module G = Shift h g fg ng hng pg bg
    module E = Exponents h F.shifted G.shifted F.fShifted G.fShifted
    open F using (P)
    open G using () renaming (P to Q)
    open E using (ratio)

    ratio-density : _≈ᴹ_ {X} (densPre Q ratio) P
    ratio-density k = trans (∫-dens Q ratio k) (trans (G.normal (mulH {X} ratio k))
      (trans (sym (∫-dens E.Pg ratio k)) (trans (E.ratio-density k) (sym (F.normal k)))))

    KLInt-ratio : KLInt Q ratio
    KLInt-ratio = KLInt-fin Q ratio (bnd≈ {X} {∫ᴹ {X} Q (constW {X} 1#)} {1#} G.mass Is-1)

    -- KL(P ‖ Q) ≤ 2ε
    KL-sup-norm : (ε : Sg) → (∀ x → atSg f ff x ≤S atSg g fg x +S ε) → (∀ x → atSg g fg x ≤S atSg f ff x +S ε) →
      (i : KLInt Q ratio) → KL Q ratio i ≤∞ ι∞ (ε +S ε)
    KL-sup-norm ε upper lower i = KL-le-exponent Q E.diff E.fDiff (ε +S ε) bound
      (trans (ratio-density (constW {X} 1#)) F.mass) i
      where
        logs : G.logZ ≤S F.logZ +S ε
        logs = Nearby.logZ-le h g f fg ff ε lower pg bg pf bf

        bound : ∀ x → atSg E.diff E.fDiff x ≤S ε +S ε
        bound x = ≤S-resp (≃-sym value) (ratio-bound b F.logZ ε)
          (+S-mono-≤ (+S-mono-≤ (upper x) logs) (≤S-refl { -S (F.logZ +S b)}))
          where
            a = atSg f ff x
            b = atSg g fg x
            value : atSg E.diff E.fDiff x ≃ (a +S G.logZ) +S (-S (F.logZ +S b))
            value = ≃-trans (E.diff-at x)
              (≃-trans (+S-cong (F.shifted-at x) (-S-cong (G.shifted-at x))) (ratio-split a b F.logZ G.logZ))
