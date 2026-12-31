{-# OPTIONS --safe --without-K #-}

-- Cauchy–Schwarz in [0, ∞], for integrals and for finite sums (`plans/09-bh-weight.md`, item M4).
-- For tests and values in [0, ∞], with no finiteness hypotheses:
--   * `two-le`: 2 a b ≤ a² + b²;
--   * `∫-cs`: (∫ a b dp)² ≤ (∫ a² b dp) (∫ b dp) for any s-finite p;
--   * `sum-cs`: the same for finite sums;
--   * `am-hm`: m² ≤ (Σ aᵢ) (Σ 1/aᵢ) for aᵢ finite and not 0.
-- Route: `two-le` by comparing a and b (`MonusAlg.cut-total`), writing the larger as the smaller plus a difference
-- when the smaller is finite, and a = b = ∞ otherwise.  `∫-cs` applies it under p ⊗ p (`Product.∫-rect`) and halves;
-- the finite form is `Analysis/CauchySchwarzAlg.sum-cs`, and `am-hm` is that at b = 1/a.
module QBS.Continuous.CauchySchwarz where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Algebra.Bundles using (CommutativeSemiring)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.CauchySchwarzAlg using (module CauchySchwarzAlg)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.AlmostFinite using (module AlmostFinite)
open import QBS.Continuous.Reciprocal using (module Reciprocal)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Product using (module Product)

module CauchySchwarz (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-assoc; *-comm; +-comm;
    *-identityʳ; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ; commutativeSemiring) renaming (Carrier to ∣A∣)
  open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring commutativeSemiring)
    using (sum; sum-cong-≋; sum-replicate)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:=_; _:+_; _:*_)
  open Bounded A using (Bnd; nat)
  open Arch (lowerRealsArch (lemOf lem₁)) using (half; half+half)
  open MonusAlg lem₁ using (cut-total)
  open Monus lem₁ using (monus; monus-add)
  open AlmostFinite lem₁ using (≤∞)
  open Reciprocal lem₁ using (recip-mul)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open Product (lemOf lem₁) using (prodPre; ∫-rect)
  open Weights (lemOf lem₁) using (WQ)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
  open QBS
  open Hom
  open SFiniteReweight (lemOf lem₁) using (mulH)

  private
    two-le-fin : ∀ a b → Bnd a → a ≤ b → (a * b) + (a * b) ≤ (a * a) + (b * b)
    two-le-fin a b fa le = ≤-trans (≤-+ʳ {(a * b) + (a * b)} {d * d})
      (≤-reflexive (trans (+-cong (+-cong (*-cong refl e) (*-cong refl e)) refl)
        (trans (sq a d) (+-cong refl (*-cong (sym e) (sym e))))))
      where
        d = monus b a
        e : b ≈ a + d
        e = sym (monus-add b a fa le)
        sq : ∀ x d → (x * (x + d) + x * (x + d)) + d * d ≈ x * x + (x + d) * (x + d)
        sq = solve 2 (λ x d → (x :* (x :+ d) :+ x :* (x :+ d)) :+ d :* d := x :* x :+ (x :+ d) :* (x :+ d)) refl

    two-le-ord : ∀ a b → a ≤ b → (a * b) + (a * b) ≤ (a * a) + (b * b)
    two-le-ord a b le with lem₁ (Bnd a)
    ... | inj₁ fa = two-le-fin a b fa le
    ... | inj₂ na = ≤-reflexive (+-cong (*-cong refl (sym a≈b)) (*-cong a≈b refl))
      where
        a≈b : a ≈ b
        a≈b = ≤-antisym le (≤∞ a na b)

  two-le : ∀ a b → (a * b) + (a * b) ≤ (a * a) + (b * b)
  two-le a b with cut-total a b
  ... | inj₁ le = two-le-ord a b le
  ... | inj₂ le = ≤-trans (≤-reflexive (+-cong (*-comm a b) (*-comm a b)))
    (≤-trans (two-le-ord b a le) (≤-reflexive (+-comm (b * b) (a * a))))

  private
    module Alg = CauchySchwarzAlg (OmegaSemiring.ordered A) half half+half two-le

  sum-cs : ∀ {m} (a b : Fin m → ∣A∣) →
    sum (λ i → a i * b i) * sum (λ i → a i * b i) ≤ sum (λ i → (a i * a i) * b i) * sum b
  sum-cs = Alg.sum-cs

  -- arithmetic–harmonic mean: m² ≤ (Σ aᵢ) (Σ 1/aᵢ)
  am-hm : ∀ {m} (a : Fin m → ∣A∣) → (∀ i → a i ≈ 0# → ⊥) → (∀ i → Bnd (a i)) →
    nat m * nat m ≤ sum a * sum (λ i → recC (a i))
  am-hm {m} a nz fa = ≤-trans (≤-reflexive (*-cong (sym ones) (sym ones)))
    (≤-trans (sum-cs a r) (≤-reflexive (*-cong (sum-cong-≋ aar) refl)))
    where
      r : Fin m → ∣A∣
      r i = recC (a i)
      one : ∀ i → a i * r i ≈ 1#
      one i = recip-mul (a i) (nz i) (fa i)
      ones : sum (λ i → a i * r i) ≈ nat m
      ones = trans (sum-cong-≋ one) (sum-replicate m)
      aar : ∀ i → (a i * a i) * r i ≈ a i
      aar i = trans (*-assoc (a i) (a i) (r i)) (trans (*-cong refl (one i)) (*-identityʳ (a i)))

  module _ {X : QBS S} (p : C.Pre (XW X)) where

    private
      XX = _×Q_ S X X
      pp = prodPre {X} {X} p p
      -- (x , y) ↦ g x · h y
      rect : Hom S X WQ → Hom S X WQ → Hom S XX WQ
      rect g h = mulH {XX} (_∘H_ S g (fstQ S)) (_∘H_ S h (sndQ S))

      -- under p ⊗ p, the termwise inequality integrates
      ∫-two : ∀ (a b : Hom S X WQ) → let cc = rect (mulH {X} a b) (mulH {X} a b) ; sb = mulH {X} (mulH {X} a a) b in
        ∫ᴹ {XX} pp (addX cc cc) ≤ ∫ᴹ {XX} pp (addX (rect sb b) (rect b sb))
      ∫-two a b = ∫ᴹ-monoX pp {addX cc cc} {addX (rect sb b) (rect b sb)}
        (λ (x , y) → Alg.term (map a ⟨$⟩ x) (map a ⟨$⟩ y) (map b ⟨$⟩ x) (map b ⟨$⟩ y))
        where
          cc = rect (mulH {X} a b) (mulH {X} a b)
          sb = mulH {X} (mulH {X} a a) b

    ∫-cs : ∀ (a b : Hom S X WQ) →
      ∫ᴹ {X} p (mulH {X} a b) * ∫ᴹ {X} p (mulH {X} a b) ≤ ∫ᴹ {X} p (mulH {X} (mulH {X} a a) b) * ∫ᴹ {X} p b
    ∫-cs a b = Alg.half-cancel (≤-trans (≤-reflexive (trans (+-cong II II) (sym (∫ᴹ-addX {XX} pp cc cc))))
      (≤-trans (∫-two a b) (≤-reflexive (trans (∫ᴹ-addX {XX} pp (rect sb b) (rect b sb))
        (+-cong (∫-rect {X} {X} p p sb b) (trans (∫-rect {X} {X} p p b sb) (*-comm _ _)))))))
      where
        ab = mulH {X} a b
        sb = mulH {X} (mulH {X} a a) b
        cc = rect ab ab
        II : ∫ᴹ {X} p ab * ∫ᴹ {X} p ab ≈ ∫ᴹ {XX} pp cc
        II = sym (∫-rect {X} {X} p p ab ab)
