{-# OPTIONS --safe --without-K #-}

-- The law of total variance for a probability kernel (`plans/09-bh-weight.md`, item M5).
-- For a prior π on Θ, a probability kernel K : Θ ⇒ Prob Y, the mixture `mix π K` and a signed f on Y with f and f²
-- integrable under the mixture:
--   * `∫-mix`: ∫ h d(mix) = ∫ (∫ h d(K θ)) dπ (`condI h`);
--   * `condMean f`, `condVar f`: signed tests on Θ, θ ↦ E[f | θ] and Var[f | θ], set to 0 where the conditional second
--     moment is infinite (a π-null set, so no finiteness hypothesis on the kernel is needed);
--   * `total-var`: Var_mix f ≃ E_π[condVar f] + Var_π (condMean f);
--   * `condMean-at`, `condVar-at`: at θ with f, f² integrable under K θ they are the mean and variance of K θ.
-- Route: `∫-mix` from `SFiniteIncl.ι-mult` and `ι-nat`.  The truncation changes no π-integral (`AlmostFinite.∫-ae-fin`);
-- the square of the conditional mean is at most the conditional second moment (`CauchySchwarz.∫-cs`), hence
-- integrable; then the tower property for f and f² and a ring identity in the signed values.
module QBS.Continuous.TotalVar where

open import Function.Bundles using (_⟨$⟩_)
open import Algebra.Bundles using (CommutativeRing)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Measure using (module Integration)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Monad
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedVar using (module SignedVar)
open import QBS.Continuous.AlmostFinite using (module AlmostFinite)
open import QBS.Continuous.ProdBridge using (module ProdBridge)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.CauchySchwarz using (module CauchySchwarz)

module TotalVar (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open Integration A using (probClass)
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-identityˡ;
    *-identityʳ; +-mono; *-mono; ≤-refl; ≤-trans; ≤-reflexive) renaming (Carrier to ∣A∣)
  open Bounded A using (Bnd; Sg; _≃_; _+S_; -S_; _*S_; mk≃; finite; signedRing; ≃-refl; ≃-sym; ≃-trans; +S-cong; -S-cong;
    *S-cong)
  open Sg
  open CommutativeRing signedRing using () renaming (+-assoc to +S-assoc; -‿inverseˡ to -S-inverseˡ;
    +-identityˡ to +S-identityˡ)
  open import QBS.Analysis.Signed using (SubSemiring)
  open SubSemiring finite using (Is-0)
  open Weights (lemOf lem₁) using (WQ)
  private module SF = SFinite (lemOf lem₁)
  open SF using (XW; ∫ᴹ; ∫ᶠ; ∫ᴹ-join; ∫ᴹ-map; ∫ᴹ-cong)
  open SFiniteIncl (lemOf lem₁) using (ιPre; ιH; ι-nat; ι-mult)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open Weights (lemOf lem₁) using (constW)
  open ProdBridge lem₁ using (ι-mass)
  open FatouAux lem₁ using (∫ᴹ-addX)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open CauchySchwarz lem₁ using (two-le; ∫-cs)
  open Continuous A (lemOf lem₁) probClass using (Pre; TQ; mapPre; joinPre)
  open SignedTest lem₁ using (SgT; posT; negT; at⁺; at⁻; _+T_; -T_; _*T_)
  open SignedExpect lem₁ using (Int; Ex; Ex-+; Ex-neg; Int-+; Int-neg; bnd≈; bnd≤)
  open SignedVar lem₁ using (Int₂; Var)
  open AlmostFinite lem₁ using (finW; finW-fin; finW-le; ∫-ae-fin)
  open QBS
  open Hom

  private
    -- (a − b) + (b − c) = a − c
    telescope : ∀ a b c → (a +S -S b) +S (b +S -S c) ≃ a +S -S c
    telescope a b c = ≃-trans (+S-assoc a (-S b) (b +S -S c))
      (+S-cong ≃-refl (≃-trans (≃-sym (+S-assoc (-S b) b (-S c)))
        (≃-trans (+S-cong (-S-inverseˡ b) ≃-refl) (+S-identityˡ (-S c)))))

    *-mono-both : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
    *-mono-both {a} {b} {c} {d} ab cd = ≤-trans (*-mono a cd)
      (≤-trans (≤-reflexive (*-comm a d)) (≤-trans (*-mono d ab) (≤-reflexive (*-comm d b))))

    -- the cross-added identity behind `condVar-at`, over plain values
    cv-alg : ∀ {s⁺ s⁻ g⁺ g⁻ c⁺ c⁻ m⁺ m⁻ : ∣A∣} → g⁺ ≈ s⁺ → g⁻ ≈ s⁻ → c⁺ ≈ m⁺ → c⁻ ≈ m⁻ →
      (s⁺ + (m⁺ * m⁻ + m⁻ * m⁺)) + (g⁻ + (c⁺ * c⁺ + c⁻ * c⁻)) ≈ (g⁺ + (c⁺ * c⁻ + c⁻ * c⁺)) + (s⁻ + (m⁺ * m⁺ + m⁻ * m⁻))
    cv-alg gp gn cp cn = +-cong (+-cong (sym gp) (+-cong (*-cong (sym cp) (sym cn)) (*-cong (sym cn) (sym cp))))
      (+-cong gn (+-cong (*-cong cp cp) (*-cong cn cn)))

  module _ {Θ Y : QBS S} (π : Pre Θ) (K : Hom S Θ (TQ Y)) where

    -- the law of y when θ ∼ π and y ∼ K θ
    mix : Pre Y
    mix = joinPre {Y} (mapPre {Θ} {TQ Y} K π)

    -- θ ↦ ∫ h d(K θ)
    condI : Hom S Y WQ → Hom S Θ WQ
    condI h = _∘H_ S (∫ᶠ {Y} h) (_∘H_ S (ιH Y) K)

    ∫-mix : ∀ (h : Hom S Y WQ) → ∫ᴹ {Y} (ιPre {Y} mix) h ≈ ∫ᴹ {Θ} (ιPre {Θ} π) (condI h)
    ∫-mix h = trans (ι-mult (mapPre {Θ} {TQ Y} K π) h)
      (trans (∫ᴹ-join {Y} (ιPre {SF.TQ Y} (mapPre {TQ Y} {SF.TQ Y} (ιH Y) q)) h)
        (trans (ι-nat {TQ Y} {SF.TQ Y} (ιH Y) q (∫ᶠ {Y} h))
          (trans (∫ᴹ-map {TQ Y} {SF.TQ Y} (ιH Y) (ιPre {TQ Y} q) (∫ᶠ {Y} h))
            (trans (ι-nat {Θ} {TQ Y} K π back) (∫ᴹ-map {Θ} {TQ Y} K (ιPre {Θ} π) back)))))
      where
        q : Pre (TQ Y)
        q = mapPre {Θ} {TQ Y} K π
        back : Hom S (TQ Y) WQ
        back = _∘H_ S (∫ᶠ {Y} h) (ιH Y)

    module _ (f : SgT Y) where

      -- 1 where the conditional second moment is finite
      good : Hom S Θ WQ
      good = _∘H_ S finW (condI (posT (f *T f)))

      -- θ ↦ E[g | θ], set to 0 where the conditional second moment of f is infinite
      condE : SgT Y → SgT Θ
      condE g = mulH {Θ} good (condI (posT g)) , mulH {Θ} good (condI (negT g))

      condMean condVar : SgT Θ
      condMean = condE f
      condVar = condE (f *T f) +T (-T (condMean *T condMean))

      private
        sqm : SgT Θ
        sqm = condMean *T condMean

        m2 : Hom S Θ WQ
        m2 = condI (posT (f *T f))

        good-le : ∀ θ a → (map good ⟨$⟩ θ) * a ≤ a
        good-le θ a = ≤-trans (≤-reflexive (*-comm _ a)) (≤-trans (*-mono a (finW-le (map m2 ⟨$⟩ θ)))
          (≤-reflexive (*-identityʳ a)))

        -- the square of the conditional mean is at most the conditional second moment
        sq-le : ∀ θ a → ∫ᴹ {Y} (ιPre {Y} (map K ⟨$⟩ θ)) a * ∫ᴹ {Y} (ιPre {Y} (map K ⟨$⟩ θ)) a
          ≤ ∫ᴹ {Y} (ιPre {Y} (map K ⟨$⟩ θ)) (mulH {Y} a a)
        sq-le θ a = ≤-trans (≤-reflexive (*-cong e e)) (≤-trans (∫-cs {Y} p a one)
          (≤-reflexive (trans (*-cong (∫ᴹ-cong {Y} p {mulH {Y} (mulH {Y} a a) one} {mulH {Y} a a} (λ y → *-identityʳ _))
            (ι-mass (map K ⟨$⟩ θ))) (*-identityʳ _))))
          where
            p = ιPre {Y} (map K ⟨$⟩ θ)
            one : Hom S Y WQ
            one = constW {Y} 1#
            e : ∫ᴹ {Y} p a ≈ ∫ᴹ {Y} p (mulH {Y} a one)
            e = ∫ᴹ-cong {Y} p {a} {mulH {Y} a one} (λ y → sym (*-identityʳ _))

        mean-sq-le : ∀ θ → at⁺ sqm θ ≤ map m2 ⟨$⟩ θ
        mean-sq-le θ = ≤-trans (+-mono (*-mono-both (good-le θ _) (good-le θ _)) (*-mono-both (good-le θ _) (good-le θ _)))
          (≤-trans (+-mono (sq-le θ (posT f)) (sq-le θ (negT f)))
            (≤-reflexive (sym (∫ᴹ-addX {Y} (ιPre {Y} (map K ⟨$⟩ θ)) (mulH {Y} (posT f) (posT f)) (mulH {Y} (negT f) (negT f))))))

        sqm-neg-le : ∀ θ → at⁻ sqm θ ≤ at⁺ sqm θ
        sqm-neg-le θ = ≤-trans (+-mono ≤-refl (≤-reflexive (*-comm _ _))) (two-le (at⁺ condMean θ) (at⁻ condMean θ))

      -- the truncation changes no integral
      good-drop : Bnd (∫ᴹ {Θ} (ιPre {Θ} π) (condI (posT (f *T f)))) →
        ∀ h → ∫ᴹ {Θ} (ιPre {Θ} π) (mulH {Θ} good h) ≈ ∫ᴹ {Θ} (ιPre {Θ} π) h
      good-drop b h = ∫-ae-fin {Θ} (ιPre {Θ} π) m2 (mulH {Θ} good h) h b
        (λ θ fin → trans (*-cong (finW-fin (map m2 ⟨$⟩ θ) fin) refl) (*-identityˡ _))

      module _ (i : Int₂ {Y} mix f) where

        private
          bm2 : Bnd (∫ᴹ {Θ} (ιPre {Θ} π) m2)
          bm2 = bnd≈ {Θ} (sym (∫-mix (posT (f *T f)))) (proj₁ (proj₂ i))

          part : ∀ h → ∫ᴹ {Θ} (ιPre {Θ} π) (mulH {Θ} good (condI h)) ≈ ∫ᴹ {Y} (ιPre {Y} mix) h
          part h = trans (good-drop bm2 (condI h)) (sym (∫-mix h))

          Int-condE : ∀ g → Int {Y} (ιPre {Y} mix) g → Int {Θ} (ιPre {Θ} π) (condE g)
          Int-condE g (j⁺ , j⁻) = bnd≈ {Θ} (part (posT g)) j⁺ , bnd≈ {Θ} (part (negT g)) j⁻

          -- the tower property
          Ex-condE : ∀ g (j : Int {Y} (ιPre {Y} mix) g) (k : Int {Θ} (ιPre {Θ} π) (condE g)) →
            Ex {Θ} (ιPre {Θ} π) (condE g) k ≃ Ex {Y} (ιPre {Y} mix) g j
          Ex-condE g j k = mk≃ 0# Is-0 (+-cong (+-cong (part (posT g)) (sym (part (negT g)))) refl)

          Int-sqm : Int {Θ} (ιPre {Θ} π) sqm
          Int-sqm = bnd≤ {Θ} (∫ᴹ-monoX (ιPre {Θ} π) {posT sqm} {m2} mean-sq-le) bm2 ,
            bnd≤ {Θ} (∫ᴹ-monoX (ιPre {Θ} π) {negT sqm} {m2} (λ θ → ≤-trans (sqm-neg-le θ) (mean-sq-le θ))) bm2

        Int₂-mean : Int₂ {Θ} π condMean
        Int₂-mean = Int-condE f (proj₁ i) , Int-sqm

        Int-condVar : Int {Θ} (ιPre {Θ} π) condVar
        Int-condVar = Int-+ {Θ} (ιPre {Θ} π) (Int-condE (f *T f) (proj₂ i)) (Int-neg {Θ} (ιPre {Θ} π) Int-sqm)

        private
          Ex-condVar : Ex {Θ} (ιPre {Θ} π) condVar Int-condVar
            ≃ Ex {Y} (ιPre {Y} mix) (f *T f) (proj₂ i) +S -S (Ex {Θ} (ιPre {Θ} π) sqm Int-sqm)
          Ex-condVar = ≃-trans (Ex-+ {Θ} (ιPre {Θ} π) (condE (f *T f)) (-T sqm) i₁ (Int-neg {Θ} (ιPre {Θ} π) Int-sqm))
            (+S-cong (Ex-condE (f *T f) (proj₂ i) i₁) (Ex-neg {Θ} (ιPre {Θ} π) sqm Int-sqm))
            where i₁ = Int-condE (f *T f) (proj₂ i)

        total-var : Var {Y} mix f i
          ≃ Ex {Θ} (ιPre {Θ} π) condVar Int-condVar +S Var {Θ} π condMean Int₂-mean
        total-var = ≃-sym (≃-trans (+S-cong Ex-condVar (+S-cong ≃-refl (-S-cong (*S-cong mean mean))))
          (telescope _ _ _))
          where mean = Ex-condE f (proj₁ i) (proj₁ Int₂-mean)

      -- where the conditional moments are finite, `condMean` and `condVar` are the mean and variance of K θ
      module _ (θ : ∣ Θ ∣) (j : Int₂ {Y} (map K ⟨$⟩ θ) f) where

        private
          good1 : ∀ (h : Hom S Θ WQ) → (map good ⟨$⟩ θ) * (map h ⟨$⟩ θ) ≈ map h ⟨$⟩ θ
          good1 h = trans (*-cong (finW-fin (map m2 ⟨$⟩ θ) (proj₁ (proj₂ j))) refl) (*-identityˡ _)

        condMean-at : (at⁺ condMean θ ≈ ∫ᴹ {Y} (ιPre {Y} (map K ⟨$⟩ θ)) (posT f)) ×
                      (at⁻ condMean θ ≈ ∫ᴹ {Y} (ιPre {Y} (map K ⟨$⟩ θ)) (negT f))
        condMean-at = good1 (condI (posT f)) , good1 (condI (negT f))

        private
          s1 : Hom S Y WQ → ∣A∣
          s1 h = ∫ᴹ {Y} (ιPre {Y} (map K ⟨$⟩ θ)) h
          ff : SgT Y
          ff = _*T_ {Y} f f
          good2 : ∀ (h : Hom S Y WQ) → (map good ⟨$⟩ θ) * (map (condI h) ⟨$⟩ θ) ≈ s1 h
          good2 h = good1 (condI h)

        condVar-at : pos (Var {Y} (map K ⟨$⟩ θ) f j) + at⁻ condVar θ ≈ at⁺ condVar θ + neg (Var {Y} (map K ⟨$⟩ θ) f j)
        condVar-at = cv-alg {s1 (posT ff)} {s1 (negT ff)} {(map good ⟨$⟩ θ) * (map (condI (posT ff)) ⟨$⟩ θ)}
          {(map good ⟨$⟩ θ) * (map (condI (negT ff)) ⟨$⟩ θ)} {at⁺ condMean θ} {at⁻ condMean θ} {s1 (posT f)} {s1 (negT f)}
          (good2 (posT ff)) (good2 (negT ff)) (proj₁ condMean-at) (proj₂ condMean-at)
