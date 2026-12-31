{-# OPTIONS --safe --without-K #-}

-- Symmetric integrands against exchangeable laws (`plans/09-bh-weight.md`, item M2).
-- For an exchangeable law p on Xⁿ⁺¹ (`Exchangeable.Exch`), e.g. any product law, and a test h invariant under the
-- adjacent transpositions (`SymT`):
--   * `∫-sym-coord`: ∫ f(yᵢ) h dp = ∫ f(y₀) h dp for every i;
--   * `∫-sym-sum`: ∫ (Σᵢ f(yᵢ)) h dp = (n + 1) ∫ f(y₀) h dp;
--   * `Int-sym`, `Ex-sym`: the same for a signed f (`wT f i = f(yᵢ) h`);
--   * `∫-iid-coord`: the case p = μ^{⊗(n+1)}.
-- Route: exchangeability at k moves coordinate k to k + 1 (`Exchangeable.proj-swap`); then induction on i
-- (`Data.Fin.Induction.<-weakInduction`).
module QBS.Continuous.SymmetricInt where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Fin.Base using (Fin; zero; suc; inject₁)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
open import Data.Fin.Induction using (<-weakInduction)
open import Algebra.Bundles using (CommutativeSemiring)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Exchangeable using (module Exchangeable)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.FinSum using (module FinSum)

module SymmetricInt (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; zeroˡ; *-identityˡ; distribʳ;
    commutativeSemiring) renaming (Carrier to ∣A∣)
  open import Algebra.Properties.Semiring.Sum (CommutativeSemiring.semiring commutativeSemiring)
    using (sum; sum-cong-≋; *-distribʳ-sum)
  open Bounded A using (_≃_; nat; mk≃; finite)
  open import QBS.Analysis.Signed using (SubSemiring)
  open SubSemiring finite using (Is-0)
  open Weights (lemOf lem₁) using (WQ)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open FinProd lem₁ using (ΠQ; projQ; prodⁿ)
  open Exchangeable lem₁ using (swapQ; Exch; proj-swap; prodⁿ-exch)
  open SignedTest lem₁ using (SgT; posT; negT; _∘T_)
  open SignedExpect lem₁ using (Int; Ex; bnd≈)
  open FinSum lem₁ using (sumH; sumH-pt; ∫-sumH)
  open QBS
  open Hom

  private
    sum-const : ∀ m (c : ∣A∣) → sum {m} (λ _ → c) ≈ nat m * c
    sum-const zero c = sym (zeroˡ c)
    sum-const (suc m) c = trans (+-cong (sym (*-identityˡ c)) (sum-const m c)) (sym (distribʳ c 1# (nat m)))

  module _ {X : QBS S} (n : ℕ) where
    private
      Xⁿ = ΠQ (suc n) (λ _ → X)

    -- h is invariant under the adjacent transpositions
    SymT : Hom S Xⁿ WQ → Set₁
    SymT h = ∀ k y → map h ⟨$⟩ (map (swapQ n k) ⟨$⟩ y) ≈ map h ⟨$⟩ y

    -- y ↦ f(yᵢ)
    coord : Hom S X WQ → Fin (suc n) → Hom S Xⁿ WQ
    coord f i = _∘H_ S f (projQ (suc n) (λ _ → X) i)

    module _ (p : C.Pre (XW Xⁿ)) (ex : Exch n p) (h : Hom S Xⁿ WQ) (sy : SymT h) where

      -- adjacent coordinates
      ∫-step : ∀ (f : Hom S X WQ) k →
        ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (coord f (inject₁ k)) h) ≈ ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (coord f (suc k)) h)
      ∫-step f k = trans (sym (ex k H)) (trans (∫ᴹ-map {Xⁿ} {Xⁿ} (swapQ n k) p H)
        (∫ᴹ-cong {Xⁿ} p {_∘H_ S H (swapQ n k)} {mulH {Xⁿ} (coord f (suc k)) h}
          (λ y → *-cong (Func.cong (map f) (proj-swap n k y)) (sy k y))))
        where H = mulH {Xⁿ} (coord f (inject₁ k)) h

      ∫-sym-coord : ∀ (f : Hom S X WQ) i → ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (coord f i) h) ≈ ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (coord f zero) h)
      ∫-sym-coord f = <-weakInduction (λ i → ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (coord f i) h) ≈ c₀) refl
        (λ k ih → trans (sym (∫-step f k)) ih)
        where c₀ = ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (coord f zero) h)

      ∫-sym-sum : ∀ (f : Hom S X WQ) →
        ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (sumH (suc n) (coord f)) h) ≈ nat (suc n) * ∫ᴹ {Xⁿ} p (mulH {Xⁿ} (coord f zero) h)
      ∫-sym-sum f = trans (∫ᴹ-cong {Xⁿ} p {mulH {Xⁿ} (sumH (suc n) (coord f)) h} {sumH (suc n) terms} pt)
        (trans (∫-sumH p (suc n) terms) (trans (sum-cong-≋ (∫-sym-coord f)) (sum-const (suc n) _)))
        where
          terms : Fin (suc n) → Hom S Xⁿ WQ
          terms i = mulH {Xⁿ} (coord f i) h
          pt : ∀ y → map (mulH {Xⁿ} (sumH (suc n) (coord f)) h) ⟨$⟩ y ≈ map (sumH (suc n) terms) ⟨$⟩ y
          pt y = trans (*-cong (sumH-pt (suc n) (coord f) y) refl)
            (trans (*-distribʳ-sum (map h ⟨$⟩ y) (λ i → map (coord f i) ⟨$⟩ y)) (sym (sumH-pt (suc n) terms y)))

      -- h · f(yᵢ), for a signed f
      wT : SgT X → Fin (suc n) → SgT Xⁿ
      wT f i = mulH {Xⁿ} (coord (posT f) i) h , mulH {Xⁿ} (coord (negT f) i) h

      Int-sym : ∀ f i → Int {Xⁿ} p (wT f zero) → Int {Xⁿ} p (wT f i)
      Int-sym f i (j⁺ , j⁻) = bnd≈ {Xⁿ} (∫-sym-coord (posT f) i) j⁺ , bnd≈ {Xⁿ} (∫-sym-coord (negT f) i) j⁻

      Ex-sym : ∀ f i (j : Int {Xⁿ} p (wT f i)) (j₀ : Int {Xⁿ} p (wT f zero)) → Ex {Xⁿ} p (wT f i) j ≃ Ex {Xⁿ} p (wT f zero) j₀
      Ex-sym f i j j₀ = mk≃ 0# Is-0 (+-cong (+-cong (∫-sym-coord (posT f) i) (sym (∫-sym-coord (negT f) i))) refl)

    ∫-iid-coord : ∀ (μ : C.Pre (XW X)) (h : Hom S Xⁿ WQ) → SymT h → ∀ (f : Hom S X WQ) i →
      ∫ᴹ {Xⁿ} (prodⁿ (suc n) (λ _ → X) (λ _ → μ)) (mulH {Xⁿ} (coord f i) h)
        ≈ ∫ᴹ {Xⁿ} (prodⁿ (suc n) (λ _ → X) (λ _ → μ)) (mulH {Xⁿ} (coord f zero) h)
    ∫-iid-coord μ h sy = ∫-sym-coord (prodⁿ (suc n) (λ _ → X) (λ _ → μ)) (prodⁿ-exch {X} n μ) h sy
