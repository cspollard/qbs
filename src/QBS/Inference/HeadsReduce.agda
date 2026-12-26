{-# OPTIONS --safe --without-K #-}

-- The two ways of removing a nuisance, and the discrete neighbourhoods (plan 07, "What the head learns").  The statements are
-- types of `HeadsStatements`:
--   * `integral-sublinear`: the integral against an s-finite measure is `Sublinear`;
--   * `sup-sublinear`: the supremum exists (`supE`), is sublinear, and has an atom everywhere;
--   * `discrete-continuous`: every likelihood is `ContinuousAt` every point for the `Discrete` neighbourhoods;
--   * `discrete-peak`: a value s reached only at ψ, above every other r, is a `Peak` when E has an atom at ψ.
-- Route: additivity of the integral (`FatouAux.∫ᴹ-addX`) and `Product.cmul`; `NuisanceProfile.sup-isSup` and `sup-mul`; in
-- `discrete-peak` the set reached is the indicator of {ℓ(θ, ·) ≥ s} (`Intervals.indH`).
module QBS.Inference.HeadsReduce where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_) renaming (_≤_ to _≤ℚ_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; ⊕-mono; ⊗-mono; ⊑-refl)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (dense; <-irrefl; <-trans; <-≤; ≃-refl)
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Intervals using (module Intervals)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Inference.HeadsPeakAlg using (rat⊑)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceProfile using (module NuisanceProfile)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open Cut
open _⊑_

module HeadsReduce (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using (_≈_; _≤_; _+_; _*_; 1#; refl; sym; trans; *-cong; *-identityˡ; *-identityʳ; ≤-trans; ≤-reflexive)
  open Weights lem using (WQ; constW)
  open SignedLog lem₁ using (PosQ; PosQ-one)
  open Intervals lem using (Ge; Ge-resp; ge-borel; indH; tv; tv-in; tv-out)
  open SFinite lem using (XW; ∫ᴹ; ∫ᴹ-cong)
  open SFiniteReweight lem using (mulH)
  open Product lem using (cmul)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open Nuisance lem₁ using (∫ᴹ-≤)
  open NuisanceProfile lem₁ using (supC; sup-isSup; sup-mul)
  open NuisanceStatements lem₁
  open HeadsStatements lem₁
  open Hom

  integral-sublinear : IntegralSublinear
  integral-sublinear {X} p =
    (λ f g h le → ≤-trans (∫ᴹ-≤ {X} p h (addX f g) le) (≤-reflexive (∫ᴹ-addX {X} p f g))) ,
    (λ c f h e → trans (∫ᴹ-cong {X} p {h} {mulH {X} (constW {X} c) f} e) (cmul {X} p c f))

  ----------------------------------------------------------------------------
  -- the supremum

  supE : ∀ {X : QBS S} → Hom S X WQ → Cut
  supE f = supC (map f ⟨$⟩_)

  supE-isSup : ∀ {X : QBS S} → IsSupremum {X} supE
  supE-isSup f = sup-isSup (map f ⟨$⟩_)

  private
    module Sup {X : QBS S} (E : Hom S X WQ → Cut) (isSup : IsSupremum {X} E) where
      upper : ∀ f x → map f ⟨$⟩ x ≤ E f
      upper f = proj₁ (isSup f)

      sub-add : ∀ f g h → (∀ x → map h ⟨$⟩ x ≤ (map f ⟨$⟩ x) + (map g ⟨$⟩ x)) → E h ≤ (E f + E g)
      sub-add f g h le = proj₂ (isSup h) (E f + E g) (λ x → ≤-trans (le x) (⊕-mono (upper f x) (upper g x)))

      scale : ∀ c f h → (∀ x → map h ⟨$⟩ x ≈ c * (map f ⟨$⟩ x)) → E h ≈ c * E f
      scale c f h e = OmegaSemiring.≤-antisym A
        (proj₂ (isSup h) (c * E f) (λ x → ≤-trans (≤-reflexive (e x)) (⊗-mono (⊑-refl {c}) (upper f x))))
        (sup-mul (map f ⟨$⟩_) (isSup f) c (E h) (λ x → ≤-trans (≤-reflexive (sym (e x))) (upper h x)))

      atom : ∀ x → Atom {X} E x
      atom x = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ _)) (upper U x)

  sup-sublinear : SupSublinear
  sup-sublinear {X} = (supE , supE-isSup) , λ E isSup →
    (Sup.sub-add E isSup , Sup.scale E isSup) , Sup.atom E isSup

  ----------------------------------------------------------------------------
  -- the discrete neighbourhoods

  private
    geH : ℚᵘ → Hom S WQ WQ
    geH q = indH (λ x → Ge (ratC q) x) (λ {x} {y} e → Ge-resp {ratC q} {x} {y} e) (λ m → ge-borel (ratC q) m)

    tv-≤1 : ∀ P → P ⊎ (P → ⊥) → tv P ≤ 1#
    tv-≤1 P (inj₁ p) = ≤-reflexive (tv-in p)
    tv-≤1 P (inj₂ n) = ≤-trans (≤-reflexive (tv-out n)) (OmegaSemiring.0-least A)

    tv-pos : ∀ P → P ⊎ (P → ⊥) → PosQ (tv P) → P
    tv-pos P (inj₁ p) _ = p
    tv-pos P (inj₂ n) (r , 0<r , mr) = ⊥-elim (<-irrefl ≃-refl (ℚP.<-trans 0<r (ap (≤-reflexive (tv-out n)) r mr)))

  module _ {Θ Ψ : QBS S} where
    private
      ΘΨ = _×Q_ S Θ Ψ
      _≈Ψ_ = Setoid._≈_ (QBS.Carrier Ψ)

      resp : ∀ (ℓ : Lik {Θ} {Ψ}) θ {x y} → x ≈Ψ y → map ℓ ⟨$⟩ (θ , x) ≈ map ℓ ⟨$⟩ (θ , y)
      resp ℓ θ e = Func.cong (map ℓ) (Setoid.refl (QBS.Carrier Θ) , e)

    discrete-continuous : DiscreteContinuous {Θ} {Ψ}
    discrete-continuous ℓ (θ , ψ) a b₀ b ma nb b₀<b = V , (here , V-resp) , λ ψ′ h → h
      where
        V : Pt Ψ → Set
        V x = mem (map ℓ ⟨$⟩ (θ , x)) a × (mem (map ℓ ⟨$⟩ (θ , x)) b → ⊥)
        here : V ψ
        here = ma , λ mb → nb (down (map ℓ ⟨$⟩ (θ , ψ)) (<-≤ b₀<b) mb)
        V-resp : ∀ {x y} → x ≈Ψ y → V x → V y
        V-resp e (h , n) = ap (proj₁ (resp ℓ θ e)) a h , λ mb → n (ap (proj₂ (resp ℓ θ e)) b mb)

    discrete-peak : DiscretePeak {Θ} {Ψ}
    discrete-peak E ℓ θ ψ r s sub (c , (t , 0<t , mt) , atom) 0≤r r<s ms only V (here , V-resp) =
      found (dense r<s)
      where
        v = at {Θ} {Ψ} ℓ θ
        P : Pt Ψ → Set
        P x = Ge (ratC s) (map v ⟨$⟩ x)
        U : Hom S Ψ WQ
        U = _∘H_ S (geH s) v
        U-at-ψ : map U ⟨$⟩ ψ ≈ 1#
        U-at-ψ = tv-in {P ψ} (ap (rat⊑ {map v ⟨$⟩ ψ} ms))
        charged : PosQ (E θ U)
        charged = t , 0<t , ap (≤-trans (≤-reflexive (sym (trans (*-cong refl U-at-ψ) (*-identityʳ c)))) (atom U)) t mt
        found : Σ ℚᵘ (λ s′ → r < s′ × s′ < s) → Σ ℚᵘ (λ r′ → Σ ℚᵘ (λ s′ → 0ℚᵘ ≤ℚ r′ × r′ < s′ ×
          (∀ x → mem (map ℓ ⟨$⟩ (θ , x)) r′ → V x) × Reaches {Θ} {Ψ} (E θ) v s′))
        found (s′ , r<s′ , s′<s) = r , s′ , 0≤r , r<s′ , (λ x m → V-resp (only x m) here)
          , U , (λ x → tv-≤1 (P x) (lem _)) , (λ x p → tv-pos (P x) (lem _) p s′ (inj₁ s′<s)) , charged
