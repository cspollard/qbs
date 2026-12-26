{-# OPTIONS --safe --without-K #-}

-- A nuisance parameter: when `Charged` holds, and a counterexample to the converse of `MarginalProfile` (plan 07,
-- "Nuisance parameters").
--   * `dominated-charged`: `Charged ρ ℓ` holds if every value ℓ(θ, ψ) is below ℓ(θ, ψ₁) at a point ψ₁ that ρ(θ) dominates,
--     c U(ψ₁) ≤ ∫ U dρ(θ) with c positive;  `atom-charged`: in particular if ρ(θ) has an atom at every ψ;
--   * `converse-fails` (`ConverseExample`): on Θ = Ψ = [0, ∞], with ρ(θ) = δ₀ + δ₁, ℓ = 1 and ℓ′ = [ψ < 1] + [1 ≤ ψ] [1 ≤ θ],
--     ρ is finite and charges both, bounded likelihoods, and both profiles are constant, but the ratios of marginal
--     likelihoods differ: the marginal likelihood of ℓ is 2 everywhere, that of ℓ′ is 1 at θ = 0 and 2 at θ = 1.
-- Route: the set where ℓ(θ, ·) passes q′ > q is the indicator of a Borel predicate (`Intervals.indH`, `ge-borel`), 1 at ψ₁,
-- so its mass is at least c.  In the example everything depends on θ and ψ through the indicator [1 ≤ ·], so every ψ
-- behaves as one of the atoms 0, 1; integrals against δ₀ + δ₁ are `PosteriorContrast.∫-pairPrior`.
module QBS.Inference.NuisanceExample where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer.Base using (+<+)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; ½; _<_; *<*)
import Data.Rational.Unnormalised.Properties as ℚP
open import Function.Bundles using (Func; _⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; module _⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Borel.Core using (compl)
open import QBS.Analysis.RationalLemmas using (<-irrefl; ≃-refl; 0<½; 0<1)
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Intervals using (module Intervals)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

module NuisanceExample (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using ( _≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; +-identityʳ; +-identityˡ; *-comm; *-assoc
          ; *-identityˡ; *-identityʳ; zeroˡ; ≤-trans; ≤-reflexive; ≤-refl; ≤-antisym; 0-least; ≤-+ʳ )
  open Weights lem using (WQ; constW)
  open Bounded A using (Bnd; finite)
  open SubSemiring finite using (Is-1; Is-+)
  open Meas lem using (Meas-⊕)
  open Intervals lem using (Ge; Ge-resp; ge-borel; indH; tv; tv-in; tv-out)
  open SignedLog lem₁ using (PosQ)
  open SFinite lem using (TQ; ∫ᴹ)
  open SFiniteStrong lem using (fixH)
  open SFiniteReweight lem using (mulH)
  open SFiniteNorm lem using (massP; zero≉one)
  open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior; sum-inverse)
  open Nuisance lem₁ using (marg-at)
  open NuisanceStatements lem₁
  open Cut
  open Hom

  -- the set where a weight passes the rational q
  private
    geH : ℚᵘ → Hom S WQ WQ
    geH q = indH (λ x → Ge (ratC q) x) (λ {x} {y} e → Ge-resp {ratC q} {x} {y} e) (λ m → ge-borel (ratC q) m)

    tv-≤1 : ∀ P → P ⊎ (P → ⊥) → tv P ≤ 1#
    tv-≤1 P (inj₁ p) = ≤-reflexive (tv-in p)
    tv-≤1 P (inj₂ n) = ≤-trans (≤-reflexive (tv-out n)) 0-least

    tv-pos : ∀ P → P ⊎ (P → ⊥) → PosQ (tv P) → P
    tv-pos P (inj₁ p) _ = p
    tv-pos P (inj₂ n) (r , 0<r , mr) = ⊥-elim (<-irrefl ≃-refl (ℚP.<-trans 0<r (_⊑_.ap (≤-reflexive (tv-out n)) r mr)))

    pos-≤ : ∀ {x y} → x ≤ y → PosQ x → PosQ y
    pos-≤ le (r , 0<r , mr) = r , 0<r , _⊑_.ap le r mr

    reaches : ∀ q z → mem z q → Ge (ratC q) z
    reaches q z mq s (inj₁ s<q) = down z (ℚP.<⇒≤ s<q) mq
    reaches q z mq s (inj₂ s<0) = neg z s<0

  module _ {Θ Ψ : QBS S} where
    Atom : Hom S Θ (TQ Ψ) → Pt Θ → Pt Ψ → Set₁
    Atom ρ θ ψ = Σ Cut (λ c → PosQ c × (∀ (U : Hom S Ψ WQ) → c * (map U ⟨$⟩ ψ) ≤ ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) U))

    dominated-charged : ∀ (ρ : Hom S Θ (TQ Ψ)) (ℓ : Lik {Θ} {Ψ}) →
      (∀ θ ψ → Σ (Pt Ψ) (λ ψ₁ → (map ℓ ⟨$⟩ (θ , ψ) ≤ map ℓ ⟨$⟩ (θ , ψ₁)) × Atom ρ θ ψ₁)) → Charged ρ ℓ
    dominated-charged ρ ℓ h θ ψ q 0<q mq =
      let ψ₁ , le , c , (s , 0<s , ms) , atom = h θ ψ
          q′ , q<q′ , mq′ = open′ (map ℓ ⟨$⟩ (θ , ψ₁)) (_⊑_.ap le q mq)
          U = _∘H_ S {Ψ} {WQ} {WQ} (geH q′) (fixH {Θ} {Ψ} θ ℓ)
          one : map U ⟨$⟩ ψ₁ ≈ 1#
          one = tv-in (reaches q′ (map ℓ ⟨$⟩ (θ , ψ₁)) mq′)
      in U , (λ ψ′ → tv-≤1 _ (lem _))
           , (λ ψ′ p → tv-pos _ (lem _) p q (inj₁ q<q′))
           , pos-≤ (≤-trans (≤-reflexive (sym (trans (*-cong refl one) (*-identityʳ c)))) (atom U)) (s , 0<s , ms)

    atom-charged : ∀ (ρ : Hom S Θ (TQ Ψ)) → (∀ θ ψ → Atom ρ θ ψ) → ∀ (ℓ : Lik {Θ} {Ψ}) → Charged ρ ℓ
    atom-charged ρ atom ℓ = dominated-charged ρ ℓ (λ θ ψ → ψ , ≤-refl , atom θ ψ)

  ----------------------------------------------------------------------------
  -- the converse of MarginalProfile fails

  private
    W² = _×Q_ S WQ WQ

    ½<1 : ½ < 1ℚᵘ
    ½<1 = *<* (+<+ (s≤s (s≤s z≤n)))

    -- [1 ≤ x] and [x < 1]
    atLeast below : Hom S WQ WQ
    atLeast = indH (λ x → Ge 1# x) (λ {x} {y} e → Ge-resp {1#} {x} {y} e) (λ m → ge-borel 1# m)
    below = indH (λ x → Ge 1# x → ⊥) (λ {x} {y} e n g → n (Ge-resp {1#} {y} {x} (sym e) g)) (λ m → compl (ge-borel 1# m))

    plusH : ∀ {X : QBS S} → Hom S X WQ → Hom S X WQ → Hom S X WQ
    plusH f g = record
      { map = record { to = λ x → (map f ⟨$⟩ x) + (map g ⟨$⟩ x)
                     ; cong = λ e → +-cong (Func.cong (map f) e) (Func.cong (map g) e) }
      ; map-random = λ {γ} mγ → Meas-⊕ {λ r → map f ⟨$⟩ (γ ⟨$⟩ r)} {λ r → map g ⟨$⟩ (γ ⟨$⟩ r)}
          (map-random f {γ} mγ) (map-random g {γ} mγ) }

    nuisance : Hom S WQ (TQ WQ)
    nuisance = BoolOn.constQ S {WQ} {TQ WQ} (pairPrior {WQ} 0# 1#)

    flat tilted : Lik {WQ} {WQ}
    flat = constW {W²} 1#
    tilted = plusH (_∘H_ S below (sndQ S)) (mulH {W²} (_∘H_ S atLeast (sndQ S)) (_∘H_ S atLeast (fstQ S)))

    not-1≤0 : Ge 1# 0# → ⊥
    not-1≤0 g = <-irrefl ≃-refl (g 0ℚᵘ 0<1)

    1≤1 : Ge 1# 1#
    1≤1 q m = m

    at₀ : ∀ θ → map tilted ⟨$⟩ (θ , 0#) ≈ 1#
    at₀ θ = trans (+-cong (tv-in not-1≤0) (trans (*-cong (tv-out not-1≤0) refl) (zeroˡ _))) (+-identityʳ 1#)

    at₁ : ∀ θ → map tilted ⟨$⟩ (θ , 1#) ≈ map atLeast ⟨$⟩ θ
    at₁ θ = trans (+-cong (tv-out (λ n → n 1≤1)) (trans (*-cong (tv-in 1≤1) refl) (*-identityˡ _))) (+-identityˡ _)

    -- every ψ behaves as one of the atoms
    atom-of : ∀ θ ψ → Ge 1# ψ ⊎ (Ge 1# ψ → ⊥) →
      Σ Cut (λ ψ₁ → (ψ₁ ≈ 0# ⊎ ψ₁ ≈ 1#) × map tilted ⟨$⟩ (θ , ψ) ≈ map tilted ⟨$⟩ (θ , ψ₁))
    atom-of θ ψ (inj₁ g) = 1# , inj₂ refl ,
      +-cong (trans (tv-out (λ n → n g)) (sym (tv-out (λ n → n 1≤1)))) (*-cong (trans (tv-in g) (sym (tv-in 1≤1))) refl)
    atom-of θ ψ (inj₂ n) = 0# , inj₁ refl ,
      +-cong (trans (tv-in n) (sym (tv-in not-1≤0))) (*-cong (trans (tv-out n) (sym (tv-out not-1≤0))) refl)

    point-atom : ∀ θ ψ → ψ ≈ 0# ⊎ ψ ≈ 1# → Atom nuisance θ ψ
    point-atom θ ψ h = 1# , (½ , 0<½ , ½<1) , λ U →
      ≤-trans (≤-reflexive (*-identityˡ _)) (≤-trans (bound U h) (≤-reflexive (sym (∫-pairPrior {WQ} 0# 1# U))))
      where
        bound : ∀ (U : Hom S WQ WQ) → ψ ≈ 0# ⊎ ψ ≈ 1# → map U ⟨$⟩ ψ ≤ (map U ⟨$⟩ 0#) + (map U ⟨$⟩ 1#)
        bound U (inj₁ e) = ≤-trans (≤-reflexive (Func.cong (map U) e)) ≤-+ʳ
        bound U (inj₂ e) = ≤-trans (≤-reflexive (Func.cong (map U) e)) (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))

    flat-charged : Charged nuisance flat
    flat-charged = dominated-charged {WQ} {WQ} nuisance flat (λ θ ψ → 0# , ≤-refl , point-atom θ 0# (inj₁ refl))

    tilted-charged : Charged nuisance tilted
    tilted-charged = dominated-charged {WQ} {WQ} nuisance tilted (λ θ ψ →
      let ψ₁ , h , e = atom-of θ ψ (lem _) in ψ₁ , ≤-reflexive e , point-atom θ ψ₁ h)

    tilted-≤1 : ∀ θ ψ → map tilted ⟨$⟩ (θ , ψ) ≤ 1#
    tilted-≤1 θ ψ = let ψ₁ , h , e = atom-of θ ψ (lem _) in ≤-trans (≤-reflexive e) (bound ψ₁ h)
      where
        bound : ∀ ψ₁ → ψ₁ ≈ 0# ⊎ ψ₁ ≈ 1# → map tilted ⟨$⟩ (θ , ψ₁) ≤ 1#
        bound ψ₁ (inj₁ e) = ≤-reflexive (trans (Func.cong (map tilted) {θ , ψ₁} {θ , 0#} (refl , e)) (at₀ θ))
        bound ψ₁ (inj₂ e) = ≤-trans (≤-reflexive (trans (Func.cong (map tilted) {θ , ψ₁} {θ , 1#} (refl , e)) (at₁ θ)))
          (tv-≤1 _ (lem _))

    profile-one : ∀ (ℓ : Lik {WQ} {WQ}) → (∀ θ ψ → map ℓ ⟨$⟩ (θ , ψ) ≤ 1#) → (∀ θ → map ℓ ⟨$⟩ (θ , 0#) ≈ 1#) →
      ∀ {P} → IsProfile ℓ P → ∀ θ → P θ ≈ 1#
    profile-one ℓ le one isP θ = ≤-antisym (proj₂ (isP θ) 1# (le θ))
      (≤-trans (≤-reflexive (sym (one θ))) (proj₁ (isP θ) 0#))

    same-profile : SameProfile {WQ} {WQ} flat tilted
    same-profile P P′ isP isP′ θ₀ θ₁ = trans (*-cong (p θ₀) (p′ θ₁)) (sym (*-cong (p θ₁) (p′ θ₀)))
      where
        p = profile-one flat (λ θ ψ → ≤-refl) (λ θ → refl) {P} isP
        p′ = profile-one tilted tilted-≤1 at₀ {P′} isP′

    marg-two : ∀ (ℓ : Lik {WQ} {WQ}) θ → marg nuisance ℓ θ ≈ (map ℓ ⟨$⟩ (θ , 0#)) + (map ℓ ⟨$⟩ (θ , 1#))
    marg-two ℓ θ = trans (marg-at nuisance ℓ θ) (∫-pairPrior {WQ} 0# 1# (fixH {WQ} {WQ} θ ℓ))

    not-same-ratio : SameRatio (marg nuisance flat) (marg nuisance tilted) → ⊥
    not-same-ratio h = zero≉one (sym (OmegaSemiring.cancel A {1#} {1#} {0#} ≤-refl (trans two≈one (sym (+-identityʳ 1#)))))
      where
        two = 1# + 1#
        low : marg nuisance tilted 0# ≈ 1#
        low = trans (marg-two tilted 0#)
          (trans (+-cong (at₀ 0#) (trans (at₁ 0#) (tv-out not-1≤0))) (+-identityʳ 1#))
        high : marg nuisance tilted 1# ≈ two
        high = trans (marg-two tilted 1#) (+-cong (at₀ 1#) (trans (at₁ 1#) (tv-in 1≤1)))
        eq : two * two ≈ two * 1#
        eq = trans (sym (*-cong (marg-two flat 0#) high)) (trans (h 0# 1#) (*-cong (marg-two flat 1#) low))
        inverse = sum-inverse 1# 1# (½ , 0<½ , ½<1) Is-1 Is-1
        cancel-two : ∀ x → two * x ≈ two * 1# → x ≈ 1#
        cancel-two x e = trans (sym (unit x)) (trans (*-cong refl e) (unit 1#))
          where unit : ∀ y → proj₁ inverse * (two * y) ≈ y
                unit y = trans (sym (*-assoc _ _ _)) (trans (*-cong (trans (*-comm _ _) (proj₂ inverse)) refl) (*-identityˡ y))
        two≈one : two ≈ 1#
        two≈one = cancel-two two eq

  ConverseExample : Set₁
  ConverseExample = Σ (Hom S WQ (TQ WQ)) (λ ρ → Σ (Lik {WQ} {WQ}) (λ ℓ → Σ (Lik {WQ} {WQ}) (λ ℓ′ →
    (∀ θ → Bnd (massP {WQ} (map ρ ⟨$⟩ θ))) ×
    (∀ θ → Σ Cut (λ b → Bnd b × (∀ ψ → (map ℓ ⟨$⟩ (θ , ψ) ≤ b) × (map ℓ′ ⟨$⟩ (θ , ψ) ≤ b)))) ×
    Charged ρ ℓ × Charged ρ ℓ′ × SameProfile ℓ ℓ′ × (SameRatio (marg ρ ℓ) (marg ρ ℓ′) → ⊥))))

  converse-fails : ConverseExample
  converse-fails = nuisance , flat , tilted , finite-mass
    , (λ θ → 1# , Is-1 , λ ψ → ≤-refl , tilted-≤1 θ ψ) , flat-charged , tilted-charged , same-profile , not-same-ratio
    where
      finite-mass : ∀ θ → Bnd (massP {WQ} (map nuisance ⟨$⟩ θ))
      finite-mass θ = QBS.Analysis.Signed.SubSemiring.Is-resp finite
        (sym (∫-pairPrior {WQ} 0# 1# (constW {WQ} 1#))) (Is-+ Is-1 Is-1)
