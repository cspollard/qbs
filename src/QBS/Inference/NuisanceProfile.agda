{-# OPTIONS --safe --without-K #-}

-- A nuisance parameter ψ beside θ: the profile likelihood ratio (plan 07, "Nuisance parameters").  The statements are the
-- types of `NuisanceStatements`:
--   * `profile-exists`: every likelihood has a profile P θ = sup_ψ ℓ(θ, ψ) (`supC`, the supremum of any family of cuts);
--   * `joint-profile`: jointly proportional likelihoods have the same profile likelihood ratios;
--   * `profile-normalised`: then the profiles divided by their suprema agree too;
--   * `marginal-profile`: if for infinitely many m the data repeated m times give equal ratios of marginal likelihoods, for one
--     nuisance prior ρ of finite mass that charges both likelihoods, the profile likelihood ratios agree;
--   * `approx-marginal`, `approx-profile`: likelihoods within a factor K have ratios within K².
-- Route: `supC` has the rationals reached by some member of the family (decided by `lem₁`), so multiplication by a cut
-- preserves suprema (`sup-mul`).  For `marginal-profile`, a rational in P θ₀ · P′ θ₁ and not in P θ₁ · P′ θ₀ gives rationals
-- B < a b with P θ₁ · P′ θ₀ ≤ B, and a, b reached by the likelihoods at some ψ.  `Charged` gives sets of positive mass u, v
-- there, so u aᵐ ≤ ∫ℓᵐ(θ₀), v bᵐ ≤ ∫ℓ′ᵐ(θ₁) (`lower`), while ∫ℓᵐ(θ₁) ∫ℓ′ᵐ(θ₀) ≤ mass² · (P θ₁ P′ θ₀)ᵐ (`upper`).  The equal
-- ratios contradict `NuisanceProfileAlg.no-geometric`; no limit of integrals is needed.  Both inequalities between
-- P θ₀ P′ θ₁ and P θ₁ P′ θ₀ come from the one-sided one, by exchanging θ₀ and θ₁.
module QBS.Inference.NuisanceProfile where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _<_) renaming (_≤_ to _≤ℚ_; _*_ to _*ℚ_; _≃_ to _≃ℚ_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Rational.Unnormalised.Solver using (module +-*-Solver)
open import Function.Bundles using (_⟨$⟩_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals
  using (Cut; _⊑_; mk⊑; _⊗_; ⊗-mono; ⊑-refl)
open import QBS.Analysis.LowerInverse using (invC)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas
  using ( dense; <-irrefl; <-trans; ≤-<-trans; <-≤-trans; <-≤; ≃-refl; *-pos; *-mono-<-pos; ≤-or->; neg-or-nonneg; 0<1
        ; pos-or-nonpos; ≃-<ˡ; ≃-<ʳ )
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.Product using (module Product)
open import QBS.Inference.NuisanceProfileAlg
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

module NuisanceProfile (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using ( _≈_; _≤_; _*_; 1#; refl; sym; trans; *-cong; *-comm; *-assoc; *-identityˡ; ≤-trans; ≤-reflexive; ≤-antisym )
  open SwapAlg (OmegaSemiring.commutativeSemiring A) using (square-out)
  module CutR = SetoidReasoning (OmegaSemiring.setoid A)
  open Weights lem using (WQ; constW)
  open Bounded A using (Bnd)
  open SignedLog lem₁ using (PosQ)
  open LebesgueShiftAlg lem using (bnd-rat)
  open SFinite lem using (TQ; ∫ᴹ)
  open SFiniteStrong lem using (fixH)
  open SFiniteReweight lem using (mulH)
  open SFiniteNorm lem using (massP; inv-ok)
  open Product lem using (cmul)
  open Nuisance lem₁ using (∫ᴹ-≤; marg-at)
  open NuisanceStatements lem₁
  open Cut
  open _⊑_
  open Hom

  ----------------------------------------------------------------------------
  -- the supremum of a family of cuts

  private
    Holds : ∀ {X : Set₁} → X ⊎ (X → ⊥) → Set
    Holds (inj₁ _) = ⊤
    Holds (inj₂ _) = ⊥

    hold : ∀ {X : Set₁} (d : X ⊎ (X → ⊥)) → X → Holds d
    hold (inj₁ _) _ = tt
    hold (inj₂ n) x = n x

    release : ∀ {X : Set₁} (d : X ⊎ (X → ⊥)) → Holds d → X
    release (inj₁ x) _ = x

  module _ {I : Set₁} (f : I → Cut) where
    private
      Some : ℚᵘ → Set₁
      Some q = Σ I (λ i → mem (f i) q)

      Mem : ℚᵘ → Set
      Mem q = q < 0ℚᵘ ⊎ Holds (lem₁ (Some q))

      some : ∀ {q} → Some q → Mem q
      some s = inj₂ (hold (lem₁ _) s)

      Mem-down : ∀ {p q} → q ≤ℚ p → Mem p → Mem q
      Mem-down le (inj₁ p<0) = inj₁ (≤-<-trans le p<0)
      Mem-down le (inj₂ h) = let i , mp = release (lem₁ _) h in some (i , down (f i) le mp)

      Mem-open : ∀ {p} → Mem p → Σ ℚᵘ (λ q → p < q × Mem q)
      Mem-open (inj₁ p<0) = let q , p<q , q<0 = dense p<0 in q , p<q , inj₁ q<0
      Mem-open (inj₂ h) = let i , mp = release (lem₁ _) h
                              q , p<q , mq = open′ (f i) mp
                          in q , p<q , some (i , mq)

    supC : Cut
    supC = record { mem = Mem ; down = Mem-down ; open′ = Mem-open ; neg = inj₁ }

    sup-isSup : IsSup f supC
    sup-isSup = (λ i → mk⊑ (λ q mq → some (i , mq))) , λ b h → mk⊑ (λ q → below b h q)
      where
        below : ∀ b → (∀ i → f i ≤ b) → ∀ q → Mem q → mem b q
        below b h q (inj₁ q<0) = neg b q<0
        below b h q (inj₂ t) = let i , mq = release (lem₁ _) t in ap (h i) q mq

    -- a non-negative rational of a supremum is reached by a member
    mem-sup : ∀ {s} → IsSup f s → ∀ {q} → 0ℚᵘ < q → mem s q → Some q
    mem-sup {s} (_ , lub) {q} 0<q ms = pick (ap (lub supC (proj₁ sup-isSup)) q ms)
      where
        pick : Mem q → Some q
        pick (inj₁ q<0) = ⊥-elim (<-irrefl ≃-refl (<-trans 0<q q<0))
        pick (inj₂ t) = release (lem₁ _) t

    -- multiplication by a cut preserves suprema
    sup-mul : ∀ {s} → IsSup f s → ∀ a b → (∀ i → a * f i ≤ b) → a * s ≤ b
    sup-mul {s} sup a b le = mk⊑ below
      where
        below : ∀ q → mem (a ⊗ s) q → mem b q
        below q (inj₁ q<0) = neg b q<0
        below q (inj₂ (r , t , 0<r , 0<t , mr , mt , h)) =
          let i , mt′ = mem-sup sup 0<t mt
          in ap (le i) q (inj₂ (r , t , 0<r , 0<t , mr , mt′ , h))

  ----------------------------------------------------------------------------
  private
    mul-≤ : ∀ {a b c d} → a ≤ b → c ≤ d → a * c ≤ b * d
    mul-≤ = ⊗-mono

    pow-at : ∀ {X : QBS S} (v : Hom S X WQ) m x → map (pow {X} m v) ⟨$⟩ x ≈ powC (map v ⟨$⟩ x) m
    pow-at v zero x = refl
    pow-at v (suc m) x = *-cong refl (pow-at v m x)

    -- K-proportional bounds give a K² bound on cross products
    cross-≤ : ∀ K {a b c d} → a ≤ K * c → b ≤ K * d → a * b ≤ (K * K) * (d * c)
    cross-≤ K {c = c} {d} h h′ = ≤-trans (mul-≤ h h′) (≤-reflexive (square-out K c d))

  module _ {Θ Ψ : QBS S} where
    private
      ΘΨ = _×Q_ S Θ Ψ
      at : Lik {Θ} {Ψ} → Pt Θ → Pt Ψ → Cut
      at ℓ θ ψ = map ℓ ⟨$⟩ (θ , ψ)

    profile-exists : ProfileExists {Θ} {Ψ}
    profile-exists ℓ = (λ θ → supC (at ℓ θ)) , (λ θ → sup-isSup (at ℓ θ))

    private
      profile-scale : ∀ c d → c * d ≈ 1# → (ℓ ℓ′ : Lik {Θ} {Ψ}) → (∀ x → map ℓ ⟨$⟩ x ≈ c * (map ℓ′ ⟨$⟩ x)) →
        ∀ {P P′} → IsProfile ℓ P → IsProfile ℓ′ P′ → ∀ θ → P θ ≈ c * P′ θ
      profile-scale c d cd ℓ ℓ′ e {P} {P′} isP isP′ θ = ≤-antisym
        (proj₂ (isP θ) (c * P′ θ) (λ ψ → ≤-trans (≤-reflexive (e (θ , ψ))) (mul-≤ (⊑-refl {c}) (proj₁ (isP′ θ) ψ))))
        (≤-trans (mul-≤ (⊑-refl {c}) (proj₂ (isP′ θ) (d * P θ) back)) (≤-reflexive (cancel (P θ))))
        where
          cancel : ∀ x → c * (d * x) ≈ x
          cancel x = trans (sym (*-assoc c d x)) (trans (*-cong cd refl) (*-identityˡ x))
          back : ∀ ψ → at ℓ′ θ ψ ≤ d * P θ
          back ψ = ≤-trans (≤-reflexive (sym (trans (*-cong refl (e (θ , ψ)))
              (trans (sym (*-assoc d c _)) (trans (*-cong (trans (*-comm d c) cd) refl) (*-identityˡ _))))))
            (mul-≤ (⊑-refl {d}) (proj₁ (isP θ) ψ))

      positive-inverse : ∀ c → Positive c → Σ Cut (λ d → c * d ≈ 1#)
      positive-inverse c ((q , 0<q , mq) , bc) = invC c ,
        inv-ok c (q , 0<q , mq) (proj₁ below , λ m → <-irrefl ≃-refl (proj₂ below _ m))
        where below = bnd-rat c bc

    joint-profile : JointProfile {Θ} {Ψ}
    joint-profile ℓ ℓ′ (c , cp , e) P P′ isP isP′ θ₀ θ₁ =
      trans (*-cong (scaled θ₀) refl) (trans (*-assoc c _ _) (trans (*-cong refl (*-comm _ _))
        (trans (sym (*-assoc c _ _)) (*-cong (sym (scaled θ₁)) refl))))
      where
        d = positive-inverse c cp
        scaled : ∀ θ → P θ ≈ c * P′ θ
        scaled = profile-scale c (proj₁ d) (proj₂ d) ℓ ℓ′ e {P} {P′} isP isP′

    profile-normalised : ProfileNormalised {Θ} {Ψ}
    profile-normalised ℓ ℓ′ same P P′ G G′ isP isP′ isG isG′ θ = ≤-antisym
      (sup-mul P′ isG′ (P θ) (P′ θ * G) (λ θ₁ →
        ≤-trans (≤-reflexive (ratio θ θ₁)) (≤-trans (≤-reflexive (*-comm _ _)) (mul-≤ (⊑-refl {P′ θ}) (proj₁ isG θ₁)))))
      (sup-mul P isG (P′ θ) (P θ * G′) (λ θ₁ →
        ≤-trans (≤-reflexive (trans (*-comm _ _) (sym (ratio θ θ₁)))) (mul-≤ (⊑-refl {P θ}) (proj₁ isG′ θ₁))))
      where ratio = same P P′ isP isP′

    approx-profile : ApproxProfile {Θ} {Ψ}
    approx-profile K ℓ ℓ′ w P P′ isP isP′ θ₀ θ₁ = cross-≤ K
      (side ℓ ℓ′ (λ x → proj₁ (w x)) {P} {P′} isP isP′ θ₀) (side ℓ′ ℓ (λ x → proj₂ (w x)) {P′} {P} isP′ isP θ₁)
      where
        side : (v v′ : Lik {Θ} {Ψ}) → (∀ x → map v ⟨$⟩ x ≤ K * (map v′ ⟨$⟩ x)) →
          ∀ {Q Q′} → IsProfile v Q → IsProfile v′ Q′ → ∀ θ → Q θ ≤ K * Q′ θ
        side v v′ le {Q′ = Q′} isQ isQ′ θ = proj₂ (isQ θ) (K * Q′ θ)
          (λ ψ → ≤-trans (le (θ , ψ)) (mul-≤ (⊑-refl {K}) (proj₁ (isQ′ θ) ψ)))

    approx-marginal : ApproxMarginal {Θ} {Ψ}
    approx-marginal K ℓ ℓ′ w ρ θ₀ θ₁ = cross-≤ K
      (side ℓ ℓ′ (λ x → proj₁ (w x)) θ₀) (side ℓ′ ℓ (λ x → proj₂ (w x)) θ₁)
      where
        side : (v v′ : Lik {Θ} {Ψ}) → (∀ x → map v ⟨$⟩ x ≤ K * (map v′ ⟨$⟩ x)) → ∀ θ → marg ρ v θ ≤ K * marg ρ v′ θ
        side v v′ le θ = ≤-trans (≤-reflexive (marg-at ρ v θ))
          (≤-trans (∫ᴹ-≤ {Ψ} q (fixH {Θ} {Ψ} θ v) (mulH {Ψ} (constW {Ψ} K) (fixH {Θ} {Ψ} θ v′)) (λ ψ → le (θ , ψ)))
            (≤-reflexive (trans (cmul {Ψ} q K (fixH {Θ} {Ψ} θ v′)) (*-cong refl (sym (marg-at ρ v′ θ))))))
          where q = map ρ ⟨$⟩ θ

    ----------------------------------------------------------------------------
    -- marginal likelihoods of repeated data decide the profile

    private
      -- U aᵐ ≤ ℓᵐ(θ, ·) where U is at most 1 and positive only where the likelihood passes a₂
      under : ∀ (u z : Cut) a₂ → u ≤ 1# → (PosQ u → mem z a₂) → ∀ m → u * powC (ratC a₂) m ≤ powC z m
      under u z a₂ u≤1 reach m = mk⊑ below
        where
          rat≤ : PosQ u → ratC a₂ ⊑ z
          rat≤ p = mk⊑ (λ { s (inj₁ s<a) → down z (<-≤ s<a) (reach p) ; s (inj₂ s<0) → neg z s<0 })
          below : ∀ q → mem (u ⊗ powC (ratC a₂) m) q → mem (powC z m) q
          below q (inj₁ q<0) = neg (powC z m) q<0
          below q (inj₂ (r , s , 0<r , 0<s , mr , ms , h)) = ap (≤-reflexive (*-identityˡ (powC z m))) q
            (inj₂ (r , s , 0<r , 0<s , ap u≤1 r mr , ap (powC-mono (rat≤ (r , 0<r , mr)) m) s ms , h))

      lower-int : ∀ (ρ : Hom S Θ (TQ Ψ)) (ℓ : Lik {Θ} {Ψ}) θ (U : Hom S Ψ WQ) a₂ → (∀ ψ → map U ⟨$⟩ ψ ≤ 1#) →
        (∀ ψ → PosQ (map U ⟨$⟩ ψ) → mem (at ℓ θ ψ) a₂) →
        ∀ m → ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) U * powC (ratC a₂) m ≤ marg ρ (pow {ΘΨ} m ℓ) θ
      lower-int ρ ℓ θ U a₂ U≤1 reach m = ≤-trans (≤-reflexive (trans (*-comm _ _) (sym (cmul {Ψ} q c U))))
        (≤-trans (∫ᴹ-≤ {Ψ} q (mulH {Ψ} (constW {Ψ} c) U) (fixH {Θ} {Ψ} θ (pow {ΘΨ} m ℓ)) pointwise)
          (≤-reflexive (sym (marg-at ρ (pow {ΘΨ} m ℓ) θ))))
        where
          q = map ρ ⟨$⟩ θ
          c = powC (ratC a₂) m
          pointwise : ∀ ψ → c * (map U ⟨$⟩ ψ) ≤ map (pow {ΘΨ} m ℓ) ⟨$⟩ (θ , ψ)
          pointwise ψ = ≤-trans (≤-reflexive (*-comm c _))
            (≤-trans (under (map U ⟨$⟩ ψ) (at ℓ θ ψ) a₂ (U≤1 ψ) (reach ψ) m)
              (≤-reflexive (sym (pow-at {ΘΨ} ℓ m (θ , ψ)))))

      -- a positive rational of the profile is passed, on a set of positive mass
      Lower : Hom S Θ (TQ Ψ) → Lik {Θ} {Ψ} → Pt Θ → ℚᵘ → Set
      Lower ρ ℓ θ r = Σ ℚᵘ (λ a → r < a × 0ℚᵘ < a × Σ ℚᵘ (λ u → 0ℚᵘ < u ×
        (∀ m → mem (marg ρ (pow {ΘΨ} m ℓ) θ) (u *ℚ powQ a m))))

      lower : ∀ ρ ℓ → Charged ρ ℓ → ∀ {P} → IsProfile ℓ P → ∀ θ r → 0ℚᵘ < r → mem (P θ) r → Lower ρ ℓ θ r
      lower ρ ℓ ch {P} isP θ r 0<r mr =
        let ψ , mr′ = mem-sup (at ℓ θ) (isP θ) 0<r mr
            a , r<a , ma = open′ (at ℓ θ ψ) mr′
            a₂ , a<a₂ , ma₂ = open′ (at ℓ θ ψ) ma
            0<a = <-trans 0<r r<a
            U , U≤1 , reach , u , 0<u , mu = ch θ ψ a₂ (<-trans 0<a a<a₂) ma₂
        in a , r<a , 0<a , u , 0<u , λ m →
             ap (lower-int ρ ℓ θ U a₂ U≤1 reach m) _
               (mem-scaled {∫ᴹ {Ψ} (map ρ ⟨$⟩ θ) U} {ratC a₂} 0<u mu 0<a (inj₁ a<a₂) m)

      upper : ∀ ρ (ℓ : Lik {Θ} {Ψ}) {P} → IsProfile ℓ P → ∀ θ m →
        marg ρ (pow {ΘΨ} m ℓ) θ ≤ massP {Ψ} (map ρ ⟨$⟩ θ) * powC (P θ) m
      upper ρ ℓ {P} isP θ m = ≤-trans (≤-reflexive (marg-at ρ (pow {ΘΨ} m ℓ) θ))
        (≤-trans (∫ᴹ-≤ {Ψ} q (fixH {Θ} {Ψ} θ (pow {ΘΨ} m ℓ)) (mulH {Ψ} (constW {Ψ} c) (constW {Ψ} 1#)) pointwise)
          (≤-reflexive (trans (cmul {Ψ} q c (constW {Ψ} 1#)) (*-comm _ _))))
        where
          q = map ρ ⟨$⟩ θ
          c = powC (P θ) m
          pointwise : ∀ ψ → map (pow {ΘΨ} m ℓ) ⟨$⟩ (θ , ψ) ≤ c * 1#
          pointwise ψ = ≤-trans (≤-reflexive (pow-at {ΘΨ} ℓ m (θ , ψ)))
            (≤-trans (powC-mono (proj₁ (isP θ) ψ) m) (≤-reflexive (sym (OmegaSemiring.*-identityʳ A c))))

    private
      -- the product of the two upper bounds
      upper₂ : ∀ {M M′ μ μ′ x y : Cut} (m : ℕ) → M ≤ μ * powC x m → M′ ≤ μ′ * powC y m →
        M * M′ ≤ (μ * μ′) * powC (x * y) m
      upper₂ {μ = μ} {μ′} {x} {y} m h h′ = ≤-trans (mul-≤ h h′) (≤-reflexive (trans
        (OmegaSemiring.*-assoc A μ _ _) (trans (*-cong refl (trans (sym (*-assoc _ μ′ _))
          (trans (*-cong (*-comm _ μ′) refl) (*-assoc μ′ _ _))))
          (trans (sym (*-assoc μ μ′ _)) (*-cong refl (sym (powC-mul x y m)))))))

      -- the two sides of the equal ratios, at one m
      squeeze : ∀ {L L′ M M′ μ Y : Cut} {N B x y : ℚᵘ} (m : ℕ) → mem L x → mem L′ y → 0ℚᵘ < x → 0ℚᵘ < y →
        L * L′ ≈ M * M′ → M * M′ ≤ μ * powC Y m → 0ℚᵘ < N → Below μ N → 0ℚᵘ < B → Below Y B → x *ℚ y < N *ℚ powQ B m
      squeeze {L} {L′} {μ = μ} {Y} m mx my 0<x 0<y eq le 0<N bμ 0<B bY =
        below-⊑ (≤-trans (≤-reflexive eq) le) (below-mul {μ} {powC Y m} 0<N (powQ-pos 0<B m) bμ (below-pow 0<B bY m)) _
          (mem-mul {L} {L′} 0<x 0<y mx my)

      shuffle : ∀ u v a b m → (u *ℚ powQ a m) *ℚ (v *ℚ powQ b m) ≃ℚ
        (u *ℚ v) *ℚ powQ (a *ℚ b) m
      shuffle u v a b m = ℚP.≃-trans
        (solve 4 (λ u p v q → (u :* p) :* (v :* q) := (u :* v) :* (p :* q)) ≃-refl u (powQ a m) v (powQ b m))
        (ℚP.*-cong (≃-refl {u *ℚ v}) (ℚP.≃-sym (powQ-mul a b m)))
        where open +-*-Solver using (solve; _:*_; _:=_)

      mass-bound : ∀ x → Bnd x → Σ ℚᵘ (λ N → 0ℚᵘ < N × Below x N)
      mass-bound x bx = pick (pos-or-nonpos (proj₁ (bnd-rat x bx)))
        where
          h = proj₂ (bnd-rat x bx)
          pick : 0ℚᵘ < proj₁ (bnd-rat x bx) ⊎ proj₁ (bnd-rat x bx) ≤ℚ 0ℚᵘ → Σ ℚᵘ (λ N → 0ℚᵘ < N × Below x N)
          pick (inj₁ 0<N) = _ , 0<N , h
          pick (inj₂ N≤0) = 1ℚᵘ , 0<1 , λ q mq → <-trans (<-≤-trans (h q mq) N≤0) 0<1

      product-< : ∀ {r s a b} → 0ℚᵘ < r → 0ℚᵘ < s → r < a → s < b → r *ℚ s < a *ℚ b
      product-< {r} {s} {a} 0<r 0<s r<a s<b = <-trans
        (≃-<ˡ (ℚP.*-comm s r) (≃-<ʳ (ℚP.*-comm s a) (*-mono-<-pos 0<s r<a)))
        (*-mono-<-pos (<-trans 0<r r<a) s<b)

      -- a cut lies strictly below any rational that is not in it
      not-reached : ∀ (Y : Cut) q → (mem Y q → ⊥) → 0ℚᵘ ≤ℚ q × Below Y q
      not-reached Y q nY = nonneg (neg-or-nonneg q) , λ z mz → below z mz (≤-or-> q z)
        where
          nonneg : q < 0ℚᵘ ⊎ 0ℚᵘ ≤ℚ q → 0ℚᵘ ≤ℚ q
          nonneg (inj₁ q<0) = ⊥-elim (nY (neg Y q<0))
          nonneg (inj₂ h) = h
          below : ∀ z → mem Y z → q ≤ℚ z ⊎ z < q → z < q
          below z mz (inj₁ q≤z) = ⊥-elim (nY (down Y q≤z mz))
          below z mz (inj₂ z<q) = z<q

      -- the data of the contradiction: B < a b, the cross product Y below B
      module Contradiction (ρ : Hom S Θ (TQ Ψ)) (ℓ ℓ′ : Lik {Θ} {Ψ}) (fin : ∀ θ → Bnd (massP {Ψ} (map ρ ⟨$⟩ θ)))
          (often : ∀ M → Σ ℕ (λ m → M ≤ℕ m × SameRatio (marg ρ (pow {ΘΨ} m ℓ)) (marg ρ (pow {ΘΨ} m ℓ′))))
          {P P′ : Pt Θ → Cut} (isP : IsProfile ℓ P) (isP′ : IsProfile ℓ′ P′) (θ₀ θ₁ : Pt Θ) where
        Y : Cut
        Y = P θ₁ * P′ θ₀

        private
          μ₀ = massP {Ψ} (map ρ ⟨$⟩ θ₀)
          μ₁ = massP {Ψ} (map ρ ⟨$⟩ θ₁)
          N₀ = proj₁ (mass-bound μ₀ (fin θ₀))
          N₁ = proj₁ (mass-bound μ₁ (fin θ₁))
          0<N₀ = proj₁ (proj₂ (mass-bound μ₀ (fin θ₀)))
          0<N₁ = proj₁ (proj₂ (mass-bound μ₁ (fin θ₁)))

          bμ : Below (μ₁ * μ₀) (N₁ *ℚ N₀)
          bμ = below-mul {μ₁} {μ₀} 0<N₁ 0<N₀ (proj₂ (proj₂ (mass-bound μ₁ (fin θ₁))))
            (proj₂ (proj₂ (mass-bound μ₀ (fin θ₀))))

        -- u aᵐ v bᵐ < N Bᵐ, at one of the m with equal ratios
        at-m : ∀ {u v a b B} → 0ℚᵘ < u → 0ℚᵘ < v → 0ℚᵘ < a → 0ℚᵘ < b → 0ℚᵘ < B → Below Y B → ∀ m →
          SameRatio (marg ρ (pow {ΘΨ} m ℓ)) (marg ρ (pow {ΘΨ} m ℓ′)) →
          mem (marg ρ (pow {ΘΨ} m ℓ) θ₀) (u *ℚ powQ a m) → mem (marg ρ (pow {ΘΨ} m ℓ′) θ₁) (v *ℚ powQ b m) →
          (u *ℚ v) *ℚ powQ (a *ℚ b) m < (N₁ *ℚ N₀) *ℚ powQ B m
        at-m {u} {v} {a} {b} 0<u 0<v 0<a 0<b 0<B bY m same mx my = ≃-<ˡ (shuffle u v a b m)
          (squeeze {μ = μ₁ * μ₀} {Y = Y} m mx my (*-pos 0<u (powQ-pos 0<a m)) (*-pos 0<v (powQ-pos 0<b m))
            (same θ₀ θ₁) (upper₂ m (upper ρ ℓ {P} isP θ₁ m) (upper ρ ℓ′ {P′} isP′ θ₀ m))
            (*-pos 0<N₁ 0<N₀) bμ 0<B bY)

        absurd : ∀ {r s B} (l : Lower ρ ℓ θ₀ r) (l′ : Lower ρ ℓ′ θ₁ s) → 0ℚᵘ < B → Below Y B → B < proj₁ l *ℚ proj₁ l′ → ⊥
        absurd {B = B} (a , _ , 0<a , u , 0<u , lo) (b , _ , 0<b , v , 0<v , lo′) 0<B bY B<ab =
          no-geometric {u *ℚ v} {N₁ *ℚ N₀} {B} (*-pos 0<u 0<v) 0<B B<ab λ M →
            let m , M≤m , same = often M
            in m , M≤m , at-m 0<u 0<v 0<a 0<b 0<B bY m same (lo m) (lo′ m)

        -- q in P θ₀ · P′ θ₁ above r s, with r, s reached by the two likelihoods, and not in Y
        refute : ∀ q → (mem Y q → ⊥) → ∀ {r s} → 0ℚᵘ < r → 0ℚᵘ < s → q ≤ℚ r *ℚ s →
          Lower ρ ℓ θ₀ r → Lower ρ ℓ′ θ₁ s → ⊥
        refute q nY {r} {s} 0<r 0<s q≤rs l@(a , r<a , _) l′@(b , s<b , _) =
          let 0≤q , bY = not-reached Y q nY
              B , q<B , B<ab = dense (≤-<-trans q≤rs (product-< 0<r 0<s r<a s<b))
          in absurd {r} {s} {B} l l′ (≤-<-trans 0≤q q<B) (λ z mz → <-trans (bY z mz) q<B) B<ab

    private
      below-cross : ∀ ρ ℓ ℓ′ → (∀ θ → Bnd (massP {Ψ} (map ρ ⟨$⟩ θ))) → Charged ρ ℓ → Charged ρ ℓ′ →
        (∀ M → Σ ℕ (λ m → M ≤ℕ m × SameRatio (marg ρ (pow {ΘΨ} m ℓ)) (marg ρ (pow {ΘΨ} m ℓ′)))) →
        ∀ {P P′} → IsProfile ℓ P → IsProfile ℓ′ P′ → ∀ θ₀ θ₁ → P θ₀ * P′ θ₁ ≤ P θ₁ * P′ θ₀
      below-cross ρ ℓ ℓ′ fin ch ch′ often {P} {P′} isP isP′ θ₀ θ₁ = mk⊑ (λ q mq → decide q mq (lem _))
        where
          module K = Contradiction ρ ℓ ℓ′ fin often {P} {P′} isP isP′ θ₀ θ₁

          outside : ∀ q → (mem K.Y q → ⊥) → mem (P θ₀ * P′ θ₁) q → ⊥
          outside q nY (inj₁ q<0) = nY (neg K.Y q<0)
          outside q nY (inj₂ (r , s , 0<r , 0<s , mr , ms , q≤rs)) =
            K.refute q nY 0<r 0<s q≤rs (lower ρ ℓ ch {P} isP θ₀ r 0<r mr) (lower ρ ℓ′ ch′ {P′} isP′ θ₁ s 0<s ms)

          decide : ∀ q → mem (P θ₀ * P′ θ₁) q → mem K.Y q ⊎ (mem K.Y q → ⊥) → mem K.Y q
          decide q _ (inj₁ y) = y
          decide q mq (inj₂ nY) = ⊥-elim (outside q nY mq)

    marginal-profile : MarginalProfile {Θ} {Ψ}
    marginal-profile ρ ℓ ℓ′ fin ch ch′ often P P′ isP isP′ θ₀ θ₁ = ≤-antisym
      (below-cross ρ ℓ ℓ′ fin ch ch′ often {P} {P′} isP isP′ θ₀ θ₁)
      (below-cross ρ ℓ ℓ′ fin ch ch′ often {P} {P′} isP isP′ θ₁ θ₀)
