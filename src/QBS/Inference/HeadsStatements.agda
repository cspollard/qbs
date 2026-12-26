{-# OPTIONS --safe --without-K #-}

-- What an embedding is sufficient for, by what its head learns: statements, as types (plan 07, "What the head learns").
-- Data x ∈ D have independent likelihoods L x (θ, ψ), θ of interest and ψ a nuisance; `lik xs` is their product.  The
-- embedding enters only through the relation R xs ys, "xs and ys have equal size and equal embeddings", which is
-- `Updatable`: it survives adding the same data to both.  A pool in any commutative monoid is (`MonoidPool`).
-- A head removes ψ by a functional E θ of the likelihood at θ (`reduce`), which is `Sublinear`; the two examples are
--   * the integral against a nuisance prior ρ(θ): the marginal posterior of θ (`IntegralSublinear`);
--   * the supremum: the profile likelihood ratio (`SupSublinear`).
-- The statements, each a type here and a proof in `Heads*`:
--   * `FullHead`: the exact posterior of all parameters, for one prior, gives equal likelihood ratios, at the same size;
--   * `PeakRatio`: if `reduce E` has equal ratios for two data sets, each with m copies of Z, for infinitely many m, then the
--     likelihood ratios agree between the points (θ₀, ψ₀) and (θ₁, ψ₁) where Z peaks (`Peak`);
--   * `HeadLinked`: a head exact at every size ≥ N₀ gives equal likelihood ratios between any two points that are `Joined`
--     through data sets that peak at both;  `PosteriorHead`, `ProfileHead`: for the two examples;
--   * `AllHeads`: if all points are joined, the likelihoods are proportional, so the embedding is sufficient for (θ, ψ), under
--     every prior, for the profile, and in the sense of Fisher and Neyman (`Factorises`).
-- No topology is assumed: 𝒩 θ ψ V says that V is a neighbourhood of ψ, and may be any family for which the likelihoods
-- are `ContinuousAt`; `Discrete` is one (`DiscreteContinuous`, `DiscretePeak`).
module QBS.Inference.HeadsStatements where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; _++_; length; foldr)
open import Data.Nat.Base using (ℕ) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; _<_) renaming (_≤_ to _≤ℚ_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Relation.Nullary.Negation.Core using (¬_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)

module HeadsStatements (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 1#)
  open Weights lem using (WQ; constW)
  open Bounded A using (Bnd)
  open SignedLog lem₁ using (PosQ)
  open SFinite lem using (module C; XW; TQ; _≈ᴹ_; ∫ᴹ)
  open SFiniteIncl lem using (ιPre)
  open SFiniteNorm lem using (massP; normPre)
  open SFiniteReweight lem using (reweightPre; mulH)
  open SFiniteStrong lem using (fixH)
  open CondIID lem₁ using (jointM)
  open NuisanceStatements lem₁
  open C using (Pre)
  open Cut using (mem)
  open Hom

  ----------------------------------------------------------------------------
  -- one prior: from posteriors to likelihood ratios

  -- 1/mass exists, so the posterior is defined
  Normalisable : ∀ {X : QBS S} → Pre (XW X) → Set₁
  Normalisable {X} p = Σ Cut (λ n → massP {X} p * n ≈ 1#)

  SamePosterior : ∀ {X : QBS S} → Pre (XW X) → Hom S X WQ → Hom S X WQ → Set₁
  SamePosterior {X} μ v w = ∀ n n′ (hn : massP {X} (reweightPre {X} v μ) * n ≈ 1#)
    (hn′ : massP {X} (reweightPre {X} w μ) * n′ ≈ 1#) →
    _≈ᴹ_ {X} (ιPre {X} (normPre {X} (reweightPre {X} v μ) n hn)) (ιPre {X} (normPre {X} (reweightPre {X} w μ) n′ hn′))

  -- μ charges the points where v > a and w ≤ b, for all a < v x and b > w x.  True if μ has full support and v, w are continuous
  Seen : ∀ {X : QBS S} → Pre (XW X) → Hom S X WQ → Hom S X WQ → Pt X → Set₁
  Seen {X} μ v w x = ∀ a b₀ b → mem (map v ⟨$⟩ x) a → ¬ mem (map w ⟨$⟩ x) b₀ → b₀ < b →
    Σ (Hom S X WQ) (λ U → (∀ y → map U ⟨$⟩ y ≤ 1#) ×
      (∀ y → PosQ (map U ⟨$⟩ y) → mem (map v ⟨$⟩ y) a × ¬ mem (map w ⟨$⟩ y) b) × PosQ (∫ᴹ {X} μ U))

  Atom : ∀ {X : QBS S} → (Hom S X WQ → Cut) → Pt X → Set₁
  Atom {X} E x = Σ Cut (λ c → PosQ c × (∀ U → c * (map U ⟨$⟩ x) ≤ E U))

  AtomSeen : Set (lsuc (lsuc 0ℓ))
  AtomSeen = ∀ {X : QBS S} (μ : Pre (XW X)) x → Atom {X} (∫ᴹ {X} μ) x → ∀ v w → Seen {X} μ v w x

  FullHead : Set (lsuc (lsuc 0ℓ))
  FullHead = ∀ {X : QBS S} (μ : Pre (XW X)) v w → Normalisable {X} (reweightPre {X} v μ) → Normalisable {X} (reweightPre {X} w μ) →
    SamePosterior {X} μ v w → (∀ x → Seen {X} μ v w x) → (∀ x → Seen {X} μ w v x) → SameRatio (map v ⟨$⟩_) (map w ⟨$⟩_)

  -- equal ratios everywhere, with one point where both are in (0, ∞)
  RatioProportional : Set (lsuc (lsuc 0ℓ))
  RatioProportional = ∀ {X : QBS S} (v w : Hom S X WQ) x₀ → Positive (map v ⟨$⟩ x₀) → Positive (map w ⟨$⟩ x₀) →
    SameRatio (map v ⟨$⟩_) (map w ⟨$⟩_) → Proportional {X} v w

  ----------------------------------------------------------------------------
  -- removing ψ by a sublinear functional

  Sublinear : ∀ {X : QBS S} → (Hom S X WQ → Cut) → Set₁
  Sublinear {X} E =
    (∀ f g h → (∀ x → map h ⟨$⟩ x ≤ (map f ⟨$⟩ x) + (map g ⟨$⟩ x)) → E h ≤ E f + E g) ×
    (∀ c f h → (∀ x → map h ⟨$⟩ x ≈ c * (map f ⟨$⟩ x)) → E h ≈ c * E f)

  IntegralSublinear : Set (lsuc (lsuc 0ℓ))
  IntegralSublinear = ∀ {X : QBS S} (p : Pre (XW X)) → Sublinear {X} (∫ᴹ {X} p)

  IsSupremum : ∀ {X : QBS S} → (Hom S X WQ → Cut) → Set₁
  IsSupremum {X} E = ∀ f → IsSup (map f ⟨$⟩_) (E f)

  SupSublinear : Set (lsuc (lsuc 0ℓ))
  SupSublinear = ∀ {X : QBS S} → Σ (Hom S X WQ → Cut) (IsSupremum {X}) ×
    (∀ E → IsSupremum {X} E → Sublinear {X} E × (∀ x → Atom {X} E x))

  module _ {Θ Ψ : QBS S} where
    private
      ΘΨ = _×Q_ S Θ Ψ

    -- the likelihood at θ, as a function of ψ
    at : Lik {Θ} {Ψ} → Pt Θ → Hom S Ψ WQ
    at ℓ θ = fixH {Θ} {Ψ} θ ℓ

    Elim : Set₁
    Elim = Pt Θ → Hom S Ψ WQ → Cut

    reduce : Elim → Lik {Θ} {Ψ} → Pt Θ → Cut
    reduce E ℓ θ = E θ (at ℓ θ)

    Nbhds : Set₂
    Nbhds = Pt Θ → Pt Ψ → (Pt Ψ → Set) → Set₁

    ContinuousAt : Nbhds → Lik {Θ} {Ψ} → Pt ΘΨ → Set₁
    ContinuousAt 𝒩 ℓ (θ , ψ) = ∀ a b₀ b → mem (map ℓ ⟨$⟩ (θ , ψ)) a → ¬ mem (map ℓ ⟨$⟩ (θ , ψ)) b₀ → b₀ < b →
      Σ (Pt Ψ → Set) (λ V → 𝒩 θ ψ V × (∀ ψ′ → V ψ′ → mem (map ℓ ⟨$⟩ (θ , ψ′)) a × ¬ mem (map ℓ ⟨$⟩ (θ , ψ′)) b))

    -- f > s on a set that E charges
    Reaches : (Hom S Ψ WQ → Cut) → Hom S Ψ WQ → ℚᵘ → Set₁
    Reaches E f s = Σ (Hom S Ψ WQ) (λ U → (∀ ψ → map U ⟨$⟩ ψ ≤ 1#) × (∀ ψ → PosQ (map U ⟨$⟩ ψ) → mem (map f ⟨$⟩ ψ) s) × PosQ (E U))

    -- ℓ(θ, ·) has a well-separated maximum at ψ: outside each neighbourhood it is ≤ r, below a value s that it reaches
    Peak : Nbhds → Elim → Lik {Θ} {Ψ} → Pt ΘΨ → Set₁
    Peak 𝒩 E ℓ (θ , ψ) = ∀ V → 𝒩 θ ψ V → Σ ℚᵘ (λ r → Σ ℚᵘ (λ s → 0ℚᵘ ≤ℚ r × r < s ×
      (∀ ψ′ → mem (map ℓ ⟨$⟩ (θ , ψ′)) r → V ψ′) × Reaches (E θ) (at ℓ θ) s))

    EventuallyFinite : Elim → Lik {Θ} {Ψ} → Lik {Θ} {Ψ} → Pt Θ → Set₁
    EventuallyFinite E ℓZ ℓ θ = Σ ℕ (λ m₀ → ∀ m → m₀ ≤ℕ m → Bnd (reduce E (mulH {ΘΨ} ℓ (pow {ΘΨ} m ℓZ)) θ))

    PeakRatio : Set₂
    PeakRatio = ∀ (𝒩 : Nbhds) (E : Elim) → (∀ θ → Sublinear {Ψ} (E θ)) → ∀ (ℓ ℓ′ ℓZ : Lik {Θ} {Ψ}) θ₀ ψ₀ θ₁ ψ₁ →
      let Good = λ θ ψ → Peak 𝒩 E ℓZ (θ , ψ) × EventuallyFinite E ℓZ (constW {ΘΨ} 1#) θ ×
            (ContinuousAt 𝒩 ℓ (θ , ψ) × Bnd (map ℓ ⟨$⟩ (θ , ψ)) × EventuallyFinite E ℓZ ℓ θ) ×
            (ContinuousAt 𝒩 ℓ′ (θ , ψ) × Bnd (map ℓ′ ⟨$⟩ (θ , ψ)) × EventuallyFinite E ℓZ ℓ′ θ)
          with-Z = λ l m → reduce E (mulH {ΘΨ} l (pow {ΘΨ} m ℓZ))
      in Good θ₀ ψ₀ → Good θ₁ ψ₁ →
      (∀ M → Σ ℕ (λ m → M ≤ℕ m × with-Z ℓ m θ₀ * with-Z ℓ′ m θ₁ ≈ with-Z ℓ m θ₁ * with-Z ℓ′ m θ₀)) →
      (map ℓ ⟨$⟩ (θ₀ , ψ₀)) * (map ℓ′ ⟨$⟩ (θ₁ , ψ₁)) ≈ (map ℓ ⟨$⟩ (θ₁ , ψ₁)) * (map ℓ′ ⟨$⟩ (θ₀ , ψ₀))

    --------------------------------------------------------------------------
    -- the discrete neighbourhoods: every set that contains ψ

    Discrete : Nbhds
    Discrete θ ψ V = V ψ × (∀ {x y} → Setoid._≈_ (QBS.Carrier Ψ) x y → V x → V y)

    DiscreteContinuous : Set₁
    DiscreteContinuous = ∀ ℓ p → ContinuousAt Discrete ℓ p

    DiscretePeak : Set₁
    DiscretePeak = ∀ (E : Elim) ℓ θ ψ r s → Sublinear {Ψ} (E θ) → Atom {Ψ} (E θ) ψ → 0ℚᵘ ≤ℚ r → r < s → mem (map ℓ ⟨$⟩ (θ , ψ)) s →
      (∀ ψ′ → mem (map ℓ ⟨$⟩ (θ , ψ′)) r → Setoid._≈_ (QBS.Carrier Ψ) ψ ψ′) → Peak Discrete E ℓ (θ , ψ)

    --------------------------------------------------------------------------
    -- data sets and embeddings

    module _ {δ : Level} {D : Set δ} (L : D → Lik {Θ} {Ψ}) where

      lik : List D → Lik {Θ} {Ψ}
      lik = foldr (λ x ℓ → mulH {ΘΨ} (L x) ℓ) (constW {ΘΨ} 1#)

      Updatable : ∀ {r} → (List D → List D → Set r) → Set (δ ⊔ r)
      Updatable R = (∀ {xs ys} → R xs ys → length xs ≡ length ys) × (∀ {xs ys} zs → R xs ys → R (xs ++ zs) (ys ++ zs))

      -- some data set peaks at both points
      Link : Nbhds → Elim → Pt ΘΨ → Pt ΘΨ → Set (δ ⊔ lsuc 0ℓ)
      Link 𝒩 E p q = Σ (List D) (λ zs → 1 ≤ℕ length zs × Peak 𝒩 E (lik zs) p × Peak 𝒩 E (lik zs) q)

      Joined : Nbhds → Elim → Pt ΘΨ → Pt ΘΨ → Set (δ ⊔ lsuc 0ℓ)
      Joined 𝒩 E = Star (Link 𝒩 E)

      Regular : Nbhds → Set (δ ⊔ lsuc 0ℓ)
      Regular 𝒩 = (∀ x p → Positive (map (L x) ⟨$⟩ p)) × (∀ xs p → ContinuousAt 𝒩 (lik xs) p)

      module _ {r : Level} (R : List D → List D → Set r) (N₀ : ℕ) where

        -- equal embeddings give equal likelihood ratios between joined points
        SufficientOnJoined : Nbhds → Elim → Set (δ ⊔ r ⊔ lsuc 0ℓ)
        SufficientOnJoined 𝒩 E = ∀ xs ys → R xs ys → ∀ p q → Joined 𝒩 E p q →
          (map (lik xs) ⟨$⟩ p) * (map (lik ys) ⟨$⟩ q) ≈ (map (lik xs) ⟨$⟩ q) * (map (lik ys) ⟨$⟩ p)

        HeadLinked : Set (δ ⊔ r ⊔ lsuc (lsuc 0ℓ))
        HeadLinked = Updatable R → ∀ (𝒩 : Nbhds) (E : Elim) → (∀ θ → Sublinear {Ψ} (E θ)) → Regular 𝒩 →
          (∀ xs θ → N₀ ≤ℕ length xs → Bnd (reduce E (lik xs) θ)) →
          (∀ xs ys → R xs ys → N₀ ≤ℕ length xs → SameRatio (reduce E (lik xs)) (reduce E (lik ys))) →
          SufficientOnJoined 𝒩 E

        integralE : Hom S Θ (TQ Ψ) → Elim
        integralE ρ θ = ∫ᴹ {Ψ} (map ρ ⟨$⟩ θ)

        -- the head learns the marginal posterior of θ, for the prior π ⋉ ρ, at every size ≥ N₀
        ExactPosterior : Pre (XW Θ) → Hom S Θ (TQ Ψ) → Set (δ ⊔ r ⊔ lsuc 0ℓ)
        ExactPosterior π ρ =
          (∀ xs → N₀ ≤ℕ length xs → Normalisable {Θ} (marginalPosterior {Θ} {Ψ} (jointM {Θ} {Ψ} π ρ) (lik xs))) ×
          (∀ xs θ → N₀ ≤ℕ length xs → Bnd (marg {Θ} {Ψ} ρ (lik xs) θ)) ×
          (∀ xs ys θ → N₀ ≤ℕ length xs → N₀ ≤ℕ length ys →
            Seen {Θ} π (marginalLik {Θ} {Ψ} ρ (lik xs)) (marginalLik {Θ} {Ψ} ρ (lik ys)) θ) ×
          (∀ xs ys → R xs ys → N₀ ≤ℕ length xs → SameMarginal {Θ} {Ψ} (jointM {Θ} {Ψ} π ρ) (lik xs) (lik ys))

        PosteriorHead : Set (δ ⊔ r ⊔ lsuc (lsuc 0ℓ))
        PosteriorHead = Updatable R → ∀ (𝒩 : Nbhds) π ρ → Regular 𝒩 → ExactPosterior π ρ → SufficientOnJoined 𝒩 (integralE ρ)

        -- the head learns the profile likelihood ratio at every size ≥ N₀
        ExactProfile : Set (δ ⊔ r ⊔ lsuc 0ℓ)
        ExactProfile = (∀ xs P θ → N₀ ≤ℕ length xs → IsProfile {Θ} {Ψ} (lik xs) P → Bnd (P θ)) ×
          (∀ xs ys → R xs ys → N₀ ≤ℕ length xs → SameProfile {Θ} {Ψ} (lik xs) (lik ys))

        ProfileHead : Set (δ ⊔ r ⊔ lsuc (lsuc 0ℓ))
        ProfileHead = Updatable R → ∀ (𝒩 : Nbhds) (E : Elim) → (∀ θ → IsSupremum {Ψ} (E θ)) → Regular 𝒩 → ExactProfile →
          SufficientOnJoined 𝒩 E

        ----------------------------------------------------------------------
        -- all points joined: sufficient in every sense

        -- lik xs p = g xs p · h xs, where g depends on xs through the embedding only
        Factorises : Set (δ ⊔ r ⊔ lsuc 0ℓ)
        Factorises = Σ (List D → Pt ΘΨ → Cut) (λ g → Σ (List D → Cut) (λ h →
          (∀ {xs ys} → R xs ys → ∀ p → g xs p ≈ g ys p) × (∀ xs p → map (lik xs) ⟨$⟩ p ≈ g xs p * h xs)))

        SufficientEverySense : Set (δ ⊔ r ⊔ lsuc 0ℓ)
        SufficientEverySense = (∀ xs ys → R xs ys → Proportional {ΘΨ} (lik xs) (lik ys) ×
            (∀ μ → SameMarginal {Θ} {Ψ} μ (lik xs) (lik ys)) × SameProfile {Θ} {Ψ} (lik xs) (lik ys)) × Factorises

        AllHeads : Set (δ ⊔ r ⊔ lsuc (lsuc 0ℓ))
        AllHeads = ∀ (𝒩 : Nbhds) (E : Elim) → Pt ΘΨ → Regular 𝒩 → SufficientOnJoined 𝒩 E → (∀ p q → Joined 𝒩 E p q) →
          SufficientEverySense

      -- a pool in a commutative monoid, with the size
      MonoidPool : ∀ {c ℓ} (M : CommutativeMonoid c ℓ) → (D → CommutativeMonoid.Carrier M) → Set (δ ⊔ ℓ)
      MonoidPool M t = Updatable (λ xs ys → length xs ≡ length ys × pool xs ≈ₘ pool ys)
        where
          open CommutativeMonoid M using (_∙_; ε) renaming (_≈_ to _≈ₘ_)
          pool = foldr (λ x m → t x ∙ m) ε
