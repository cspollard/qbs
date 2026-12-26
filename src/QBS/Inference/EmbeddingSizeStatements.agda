{-# OPTIONS --safe --without-K #-}

-- How large an embedding must be: statements, as types (plan 07, items 83–86, "How large must the embedding be?").
-- N independent data x ∈ D have log-likelihoods s x : SgT Θ, finite at every θ, and `loglik xs` is their sum.  A prior is any
-- s-finite measure μ on Θ, and the posterior is μ reweighted by e^{loglik xs} and normalised.
--   * `Within f g e`: |f − g| ≤ e at every point;
--   * `CoshBound e c`: cosh²(e) ≤ e^c, as (e^e + e^{−e})² ≤ 4 e^c.  `CoshSquare` says that c = e² will do; it is proved outside
--     `src/`, with `agda-reals`;
--   * `KLWithin h f g c`: e^g · h has a mass in (0, ∞), both measures have a normaliser, and for all normalisers
--     KL(P ‖ Q) ≤ c and KL(Q ‖ P) ≤ c, for P and Q the normalised e^f · h and e^g · h;
--   * `QuadraticKL`: |f − g| ≤ e and `CoshBound e c` give `KLWithin h f g c`;
--   * `Separated w a T b ε`: s x θ is within ε of a(θ) + b(x) + Σⱼ wⱼ(θ) Tⱼ(x), for an embedding T : D → Sgᵏ;
--   * `head w a N z` = N a + ⟨w, z⟩, a function of θ and of the pool z = Σᵢ T(xᵢ);
--   * `SeparatedPosterior`: then the posterior from the head is within the bound for e = Nε of the true one, for every N;
--   * `Covers pt ε`: every θ has a point pt j with |s x θ − s x (pt j)| ≤ ε for all x;  `atPoints pt x` is the embedding
--     (s x (pt j))ⱼ;
--   * `CoverSufficient`: data sets of size N with equal pools of `atPoints pt` have posteriors within the bound for e = 2Nε;
--   * `Chooses w pt ε`: w(θ) is the indicator of one j for which pt j is within ε of θ, so the choice is measurable;
--     `ChoiceSeparated`: then `atPoints pt` is `Separated`, with a = 0 and b = 0.
-- The number k of outputs is the number of points; nothing is said about the dimension of the data.
module QBS.Inference.EmbeddingSizeStatements where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≢_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SgMoments using (module SgMoments)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.Weights using (module Weights)

module EmbeddingSizeStatements (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 1#)
  open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 0S; 1S; signedRing)
  open SignedOrder A using (_≤S_)
  open SgLinAlg signedRing using (Vec; _·_; _≈V_)
  open ExpFamAlg signedRing using (sumV; scaleA)
  open Weights lem using (WQ)
  open SignedTest lem₁ using (SgT; FinT; FinTs)
  open SignedLog lem₁ using (PosQ)
  open SignedInf lem₁ using (ι∞; _≤∞_)
  open SFinite lem using (module C; XW; ∫ᴹ; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (reweightPre)
  open SFiniteSum lem using (scalePre)
  open Entropy lem₁ using (densPre)
  open KLDiv lem₁ using (KLInt; KL)
  open ExpWeight lem₁ using (expW; expWT; atSg)
  open SgMoments lem₁ using (sumT)
  open QBS

  ----------------------------------------------------------------------------
  -- two log-likelihoods that are close

  Within : ∀ {X : QBS S} (f g : SgT X) → FinT f → FinT g → Sg → Set₁
  Within f g ff fg e = ∀ x → (atSg f ff x ≤S atSg g fg x +S e) × (atSg g fg x ≤S atSg f ff x +S e)

  CoshBound : Sg → Sg → Set₁
  CoshBound e c = (expW e + expW (-S e)) * (expW e + expW (-S e)) ≤ ((1# + 1#) * (1# + 1#)) * expW c

  CoshSquare : Set₁
  CoshSquare = ∀ e → CoshBound e (e *S e)

  -- KL(P ‖ Q) ≤ c, for some density of P against Q
  KLBound : ∀ {X : QBS S} → Pre (XW X) → Pre (XW X) → Sg → Set₁
  KLBound {X} P Q c = Σ (Hom S X WQ) (λ p → _≈ᴹ_ {X} (densPre Q p) P × Σ (KLInt Q p) (λ i → KL Q p i ≤∞ ι∞ c))

  module _ {X : QBS S} (h : Pre (XW X)) where

    mass : SgT X → Cut
    mass f = ∫ᴹ {X} h (expWT f)

    normal : SgT X → Cut → Pre (XW X)
    normal f n = scalePre n (reweightPre {X} (expWT f) h)

    KLWithin : SgT X → SgT X → Sg → Set₁
    KLWithin f g c = (PosQ (mass g) × BndQ (mass g)) ×
      (Σ Cut (λ n → mass f * n ≈ 1#) × Σ Cut (λ n → mass g * n ≈ 1#)) ×
      (∀ nf ng → mass f * nf ≈ 1# → mass g * ng ≈ 1# →
        KLBound (normal f nf) (normal g ng) c × KLBound (normal g ng) (normal f nf) c)

  QuadraticKL : Set (lsuc (lsuc 0ℓ))
  QuadraticKL = ∀ {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) e c →
    CoshBound e c → Within f g ff fg e → PosQ (mass h f) → BndQ (mass h f) → KLWithin h f g c

  ----------------------------------------------------------------------------
  -- data

  module _ {δ : Level} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

    -- log p(x | θ)
    at : D → ∣ Θ ∣ → Sg
    at x θ = atSg (s x) (fin x) θ

    loglik : ∀ {N} → (Fin N → D) → SgT Θ
    loglik {N} xs = sumT N (λ i → s (xs i))

    module _ {k : ℕ} (w : Fin k → SgT Θ) (a : SgT Θ) (fw : FinTs w) (fa : FinT a) where

      weightsAt : ∣ Θ ∣ → Vec k
      weightsAt θ j = atSg (w j) (fw j) θ

      Separated : (D → Vec k) → (D → Sg) → Sg → Set (δ ⊔ lsuc 0ℓ)
      Separated T b ε = ∀ x θ → let t = (atSg a fa θ +S b x) +S (weightsAt θ · T x)
        in (at x θ ≤S t +S ε) × (t ≤S at x θ +S ε)

      -- g is N a + ⟨w, z⟩
      IsHead : ℕ → Vec k → (g : SgT Θ) → FinT g → Set₁
      IsHead N z g fg = ∀ θ → atSg g fg θ ≃ scaleA N (atSg a fa θ) +S (weightsAt θ · z)

      HeadExists : Set₁
      HeadExists = ∀ N z → Σ (SgT Θ) (λ g → Σ (FinT g) (IsHead N z g))

      SeparatedPosterior : Set (δ ⊔ lsuc 0ℓ)
      SeparatedPosterior = ∀ T b ε → Separated T b ε → ∀ {N} c → CoshBound (scaleA N ε) c → ∀ (xs : Fin N → D) g fg →
        IsHead N (sumV (λ i → T (xs i))) g fg → ∀ (μ : Pre (XW Θ)) → PosQ (mass μ (loglik xs)) → BndQ (mass μ (loglik xs)) →
        KLWithin μ (loglik xs) g c

    module _ {k : ℕ} (pt : Fin k → ∣ Θ ∣) (ε : Sg) where

      atPoints : D → Vec k
      atPoints x j = at x (pt j)

      Near : ∣ Θ ∣ → Fin k → Set (δ ⊔ lsuc 0ℓ)
      Near θ j = ∀ x → (at x θ ≤S at x (pt j) +S ε) × (at x (pt j) ≤S at x θ +S ε)

      Covers : Set (δ ⊔ lsuc 0ℓ)
      Covers = ∀ θ → Σ (Fin k) (Near θ)

      CoverSufficient : Set (δ ⊔ lsuc 0ℓ)
      CoverSufficient = Covers → ∀ {N} c → CoshBound (scaleA N ε +S scaleA N ε) c → ∀ (xs ys : Fin N → D) →
        sumV (λ i → atPoints (xs i)) ≈V sumV (λ i → atPoints (ys i)) →
        ∀ (μ : Pre (XW Θ)) → PosQ (mass μ (loglik xs)) → BndQ (mass μ (loglik xs)) → KLWithin μ (loglik xs) (loglik ys) c

      Chooses : (w : Fin k → SgT Θ) → FinTs w → Set (δ ⊔ lsuc 0ℓ)
      Chooses w fw = ∀ θ → Σ (Fin k) (λ j → Near θ j × (atSg (w j) (fw j) θ ≃ 1S) × (∀ i → i ≢ j → atSg (w i) (fw i) θ ≃ 0S))

      ChoiceSeparated : Set (δ ⊔ lsuc 0ℓ)
      ChoiceSeparated = ∀ w (fw : FinTs w) (a : SgT Θ) (fa : FinT a) → (∀ θ → atSg a fa θ ≃ 0S) → Chooses w fw →
        Separated w a fw fa atPoints (λ _ → 0S) ε
