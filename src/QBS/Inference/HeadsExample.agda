{-# OPTIONS --safe --without-K #-}

-- An instance of every hypothesis of `PosteriorHead` and `AllHeads`, with a nuisance that matters (plan 07, "What the head
-- learns"), so those hypotheses are consistent.  Θ = Ψ = [0, ∞], and everything depends on θ and ψ through the class [1 ≤ ·].
-- A datum is a bit; in the classes (θ, ψ) = (0,0), (0,1), (1,0), (1,1) the likelihood of `true` is 1, 2, 3, 4 and that of
-- `false` is 4, 3, 2, 1.  The embedding is the number of `true`s, pooled in (ℕ, +); π and ρ(θ) are δ₀ + δ₁; a neighbourhood
-- of ψ is a set containing the class of ψ.
--   * `joined`: all points are joined, through the data sets [true], [false] and [true, false];
--   * `exact`: the posterior of θ is exact at every size (`ExactPosterior`);
--   * `sufficient`: hence, by `posterior-head` and `all-heads`, the embedding is sufficient in every sense;
--   * `nuisance-matters`: the likelihood of `true` differs between the two classes of ψ.
-- Route: a `Peak` is a gap between the two values of a product of weights (`Gap`), reached on the indicator of a class of ψ.
-- [true, false] peaks at ψ = 1 for θ = 0 and at ψ = 0 for θ = 1.  Equal size and pool give equal likelihoods, hence equal
-- marginal posteriors (`Nuisance.joint-marginal`); π has an atom in each class (`HeadsPrior.atom-seen`).
module QBS.Inference.HeadsExample where

open import Data.Bool.Base using (Bool; true; false; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; length; foldr)
open import Data.Nat.Base using (ℕ; suc; s≤s; z≤n) renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; mkℚᵘ; 0ℚᵘ; 1ℚᵘ; ½; _<_; _≤_; _*_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Integer.Base using (+_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (Star; ε; _◅_; _◅◅_; reverse)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (from-yes)

open import QBS.Core
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.BoolQ using (module BoolOn)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; ⊕-inl)
open import QBS.Analysis.LowerInverse using (invC)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Meas using (module Meas)
open import QBS.Borel.Core using (compl)
open import QBS.Analysis.RationalLemmas using (<-irrefl; ≃-refl; <-trans; <-≤; 0<1; 0<½; nat; nat-nonneg; nat-mono)
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Intervals using (module Intervals)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.PosteriorContrast using (module PosteriorContrast)
open import QBS.Inference.NuisanceProfileAlg using (powC; below-mul; mem-mul)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.Heads using (module Heads)
open Cut
open _⊑_

-- the weights of the two data values in the four classes
weight : Bool → Bool → Bool → ℕ
weight true false false = 1
weight true false true = 2
weight true true false = 3
weight true true true = 4
weight false false false = 4
weight false false true = 3
weight false true false = 2
weight false true true = 1

bit : Bool → ℕ
bit true = 1
bit false = 0

falses : List Bool → ℕ
falses [] = 0
falses (true ∷ xs) = falses xs
falses (false ∷ xs) = suc (falses xs)

count : List Bool → ℕ
count = foldr (λ x m → bit x +ℕ m) 0

size : ∀ xs → count xs +ℕ falses xs ≡ length xs
size [] = ≡.refl
size (true ∷ xs) = ≡.cong suc (size xs)
size (false ∷ xs) = ≡.trans (ℕP.+-suc (count xs) (falses xs)) (≡.cong suc (size xs))

module HeadsExample (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using ( _≈_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; +-identityʳ; +-identityˡ; *-assoc; *-comm
          ; *-identityˡ; *-identityʳ; zeroˡ; ≤-trans; ≤-reflexive )
    renaming (_≤_ to _≤Ω_; _*_ to _·_)
  open Weights lem using (WQ; constW)
  open Bounded A using (finite)
  open SignedLog lem₁ using (PosQ; PosQ-one)
  open MonusAlg lem₁ using (rat-bnd)
  open LebesgueShiftAlg lem using (bnd-rat)
  open Meas lem using (Meas-⊕)
  open Intervals lem using (Ge; Ge-resp; ge-borel; indH; tv; tv-in; tv-out)
  open SFinite lem using (XW; TQ; ∫ᴹ; module C)
  open SFiniteStrong lem using (fixH)
  open SFiniteReweight lem using (mulH; reweightPre; ∫ᴹ-reweight)
  open SFiniteNorm lem using (massP; massP-cong; inv-ok; inv-resp)
  open CondIID lem₁ using (jointM)
  open PosteriorContrast lem₁ using (pairPrior; ∫-pairPrior)
  open Nuisance lem₁ using (marg-at; marginal-density; joint-marginal)
  open NuisanceStatements lem₁
  open HeadsStatements lem₁
  open HeadsPrior lem₁ using (atom-seen)
  open Heads lem₁ using (monoid-pool; posterior-head; all-heads)
  open C using (Pre)
  open Hom

  private
    W² = _×Q_ S WQ WQ

    Class : Cut → Set
    Class x = Ge 1# x ⊎ (Ge 1# x → ⊥)

    bool-of : ∀ {x} → Class x → Bool
    bool-of (inj₁ _) = true
    bool-of (inj₂ _) = false

    cls : Cut → Bool
    cls x = bool-of (lem (Ge 1# x))

    rep : Bool → Cut
    rep false = 0#
    rep true = 1#

    ¬1≤0 : Ge 1# 0# → ⊥
    ¬1≤0 g = <-irrefl ≃-refl (g 0ℚᵘ 0<1)

    cls-rep : ∀ i → cls (rep i) ≡ i
    cls-rep false = pick (lem (Ge 1# 0#))
      where
        pick : (d : Class 0#) → bool-of d ≡ false
        pick (inj₁ g) = ⊥-elim (¬1≤0 g)
        pick (inj₂ _) = ≡.refl
    cls-rep true = pick (lem (Ge 1# 1#))
      where
        pick : (d : Class 1#) → bool-of d ≡ true
        pick (inj₁ _) = ≡.refl
        pick (inj₂ n) = ⊥-elim (n (λ q m → m))

    plusH : ∀ {X : QBS S} → Hom S X WQ → Hom S X WQ → Hom S X WQ
    plusH f g = record
      { map = record { to = λ x → (map f ⟨$⟩ x) + (map g ⟨$⟩ x)
                     ; cong = λ e → +-cong (Func.cong (map f) e) (Func.cong (map g) e) }
      ; map-random = λ {γ} mγ → Meas-⊕ {λ r → map f ⟨$⟩ (γ ⟨$⟩ r)} {λ r → map g ⟨$⟩ (γ ⟨$⟩ r)}
          (map-random f {γ} mγ) (map-random g {γ} mγ) }

    atLeast below : Hom S WQ WQ
    atLeast = indH (λ x → Ge 1# x) (λ {x} {y} e → Ge-resp {1#} {x} {y} e) (λ m → ge-borel 1# m)
    below = indH (λ x → Ge 1# x → ⊥) (λ {x} {y} e n g → n (Ge-resp {1#} {y} {x} (sym e) g)) (λ m → compl (ge-borel 1# m))

    -- a on the class 0, b on the class 1
    choose : Cut → Cut → Bool → Cut
    choose a b false = a
    choose a b true = b

    byClass : ∀ {X : QBS S} → Hom S X WQ → Hom S X WQ → Hom S X WQ → Hom S X WQ
    byClass {X} c f g = plusH (mulH {X} (_∘H_ S below c) f) (mulH {X} (_∘H_ S atLeast c) g)

    byClass-at : ∀ {X : QBS S} (c f g : Hom S X WQ) x →
      map (byClass c f g) ⟨$⟩ x ≈ choose (map f ⟨$⟩ x) (map g ⟨$⟩ x) (cls (map c ⟨$⟩ x))
    byClass-at c f g x = pick (lem (Ge 1# (map c ⟨$⟩ x)))
      where
        z = map c ⟨$⟩ x
        a = map f ⟨$⟩ x
        b = map g ⟨$⟩ x
        pick : (d : Class z) → (map below ⟨$⟩ z) · a + (map atLeast ⟨$⟩ z) · b ≈ choose a b (bool-of d)
        pick (inj₁ h) = trans (+-cong (trans (*-cong (tv-out (λ n → n h)) refl) (zeroˡ _))
          (trans (*-cong (tv-in h) refl) (*-identityˡ _))) (+-identityˡ _)
        pick (inj₂ n) = trans (+-cong (trans (*-cong (tv-in n) refl) (*-identityˡ _))
          (trans (*-cong (tv-out n) refl) (zeroˡ _))) (+-identityʳ _)

    w : Bool → Bool → Bool → Cut
    w d i j = ratC (nat (weight d i j))

    row : Bool → Bool → Hom S WQ WQ
    row d i = byClass (idH S) (constW {WQ} (w d i false)) (constW {WQ} (w d i true))

  L : Bool → Lik {WQ} {WQ}
  L d = byClass (fstQ S) (_∘H_ S (row d false) (sndQ S)) (_∘H_ S (row d true) (sndQ S))

  private
    Lk : List Bool → Lik {WQ} {WQ}
    Lk = lik {WQ} {WQ} L

    L-at : ∀ d θ ψ → map (L d) ⟨$⟩ (θ , ψ) ≈ w d (cls θ) (cls ψ)
    L-at d θ ψ = trans (byClass-at (fstQ S) _ _ (θ , ψ)) (rows (cls θ))
      where
        inner : ∀ i → map (row d i) ⟨$⟩ ψ ≈ w d i (cls ψ)
        inner i = trans (byClass-at (idH S) _ _ ψ) (same (cls ψ))
          where same : ∀ j → choose (w d i false) (w d i true) j ≈ w d i j
                same false = refl
                same true = refl
        rows : ∀ i → choose (map (row d false) ⟨$⟩ ψ) (map (row d true) ⟨$⟩ ψ) i ≈ w d i (cls ψ)
        rows false = inner false
        rows true = inner true

    value : List Bool → Bool → Bool → Cut
    value xs i j = foldr (λ d c → w d i j · c) 1# xs

    lik-at : ∀ xs θ ψ → map (Lk xs) ⟨$⟩ (θ , ψ) ≈ value xs (cls θ) (cls ψ)
    lik-at [] θ ψ = refl
    lik-at (x ∷ xs) θ ψ = *-cong (L-at x θ ψ) (lik-at xs θ ψ)

  -- the likelihood depends on the nuisance
  nuisance-matters : map (L true) ⟨$⟩ (0# , 0#) ≈ map (L true) ⟨$⟩ (0# , 1#) → ⊥
  nuisance-matters e = no (ap (proj₂ two) (nat 1) (inj₁ (from-yes (nat 1 ℚP.<? nat 2))))
    where
      val-at : ∀ j → map (L true) ⟨$⟩ (0# , rep j) ≈ w true false j
      val-at j = trans (L-at true 0# (rep j)) (≡.subst₂ (λ i k → w true i k ≈ w true false j)
        (≡.sym (cls-rep false)) (≡.sym (cls-rep j)) refl)
      two : w true false false ≈ w true false true
      two = trans (sym (val-at false)) (trans e (val-at true))
      no : mem (w true false false) (nat 1) → ⊥
      no (inj₁ h) = <-irrefl ≃-refl h
      no (inj₂ h) = <-irrefl ≃-refl (<-trans h (from-yes (0ℚᵘ ℚP.<? nat 1)))

  ----------------------------------------------------------------------------
  -- all points joined

  𝒩 : Nbhds {WQ} {WQ}
  𝒩 θ ψ V = ∀ ψ′ → cls ψ′ ≡ cls ψ → V ψ′

  prior : Hom S WQ (TQ WQ)
  prior = BoolOn.constQ S {WQ} {TQ WQ} (pairPrior {WQ} 0# 1#)

  E : Elim {WQ} {WQ}
  E θ = ∫ᴹ {WQ} (map prior ⟨$⟩ θ)

  private
    ∫-two : ∀ (f : Hom S WQ WQ) → ∫ᴹ {WQ} (pairPrior {WQ} 0# 1#) f ≈ (map f ⟨$⟩ 0#) + (map f ⟨$⟩ 1#)
    ∫-two f = ∫-pairPrior {WQ} 0# 1# f

    -- the indicator of a class
    ind : Bool → Hom S WQ WQ
    ind false = below
    ind true = atLeast

    tv-≤1 : ∀ P → P ⊎ (P → ⊥) → tv P ≤Ω 1#
    tv-≤1 P (inj₁ p) = ≤-reflexive (tv-in p)
    tv-≤1 P (inj₂ n) = ≤-trans (≤-reflexive (tv-out n)) (OmegaSemiring.0-least A)

    ind-≤1 : ∀ j x → map (ind j) ⟨$⟩ x ≤Ω 1#
    ind-≤1 false x = tv-≤1 _ (lem _)
    ind-≤1 true x = tv-≤1 _ (lem _)

    tv-pos : ∀ P → P ⊎ (P → ⊥) → PosQ (tv P) → P
    tv-pos P (inj₁ p) _ = p
    tv-pos P (inj₂ n) (r , 0<r , mr) = ⊥-elim (<-irrefl ≃-refl (ℚP.<-trans 0<r (ap (≤-reflexive (tv-out n)) r mr)))

    ind-class : ∀ j x → PosQ (map (ind j) ⟨$⟩ x) → cls x ≡ j
    ind-class j x p = pick j (lem (Ge 1# x)) p
      where
        pick : ∀ j (d : Class x) → PosQ (map (ind j) ⟨$⟩ x) → bool-of d ≡ j
        pick false (inj₁ h) p = ⊥-elim (tv-pos _ (lem _) p h)
        pick false (inj₂ _) _ = ≡.refl
        pick true (inj₁ _) _ = ≡.refl
        pick true (inj₂ n) p = ⊥-elim (n (tv-pos _ (lem _) p))

    ind-one : ∀ j → map (ind j) ⟨$⟩ rep j ≈ 1#
    ind-one false = tv-in ¬1≤0
    ind-one true = tv-in (λ q m → m)

    ind-charged : ∀ j → PosQ (∫ᴹ {WQ} (pairPrior {WQ} 0# 1#) (ind j))
    ind-charged j = ½ , 0<½ , ap (≤-trans (≤-reflexive (sym (ind-one j))) (≤-trans (below-two j)
      (≤-reflexive (sym (∫-two (ind j)))))) ½ (from-yes (½ ℚP.<? 1ℚᵘ))
      where
        below-two : ∀ j → map (ind j) ⟨$⟩ rep j ≤Ω ((map (ind j) ⟨$⟩ 0#) + (map (ind j) ⟨$⟩ 1#))
        below-two false = OmegaSemiring.≤-+ʳ A
        below-two true = ≤-trans (OmegaSemiring.≤-+ʳ A) (≤-reflexive (+-comm _ _))

    -- x ≤ r < s, with s below y
    Gap : Cut → Cut → Set
    Gap x y = Σ ℚᵘ (λ r → Σ ℚᵘ (λ s → 0ℚᵘ ≤ r × r < s × (mem x r → ⊥) × mem y s))

    peak : ∀ zs θ ψ i j k → cls θ ≡ i → cls ψ ≡ j → (∀ j′ → j′ ≡ j ⊎ j′ ≡ k) → Gap (value zs i k) (value zs i j) →
      Peak {WQ} {WQ} 𝒩 E (Lk zs) (θ , ψ)
    peak zs θ ψ i j k ci cj two (r , s , 0≤r , r<s , no , yes) V nb =
      r , s , 0≤r , r<s , into , ind j , ind-≤1 j , reach , ind-charged j
      where
        val-at : ∀ ψ′ j′ → cls ψ′ ≡ j′ → map (Lk zs) ⟨$⟩ (θ , ψ′) ≈ value zs i j′
        val-at ψ′ j′ e = trans (lik-at zs θ ψ′) (≡.subst₂ (λ a b → value zs a b ≈ value zs i j′) (≡.sym ci) (≡.sym e) refl)
        into : ∀ ψ′ → mem (map (Lk zs) ⟨$⟩ (θ , ψ′)) r → V ψ′
        into ψ′ m = pick (two (cls ψ′))
          where
            pick : cls ψ′ ≡ j ⊎ cls ψ′ ≡ k → V ψ′
            pick (inj₁ e) = nb ψ′ (≡.trans e (≡.sym cj))
            pick (inj₂ e) = ⊥-elim (no (ap (proj₁ (val-at ψ′ k e)) r m))
        reach : ∀ ψ′ → PosQ (map (ind j) ⟨$⟩ ψ′) → mem (map (Lk zs) ⟨$⟩ (θ , ψ′)) s
        reach ψ′ p = ap (proj₂ (val-at ψ′ j (ind-class j ψ′ p))) s yes

    -- the gaps
    nat-≥1 : ∀ m → 1ℚᵘ ≤ nat (suc m)
    nat-≥1 m = nat-mono (s≤s z≤n)

    below-nat : ∀ m q → mem (ratC (nat (suc m))) q → q < nat (suc m)
    below-nat m q (inj₁ h) = h
    below-nat m q (inj₂ h) = <-trans h (ℚP.<-≤-trans 0<1 (nat-≥1 m))

    gap₁ : ∀ a b r s → 0ℚᵘ ≤ r → r < s → nat (suc a) ≤ r → s < nat b → Gap (ratC (nat (suc a)) · 1#) (ratC (nat b) · 1#)
    gap₁ a b r s 0≤r r<s low high = r , s , 0≤r , r<s ,
      (λ m → <-irrefl ≃-refl (ℚP.<-≤-trans (below-nat a r (ap (≤-reflexive (*-identityʳ (ratC (nat (suc a))))) r m)) low)) ,
      ap (≤-reflexive (sym (*-identityʳ (ratC (nat b))))) s (inj₁ high)

    one-right : ∀ x y → (x · (y · 1#)) ≈ (x · y)
    one-right x y = *-cong (refl {x}) (*-identityʳ y)

    nat-pos : ∀ m → 0ℚᵘ < nat (suc m)
    nat-pos m = ℚP.<-≤-trans 0<1 (nat-≥1 m)

    gap₂ : ∀ a b c d r s₁ s₂ → 0ℚᵘ ≤ r → r < s₁ * s₂ → nat (suc a) * nat (suc b) ≤ r → 0ℚᵘ < s₁ → 0ℚᵘ < s₂ →
      s₁ < nat c → s₂ < nat d → Gap (ratC (nat (suc a)) · (ratC (nat (suc b)) · 1#)) (ratC (nat c) · (ratC (nat d) · 1#))
    gap₂ a b c d r s₁ s₂ 0≤r r<s low p₁ p₂ h₁ h₂ = r , s₁ * s₂ , 0≤r , r<s ,
      (λ m → <-irrefl ≃-refl (ℚP.<-≤-trans (below-mul {x} {y} (nat-pos a) (nat-pos b) (below-nat a) (below-nat b) r
        (ap (≤-reflexive (one-right x y)) r m)) low)) ,
      ap (≤-reflexive (sym (one-right z u))) _ (mem-mul {z} {u} p₁ p₂ (inj₁ h₁) (inj₁ h₂))
      where
        x = ratC (nat (suc a))
        y = ratC (nat (suc b))
        z = ratC (nat c)
        u = ratC (nat d)

    ¾ : ℕ → ℚᵘ
    ¾ n = mkℚᵘ (+ (n +ℕ (n +ℕ (n +ℕ (n +ℕ 3))))) 3

    other : ∀ j (j′ : Bool) → j′ ≡ j ⊎ j′ ≡ not j
    other false false = inj₁ ≡.refl
    other false true = inj₂ ≡.refl
    other true false = inj₂ ≡.refl
    other true true = inj₁ ≡.refl

    -- [true] peaks at ψ = 1 and [false] at ψ = 0, for both θ
    single : ∀ d i → Gap (value (d ∷ []) i (not d)) (value (d ∷ []) i d)
    single true false = gap₁ 0 2 (nat 1) (¾ 1) (from-yes (0ℚᵘ ℚP.≤? nat 1)) (from-yes (nat 1 ℚP.<? ¾ 1)) ℚP.≤-refl
      (from-yes (¾ 1 ℚP.<? nat 2))
    single true true = gap₁ 2 4 (nat 3) (¾ 3) (from-yes (0ℚᵘ ℚP.≤? nat 3)) (from-yes (nat 3 ℚP.<? ¾ 3)) ℚP.≤-refl
      (from-yes (¾ 3 ℚP.<? nat 4))
    single false false = gap₁ 2 4 (nat 3) (¾ 3) (from-yes (0ℚᵘ ℚP.≤? nat 3)) (from-yes (nat 3 ℚP.<? ¾ 3)) ℚP.≤-refl
      (from-yes (¾ 3 ℚP.<? nat 4))
    single false true = gap₁ 0 2 (nat 1) (¾ 1) (from-yes (0ℚᵘ ℚP.≤? nat 1)) (from-yes (nat 1 ℚP.<? ¾ 1)) ℚP.≤-refl
      (from-yes (¾ 1 ℚP.<? nat 2))

    -- [true, false] peaks at ψ = 1 for θ = 0 and at ψ = 0 for θ = 1
    mixed₀ : Gap (value (true ∷ false ∷ []) false false) (value (true ∷ false ∷ []) false true)
    mixed₀ = gap₂ 0 3 2 3 (nat 4) (¾ 1) (¾ 2) (from-yes (0ℚᵘ ℚP.≤? nat 4)) (from-yes (nat 4 ℚP.<? (¾ 1 * ¾ 2)))
      (from-yes ((nat 1 * nat 4) ℚP.≤? nat 4)) (from-yes (0ℚᵘ ℚP.<? ¾ 1)) (from-yes (0ℚᵘ ℚP.<? ¾ 2))
      (from-yes (¾ 1 ℚP.<? nat 2)) (from-yes (¾ 2 ℚP.<? nat 3))

    mixed₁ : Gap (value (true ∷ false ∷ []) true true) (value (true ∷ false ∷ []) true false)
    mixed₁ = gap₂ 3 0 3 2 (nat 4) (¾ 2) (¾ 1) (from-yes (0ℚᵘ ℚP.≤? nat 4)) (from-yes (nat 4 ℚP.<? (¾ 2 * ¾ 1)))
      (from-yes ((nat 4 * nat 1) ℚP.≤? nat 4)) (from-yes (0ℚᵘ ℚP.<? ¾ 2)) (from-yes (0ℚᵘ ℚP.<? ¾ 1))
      (from-yes (¾ 2 ℚP.<? nat 3)) (from-yes (¾ 1 ℚP.<? nat 2))

    Point = Pt W²

    Linked : Point → Point → Set₁
    Linked = Link {WQ} {WQ} L 𝒩 E

    -- two points with the same class d of ψ
    same-link : ∀ d θ ψ θ′ ψ′ → cls ψ ≡ d → cls ψ′ ≡ d → Linked (θ , ψ) (θ′ , ψ′)
    same-link d θ ψ θ′ ψ′ c c′ = d ∷ [] , s≤s z≤n ,
      peak (d ∷ []) θ ψ (cls θ) d (not d) ≡.refl c (other d) (single d (cls θ)) ,
      peak (d ∷ []) θ′ ψ′ (cls θ′) d (not d) ≡.refl c′ (other d) (single d (cls θ′))

    mixed-link : ∀ θ ψ θ′ ψ′ → cls θ ≡ false → cls ψ ≡ true → cls θ′ ≡ true → cls ψ′ ≡ false → Linked (θ , ψ) (θ′ , ψ′)
    mixed-link θ ψ θ′ ψ′ a b c d = true ∷ false ∷ [] , s≤s z≤n ,
      peak (true ∷ false ∷ []) θ ψ false true false a b (other true) mixed₀ ,
      peak (true ∷ false ∷ []) θ′ ψ′ true false true c d (other false) mixed₁

    link-sym : ∀ {p q} → Linked p q → Linked q p
    link-sym (zs , h , a , b) = zs , h , b , a

    hub : Point
    hub = rep false , rep true

    to-hub : ∀ p → Star Linked p hub
    to-hub (θ , ψ) = pick (cls θ) (cls ψ) ≡.refl ≡.refl
      where
        pick : ∀ i j → cls θ ≡ i → cls ψ ≡ j → Star Linked (θ , ψ) hub
        pick i true _ b = same-link true θ ψ (rep false) (rep true) b (cls-rep true) ◅ ε
        pick true false a b = link-sym (mixed-link (rep false) (rep true) θ ψ (cls-rep false) (cls-rep true) a b) ◅ ε
        pick false false a b = same-link false θ ψ (rep true) (rep false) b (cls-rep false) ◅
          link-sym (mixed-link (rep false) (rep true) (rep true) (rep false) (cls-rep false) (cls-rep true) (cls-rep true)
            (cls-rep false)) ◅ ε

  joined : ∀ p q → Joined {WQ} {WQ} L 𝒩 E p q
  joined p q = to-hub p ◅◅ reverse link-sym (to-hub q)

  ----------------------------------------------------------------------------
  -- the hypotheses

  private
    w-positive : ∀ d i j → Positive (w d i j)
    w-positive d i j = (½ , 0<½ , inj₁ (ℚP.<-≤-trans (from-yes (½ ℚP.<? 1ℚᵘ)) (nat-mono (ge-one d i j)))) ,
      rat-bnd (w d i j) (nat (weight d i j) , λ q m → pick q m)
      where
        ge-one : ∀ d i j → 1 ≤ℕ weight d i j
        ge-one true false false = s≤s z≤n
        ge-one true false true = s≤s z≤n
        ge-one true true false = s≤s z≤n
        ge-one true true true = s≤s z≤n
        ge-one false false false = s≤s z≤n
        ge-one false false true = s≤s z≤n
        ge-one false true false = s≤s z≤n
        ge-one false true true = s≤s z≤n
        pick : ∀ q → mem (w d i j) q → q < nat (weight d i j)
        pick q (inj₁ h) = h
        pick q (inj₂ h) = ℚP.<-≤-trans h (nat-nonneg (weight d i j))

  regular : Regular {WQ} {WQ} L 𝒩
  regular = positive , continuous
    where
      positive : ∀ d p → Positive (map (L d) ⟨$⟩ p)
      positive d (θ , ψ) = (let (q , 0<q , m) = proj₁ (w-positive d (cls θ) (cls ψ)) in
          q , 0<q , ap (proj₂ (L-at d θ ψ)) q m) ,
        SubSemiring.Is-resp finite (sym (L-at d θ ψ)) (proj₂ (w-positive d (cls θ) (cls ψ)))
      continuous : ∀ xs p → ContinuousAt {WQ} {WQ} 𝒩 (Lk xs) p
      continuous xs (θ , ψ) a b₀ b ma nb b₀<b = V , (λ _ e → e) , inside
        where
          V : Pt WQ → Set
          V ψ′ = cls ψ′ ≡ cls ψ
          inside : ∀ ψ′ → V ψ′ → mem (map (Lk xs) ⟨$⟩ (θ , ψ′)) a × (mem (map (Lk xs) ⟨$⟩ (θ , ψ′)) b → ⊥)
          inside ψ′ e = ap (proj₂ same) a ma , λ mb → nb (down (map (Lk xs) ⟨$⟩ (θ , ψ)) (<-≤ b₀<b) (ap (proj₁ same) b mb))
            where
              same : map (Lk xs) ⟨$⟩ (θ , ψ′) ≈ map (Lk xs) ⟨$⟩ (θ , ψ)
              same = trans (lik-at xs θ ψ′) (trans (≡.subst (λ j → value xs (cls θ) (cls ψ′) ≈ value xs (cls θ) j) e refl)
                (sym (lik-at xs θ ψ)))

  -- equal size and equal number of `true`s
  R : List Bool → List Bool → Set
  R xs ys = length xs ≡ length ys × count xs ≡ count ys

  updatable : Updatable {WQ} {WQ} L R
  updatable = monoid-pool {WQ} {WQ} L ℕP.+-0-commutativeMonoid bit

  private
    value-pow : ∀ xs i j → value xs i j ≈ powC (w true i j) (count xs) · powC (w false i j) (falses xs)
    value-pow [] i j = sym (*-identityˡ 1#)
    value-pow (true ∷ xs) i j = trans (*-cong refl (value-pow xs i j)) (sym (*-assoc _ _ _))
    value-pow (false ∷ xs) i j = trans (*-cong refl (value-pow xs i j))
      (trans (sym (*-assoc _ _ _)) (trans (*-cong (*-comm _ _) refl) (*-assoc _ _ _)))

    equal-lik : ∀ xs ys → R xs ys → ∀ p → map (Lk xs) ⟨$⟩ p ≈ map (Lk ys) ⟨$⟩ p
    equal-lik xs ys (len , cnt) (θ , ψ) = trans (lik-at xs θ ψ) (trans (value-pow xs (cls θ) (cls ψ))
      (trans (≡.subst₂ (λ m n → powC t m · powC f n ≈ powC t (count ys) · powC f (falses ys)) (≡.sym cnt) (≡.sym same-falses)
        refl) (trans (sym (value-pow ys (cls θ) (cls ψ))) (sym (lik-at ys θ ψ)))))
      where
        t = w true (cls θ) (cls ψ)
        f = w false (cls θ) (cls ψ)
        same-falses : falses xs ≡ falses ys
        same-falses = ℕP.+-cancelˡ-≡ (count ys) (falses xs) (falses ys)
          (≡.trans (≡.cong (_+ℕ falses xs) (≡.sym cnt)) (≡.trans (size xs) (≡.trans len (≡.sym (size ys)))))

    positive-add : ∀ {x y} → Positive x → Positive y → Positive (x + y)
    positive-add {x} {y} ((q , 0<q , m) , bx) (_ , by) = (q , 0<q , ap (⊕-inl x y) q m) , SubSemiring.Is-+ finite bx by

    lik-positive : ∀ xs p → Positive (map (Lk xs) ⟨$⟩ p)
    lik-positive [] p = PosQ-one , SubSemiring.Is-1 finite
    lik-positive (x ∷ xs) p = let (px , bx) = proj₁ regular x p ; (py , by) = lik-positive xs p in
      SignedLog.PosQ-mul lem₁ {map (L x) ⟨$⟩ p} {map (Lk xs) ⟨$⟩ p} px py , SubSemiring.Is-* finite bx by

    v : List Bool → Hom S WQ WQ
    v xs = marginalLik {WQ} {WQ} prior (Lk xs)

    v-at : ∀ xs θ → map (v xs) ⟨$⟩ θ ≈ (map (Lk xs) ⟨$⟩ (θ , 0#)) + (map (Lk xs) ⟨$⟩ (θ , 1#))
    v-at xs θ = trans (marg-at {WQ} {WQ} prior (Lk xs) θ) (∫-two (fixH {WQ} {WQ} θ (Lk xs)))

    v-positive : ∀ xs θ → Positive (map (v xs) ⟨$⟩ θ)
    v-positive xs θ = (let ((q , 0<q , m) , _) = sum in q , 0<q , ap (proj₂ (v-at xs θ)) q m) ,
      SubSemiring.Is-resp finite (sym (v-at xs θ)) (proj₂ sum)
      where sum = positive-add (lik-positive xs (θ , 0#)) (lik-positive xs (θ , 1#))

    π : Pre (XW WQ)
    π = pairPrior {WQ} 0# 1#

    mass-positive : ∀ xs → Positive (massP {WQ} (reweightPre {WQ} (v xs) π))
    mass-positive xs = (let ((q , 0<q , m) , _) = sum in q , 0<q , ap (proj₂ mass) q m) ,
      SubSemiring.Is-resp finite (sym mass) (proj₂ sum)
      where
        sum = positive-add (v-positive xs 0#) (v-positive xs 1#)
        mass : massP {WQ} (reweightPre {WQ} (v xs) π) ≈ (map (v xs) ⟨$⟩ 0#) + (map (v xs) ⟨$⟩ 1#)
        mass = trans (∫ᴹ-reweight {WQ} (v xs) π (constW {WQ} 1#))
          (trans (∫-two (mulH {WQ} (v xs) (constW {WQ} 1#))) (+-cong (*-identityʳ _) (*-identityʳ _)))

    normalisable : ∀ xs → Normalisable {WQ} (marginalPosterior {WQ} {WQ} (jointM {WQ} {WQ} π prior) (Lk xs))
    normalisable xs = invC m , inv-resp (sym density) (inv-ok m (proj₁ pos) (proj₁ (bnd-rat m (proj₂ pos)) ,
        λ h → <-irrefl ≃-refl (proj₂ (bnd-rat m (proj₂ pos)) _ h)))
      where
        m = massP {WQ} (reweightPre {WQ} (v xs) π)
        pos = mass-positive xs
        density = massP-cong {WQ} {marginalPosterior {WQ} {WQ} (jointM {WQ} {WQ} π prior) (Lk xs)} {reweightPre {WQ} (v xs) π}
          (marginal-density {WQ} {WQ} π prior (Lk xs))

    -- π has an atom in each class of θ
    atom : ∀ i → Atom {WQ} (∫ᴹ {WQ} π) (rep i)
    atom i = 1# , PosQ-one , λ U → ≤-trans (≤-reflexive (*-identityˡ _)) (≤-trans (bound i U) (≤-reflexive (sym (∫-two U))))
      where
        bound : ∀ i (U : Hom S WQ WQ) → map U ⟨$⟩ rep i ≤Ω ((map U ⟨$⟩ 0#) + (map U ⟨$⟩ 1#))
        bound false U = OmegaSemiring.≤-+ʳ A
        bound true U = ≤-trans (OmegaSemiring.≤-+ʳ A) (≤-reflexive (+-comm _ _))

    v-class : ∀ xs θ → map (v xs) ⟨$⟩ θ ≈ map (v xs) ⟨$⟩ rep (cls θ)
    v-class xs θ = trans (v-at xs θ) (trans (+-cong (same 0#) (same 1#)) (sym (v-at xs (rep (cls θ)))))
      where
        same : ∀ ψ → map (Lk xs) ⟨$⟩ (θ , ψ) ≈ map (Lk xs) ⟨$⟩ (rep (cls θ) , ψ)
        same ψ = trans (lik-at xs θ ψ) (trans
          (≡.subst (λ i → value xs (cls θ) (cls ψ) ≈ value xs i (cls ψ)) (≡.sym (cls-rep (cls θ))) refl)
          (sym (lik-at xs (rep (cls θ)) ψ)))

    seen : ∀ xs ys θ → Seen {WQ} π (v xs) (v ys) θ
    seen xs ys θ a b₀ b ma nb = atom-seen {WQ} π (rep (cls θ)) (atom (cls θ)) (v xs) (v ys) a b₀ b
      (ap (proj₁ (v-class xs θ)) a ma) (λ m → nb (ap (proj₂ (v-class ys θ)) b₀ m))

  exact : ExactPosterior {WQ} {WQ} L R 0 π prior
  exact = (λ xs _ → normalisable xs) , (λ xs θ _ → proj₂ (v-positive xs θ)) , (λ xs ys θ _ _ → seen xs ys θ) ,
    λ xs ys rel _ → joint-marginal {WQ} {WQ} (Lk xs) (Lk ys)
      (1# , (PosQ-one , SubSemiring.Is-1 finite) , λ p → trans (equal-lik xs ys rel p) (sym (*-identityˡ _)))
      (jointM {WQ} {WQ} π prior)

  sufficient : SufficientEverySense {WQ} {WQ} L R 0
  sufficient = all-heads {WQ} {WQ} L R 0 𝒩 E hub regular
    (posterior-head {WQ} {WQ} L R 0 updatable 𝒩 π prior regular exact) joined
