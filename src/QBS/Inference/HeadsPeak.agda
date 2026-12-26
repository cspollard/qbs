{-# OPTIONS --safe --without-K #-}

-- Where one data set peaks, a sublinear functional of the likelihood with many copies of it recovers the likelihood (plan 07,
-- "What the head learns").  The statement is the type `PeakRatio` of `HeadsStatements`:
--   * `peak-ratio`: equal ratios of the reduced likelihoods, for infinitely many m, give equal ratios of the likelihoods
--     between the two points where Z peaks.
-- Route: `ContinuousAt` and `Peak` give a `HeadsPeakCopies.Split` (`make-split`), so for large m the reduced likelihood of
-- l with m copies of Z, over that of the copies, lies close to l at the peak (`Bounds.lower`, `Bounds.upper`).  For the
-- ratio, a rational in ℓ(p₀) ℓ′(p₁) and not in ℓ(p₁) ℓ′(p₀) gives rationals below the first two values and above the other
-- two with the wrong products (`HeadsPeakAlg.corner`); the four bounds at one m with equal ratios, after cancelling E (zᵐ)
-- at both points, contradict it.
module QBS.Inference.HeadsPeak where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ) renaming (_≤_ to _≤ℕ_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; -_; _<_) renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_; _*_ to _*ℚ_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑; ⊗-mono)
open import QBS.Analysis.LowerInverse using (invC)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas
  using (dense; <-irrefl; <-trans; ≤-<-trans; <-≤-trans; <-≤; ≃-refl; *-pos; *-mono-<-pos; +-pos; 0<1; lt-add; ≃-<ˡ; ≃-<ʳ)
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Inference.NuisanceProfileAlg using (Below; powQ-pos; below-mul; mem-mul)
open import QBS.Inference.HeadsPeakAlg
open import QBS.Inference.HeadsPeakCopies using (Split; split; module HeadsPeakCopies)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open Cut
open _⊑_

module HeadsPeak (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _*_; 1#; sym; trans; *-cong; ≤-trans; ≤-reflexive; ≤-antisym)
  open PointAlg (OmegaSemiring.ordered A) using (cross; cross′; cancel-unit)
  open Weights lem using (constW)
  open Bounded A using (Bnd; finite)
  open SFiniteReweight lem using (mulH)
  open SFiniteNorm lem using (inv-ok)
  open Corner lem using (Above; corner)
  open NuisanceStatements lem₁
  open HeadsStatements lem₁
  open HeadsPeakCopies lem₁
  open Hom

  private
    -- the four bounds at one m with equal ratios
    combine : ∀ {I₀ I₁ I₀′ I₁′ J₀ J₁ a₀ a₁ b₁ b₀ n : Cut} → (J₀ * J₁) * n ≈ 1# →
      (a₀ * J₀) ≤ I₀ → (a₁ * J₁) ≤ I₁′ → I₁ ≤ (b₁ * J₁) → I₀′ ≤ (b₀ * J₀) → I₀ * I₁′ ≈ I₁ * I₀′ →
      (a₀ * a₁) ≤ (b₁ * b₀)
    combine {J₀ = J₀} {J₁} {a₀} {a₁} {b₁} {b₀} inv h₀ h₁ h₂ h₃ eq = cancel-unit inv
      (≤-trans (≤-reflexive (sym (cross a₀ a₁ J₀ J₁))) (≤-trans (⊗-mono h₀ h₁) (≤-trans (≤-reflexive eq)
        (≤-trans (⊗-mono h₂ h₃) (≤-reflexive (cross′ b₁ b₀ J₀ J₁))))))

    -- positive and finite
    Sized : Cut → Set
    Sized x = Σ ℚᵘ (λ p → 0ℚᵘ < p × mem x p) × Σ ℚᵘ (λ X → 0ℚᵘ < X × Below x X)

    inverse : ∀ {x y : Cut} → Sized x → Sized y → Σ Cut (λ n → (x * y) * n ≈ 1#)
    inverse {x} {y} ((p , 0<p , mp) , X , 0<X , bx) ((q , 0<q , mq) , Y , 0<Y , by) = invC (x * y) ,
      inv-ok (x * y) (p *ℚ q , *-pos 0<p 0<q , mem-mul {x} {y} 0<p 0<q mp mq)
        (X *ℚ Y , λ m → <-irrefl ≃-refl (below-mul {x} {y} 0<X 0<Y bx by _ m))

    -- ratC a ratC c ≤ ratC b ratC b′ is wrong if r < a, s < c and b b′ ≤ r s
    wrong : ∀ {a c b b′ r s} → 0ℚᵘ < r → 0ℚᵘ < s → r < a → s < c → 0ℚᵘ < b → 0ℚᵘ < b′ → b *ℚ b′ ≤ℚ r *ℚ s →
      (ratC a * ratC c) ≤ (ratC b * ratC b′) → ⊥
    wrong {a} {c} {b} {b′} 0<r 0<s r<a s<c 0<b 0<b′ le h = <-irrefl ≃-refl (<-≤-trans
      (below-mul {ratC b} {ratC b′} 0<b 0<b′ (below-rat 0<b) (below-rat 0<b′) _
        (ap h _ (mem-mul {ratC a} {ratC c} 0<r 0<s (inj₁ r<a) (inj₁ s<c)))) le)

  module _ {Θ Ψ : QBS S} where
    private
      ΘΨ = _×Q_ S Θ Ψ

    module AtPoint (𝒩 : Nbhds {Θ} {Ψ}) (E : Elim {Θ} {Ψ}) (sub : ∀ θ → Sublinear {Ψ} (E θ)) (ℓZ : Lik {Θ} {Ψ})
        (θ : Pt Θ) (ψ : Pt Ψ) where
      open Copies {Ψ} (E θ) (sub θ) (at {Θ} {Ψ} ℓZ θ) public
      open SubFacts {Ψ} (E θ) (sub θ) using (cong)

      -- the statement's reduced likelihood is `I`
      as-I : ∀ (l : Lik {Θ} {Ψ}) m → reduce E (mulH {ΘΨ} l (pow {ΘΨ} m ℓZ)) θ ≈ I (at {Θ} {Ψ} l θ) m
      as-I l m = cong (at {Θ} {Ψ} (mulH {ΘΨ} l (pow {ΘΨ} m ℓZ)) θ) (W (at {Θ} {Ψ} l θ) m) (λ x →
        *-cong (OmegaSemiring.refl A) (trans (pow-at {ΘΨ} ℓZ m (θ , x)) (sym (pow-at (at {Θ} {Ψ} ℓZ θ) m x))))

      finite-I : ∀ l → EventuallyFinite E ℓZ l θ → Ev (λ m → Bnd (I (at {Θ} {Ψ} l θ) m))
      finite-I l (m₀ , h) = m₀ , λ m le → SubSemiring.Is-resp finite (as-I l m) (h m le)

      finite-J : EventuallyFinite E ℓZ (constW {ΘΨ} 1#) θ → Ev (λ m → Bnd (J m))
      finite-J ef = finite-I (constW {ΘΨ} 1#) ef

      -- continuity of l and the peak of z give a `Split`
      module _ (l : Lik {Θ} {Ψ}) (a b : ℚᵘ) where
        private
          z v : Pt Ψ → Cut
          z x = map ℓZ ⟨$⟩ (θ , x)
          v x = map l ⟨$⟩ (θ , x)

          Inside : (Pt Ψ → Set) → Set₁
          Inside V = ∀ x → V x → mem (v x) a × (mem (v x) b → ⊥)

          near-at : ∀ (V : Pt Ψ → Set) r r′ → (∀ x → mem (z x) r → V x) → Inside V → r < r′ → ∀ x →
            mem (z x) r′ ⊎ (mem (z x) r′ → ⊥) → (z x ≤ ratC r′) ⊎ ((ratC a ≤ v x) × (v x ≤ ratC b))
          near-at V r r′ into inside r<r′ x (inj₁ m) = inj₂ (rat⊑ (proj₁ h) , ⊑rat (proj₂ (outside (v x) b (proj₂ h))))
            where h = inside x (into x (down (z x) (<-≤ r<r′) m))
          near-at V r r′ into inside r<r′ x (inj₂ n) = inj₁ (⊑rat (proj₂ (outside (z x) r′ n)))

          Splitting : Set₁
          Splitting = SplitFor (at {Θ} {Ψ} l θ) a b

          build : ∀ (V : Pt Ψ → Set) r s → 0ℚᵘ ≤ℚ r → (∀ x → mem (z x) r → V x) → Inside V →
            Reaches {Θ} {Ψ} (E θ) (at {Θ} {Ψ} ℓZ θ) s → Σ ℚᵘ (λ r′ → r < r′ × r′ < s) → Splitting
          build V r s 0≤r into inside (U , U≤1 , reach , u , 0<u , mu) (r′ , r<r′ , r′<s) =
            split r′ (proj₁ d) u 0<r′ (proj₁ (proj₂ d)) 0<u (λ x → near-at V r r′ into inside r<r′ x (lem (mem (z x) r′)))
              (reaches-low U s (proj₁ d) u U≤1 reach (<-trans 0<r′ (proj₁ (proj₂ d))) (proj₂ (proj₂ d)) 0<u mu)
            where
              d = dense r′<s
              0<r′ = ≤-<-trans 0≤r r<r′

          from-peak : ∀ (V : Pt Ψ → Set) → Inside V → Σ ℚᵘ (λ r → Σ ℚᵘ (λ s → 0ℚᵘ ≤ℚ r × r < s ×
            (∀ x → mem (z x) r → V x) × Reaches {Θ} {Ψ} (E θ) (at {Θ} {Ψ} ℓZ θ) s)) → Splitting
          from-peak V inside (r , s , 0≤r , r<s , into , reaches) = build V r s 0≤r into inside reaches (dense r<s)

          from-nbhd : Peak 𝒩 E ℓZ (θ , ψ) → Σ (Pt Ψ → Set) (λ V → 𝒩 θ ψ V × Inside V) → Splitting
          from-nbhd peak (V , nbhd , inside) = from-peak V inside (peak V nbhd)

        make-split : Peak 𝒩 E ℓZ (θ , ψ) → ContinuousAt 𝒩 l (θ , ψ) → ∀ b₀ → mem (v ψ) a → (mem (v ψ) b₀ → ⊥) →
          b₀ < b → Splitting
        make-split peak cont b₀ ma nb b₀<b = from-nbhd peak (cont a b₀ b ma nb b₀<b)

    -- what `PeakRatio` assumes at a point
    Good : Nbhds {Θ} {Ψ} → Elim {Θ} {Ψ} → (ℓ ℓ′ ℓZ : Lik {Θ} {Ψ}) → Pt Θ → Pt Ψ → Set₁
    Good 𝒩 E ℓ ℓ′ ℓZ θ ψ = Peak 𝒩 E ℓZ (θ , ψ) × EventuallyFinite E ℓZ (constW {ΘΨ} 1#) θ ×
      (ContinuousAt 𝒩 ℓ (θ , ψ) × Bnd (map ℓ ⟨$⟩ (θ , ψ)) × EventuallyFinite E ℓZ ℓ θ) ×
      (ContinuousAt 𝒩 ℓ′ (θ , ψ) × Bnd (map ℓ′ ⟨$⟩ (θ , ψ)) × EventuallyFinite E ℓZ ℓ′ θ)

    Often : Elim {Θ} {Ψ} → (ℓ ℓ′ ℓZ : Lik {Θ} {Ψ}) → Pt Θ → Pt Θ → Set₁
    Often E ℓ ℓ′ ℓZ θ₀ θ₁ = ∀ M → Σ ℕ (λ m → M ≤ℕ m ×
      reduce E (mulH {ΘΨ} ℓ (pow {ΘΨ} m ℓZ)) θ₀ * reduce E (mulH {ΘΨ} ℓ′ (pow {ΘΨ} m ℓZ)) θ₁
      ≈ reduce E (mulH {ΘΨ} ℓ (pow {ΘΨ} m ℓZ)) θ₁ * reduce E (mulH {ΘΨ} ℓ′ (pow {ΘΨ} m ℓZ)) θ₀)

    private
      -- the bounds at one point, for one likelihood
      module Point (𝒩 : Nbhds {Θ} {Ψ}) (E : Elim {Θ} {Ψ}) (sub : ∀ θ → Sublinear {Ψ} (E θ)) (ℓZ l : Lik {Θ} {Ψ})
          (θ : Pt Θ) (ψ : Pt Ψ) (peak : Peak 𝒩 E ℓZ (θ , ψ)) (ef1 : EventuallyFinite E ℓZ (constW {ΘΨ} 1#) θ)
          (cont : ContinuousAt 𝒩 l (θ , ψ)) (bnd : Bnd (map l ⟨$⟩ (θ , ψ))) (ef : EventuallyFinite E ℓZ l θ) where
        open AtPoint 𝒩 E sub ℓZ θ ψ

        value : Cut
        value = map l ⟨$⟩ (θ , ψ)

        With : ℕ → Cut
        With m = reduce E (mulH {ΘΨ} l (pow {ΘΨ} m ℓZ)) θ

        private
          -1∈ : mem value (- 1ℚᵘ)
          -1∈ = neg value (ℚP.neg-mono-< 0<1)

          N : ℚᵘ
          N = proj₁ (rat-bound value bnd)

          not-N : mem value N → ⊥
          not-N m = <-irrefl ≃-refl (proj₂ (proj₂ (rat-bound value bnd)) N m)

        below : ∀ {a a₂} → 0ℚᵘ < a → a < a₂ → mem value a₂ → Ev (λ m → (ratC a * J m) ≤ With m)
        below {a} {a₂} 0<a a<a₂ ma = proj₁ h , λ m le → ≤-trans (proj₂ h m le) (≤-reflexive (sym (as-I l m)))
          where
            h = Bounds.lower (make-split l a₂ (N +ℚ 1ℚᵘ) peak cont N ma not-N (lt-add {N} 0<1)) (finite-J ef1) 0<a a<a₂

        above-at : ∀ {b₀ d} → 0ℚᵘ ≤ℚ b₀ → 0ℚᵘ < d → (mem value b₀ → ⊥) →
          Ev (λ m → With m ≤ (ratC ((b₀ +ℚ d) +ℚ (d +ℚ d)) * J m))
        above-at {b₀} {d} 0≤b₀ 0<d nb = proj₁ h , λ m le → ≤-trans (≤-reflexive (as-I l m)) (proj₂ h m le)
          where
            sp = make-split l (- 1ℚᵘ) (b₀ +ℚ d) peak cont b₀ -1∈ nb (lt-add {b₀} 0<d)
            h = Bounds.upper sp (finite-I l ef) (≤-<-trans 0≤b₀ (lt-add {b₀} 0<d)) 0<d

        -- E (zᵐ) is positive and finite for large m
        base : Ev (λ m → Sized (J m))
        base = proj₁ fin , λ m le →
          (_ , *-pos (Split.0<u sp) (powQ-pos (<-trans (Split.0<r sp) (Split.r<s sp)) m) , Split.reached sp m)
          , rat-bound (J m) (proj₂ fin m le)
          where
            sp = make-split l (- 1ℚᵘ) (N +ℚ 1ℚᵘ) peak cont N -1∈ not-N (lt-add {N} 0<1)
            fin = finite-J ef1

      -- the contradiction, for r ∈ ℓ(p₀), s ∈ ℓ′(p₁) with r s above q
      module Cross (𝒩 : Nbhds {Θ} {Ψ}) (E : Elim {Θ} {Ψ}) (sub : ∀ θ → Sublinear {Ψ} (E θ)) (ℓ ℓ′ ℓZ : Lik {Θ} {Ψ})
          (θ₀ : Pt Θ) (ψ₀ : Pt Ψ) (θ₁ : Pt Θ) (ψ₁ : Pt Ψ) (g₀ : Good 𝒩 E ℓ ℓ′ ℓZ θ₀ ψ₀) (g₁ : Good 𝒩 E ℓ ℓ′ ℓZ θ₁ ψ₁)
          (often : Often E ℓ ℓ′ ℓZ θ₀ θ₁) where
        private
          module G (θ : Pt Θ) (ψ : Pt Ψ) (g : Good 𝒩 E ℓ ℓ′ ℓZ θ ψ) where
            peak = proj₁ g
            ef1 = proj₁ (proj₂ g)
            d = proj₁ (proj₂ (proj₂ g))
            d′ = proj₂ (proj₂ (proj₂ g))
            module P = Point 𝒩 E sub ℓZ ℓ θ ψ peak ef1 (proj₁ d) (proj₁ (proj₂ d)) (proj₂ (proj₂ d))
            module P′ = Point 𝒩 E sub ℓZ ℓ′ θ ψ peak ef1 (proj₁ d′) (proj₁ (proj₂ d′)) (proj₂ (proj₂ d′))
            open AtPoint 𝒩 E sub ℓZ θ ψ using (J) public
            fin = proj₁ (proj₂ d)
            fin′ = proj₁ (proj₂ d′)
          module G₀ = G θ₀ ψ₀ g₀
          module G₁ = G θ₁ ψ₁ g₁

          x y Y : Cut
          x = map ℓ ⟨$⟩ (θ₁ , ψ₁)
          y = map ℓ′ ⟨$⟩ (θ₀ , ψ₀)
          Y = x * y

          module Finish {r s a a₂ c c₂ : ℚᵘ} (0<r : 0ℚᵘ < r) (0<s : 0ℚᵘ < s) (r<a : r < a) (s<c : s < c)
              (a<a₂ : a < a₂) (c<c₂ : c < c₂) (ma₂ : mem (map ℓ ⟨$⟩ (θ₀ , ψ₀)) a₂)
              (mc₂ : mem (map ℓ′ ⟨$⟩ (θ₁ , ψ₁)) c₂) (cn : Above x y (r *ℚ s)) where
            open Above cn

            private
              β β′ : ℚᵘ
              β = ((u +ℚ d) +ℚ d) +ℚ (d +ℚ d)
              β′ = ((v +ℚ d) +ℚ d) +ℚ (d +ℚ d)

              above-d : ∀ {w} → 0ℚᵘ ≤ℚ w → 0ℚᵘ ≤ℚ w +ℚ d
              above-d {w} h = ℚP.≤-trans h (<-≤ (lt-add {w} 0<d))

              positive : ∀ {w} → 0ℚᵘ ≤ℚ w → 0ℚᵘ < ((w +ℚ d) +ℚ d) +ℚ (d +ℚ d)
              positive {w} h = ≤-<-trans (ℚP.≤-trans (above-d h) (<-≤ (lt-add {w +ℚ d} 0<d)))
                (lt-add {(w +ℚ d) +ℚ d} (+-pos 0<d 0<d))

              Bounds₄ : ℕ → Set₁
              Bounds₄ m = (((ratC a * G₀.J m) ≤ G₀.P.With m) × ((ratC c * G₁.J m) ≤ G₁.P′.With m)) ×
                ((G₁.P.With m ≤ (ratC β * G₁.J m)) × (G₀.P′.With m ≤ (ratC β′ * G₀.J m)))

              bounds : Ev Bounds₄
              bounds = both (both (G₀.P.below (<-trans 0<r r<a) a<a₂ ma₂) (G₁.P′.below (<-trans 0<s s<c) c<c₂ mc₂))
                (both (G₁.P.above-at (above-d 0≤u) 0<d u-out) (G₀.P′.above-at (above-d 0≤v) 0<d v-out))

              sizes : Ev (λ m → Sized (G₀.J m) × Sized (G₁.J m))
              sizes = both G₀.P.base G₁.P.base

              at-m : ∀ m → Bounds₄ m → Sized (G₀.J m) × Sized (G₁.J m) →
                G₀.P.With m * G₁.P′.With m ≈ G₁.P.With m * G₀.P′.With m → ⊥
              at-m m ((l₀ , l₁) , (u₁ , u₀)) (z₀ , z₁) eq =
                wrong 0<r 0<s r<a s<c (positive 0≤u) (positive 0≤v) le
                  (combine (proj₂ (inverse {G₀.J m} {G₁.J m} z₀ z₁)) l₀ l₁ u₁ u₀ eq)

              pick : Σ ℕ (λ m → proj₁ (both bounds sizes) ≤ℕ m × G₀.P.With m * G₁.P′.With m ≈ G₁.P.With m * G₀.P′.With m) → ⊥
              pick (m , le′ , eq) = let all = proj₂ (both bounds sizes) m le′ in at-m m (proj₁ all) (proj₂ all) eq

            absurd : ⊥
            absurd = pick (often (proj₁ (both bounds sizes)))

          module Refute (q : ℚᵘ) (0≤q : 0ℚᵘ ≤ℚ q) (bY : Below Y q) {r s : ℚᵘ} (0<r : 0ℚᵘ < r) (0<s : 0ℚᵘ < s)
              (q<rs : q < r *ℚ s) where
            private
              v₀ = map ℓ ⟨$⟩ (θ₀ , ψ₀)
              v₁ = map ℓ′ ⟨$⟩ (θ₁ , ψ₁)

              cn : Above x y (r *ℚ s)
              cn = corner {x} {y} 0≤q q<rs bY (proj₂ (proj₂ X)) (proj₂ (proj₂ Z)) (proj₁ (proj₂ X)) (proj₁ (proj₂ Z))
                where
                  X = rat-bound x G₁.fin
                  Z = rat-bound y G₀.fin′

              Step : (Cut) → ℚᵘ → Set
              Step w t = Σ ℚᵘ (λ t′ → t < t′ × mem w t′)

              go : (ha : Step v₀ r) → Step v₀ (proj₁ ha) → (hc : Step v₁ s) → Step v₁ (proj₁ hc) → ⊥
              go (a , r<a , _) (a₂ , a<a₂ , ma₂) (c , s<c , _) (c₂ , c<c₂ , mc₂) =
                Finish.absurd 0<r 0<s r<a s<c a<a₂ c<c₂ ma₂ mc₂ cn

              from : mem v₀ r → mem v₁ s → ⊥
              from mr ms = go ha (open′ v₀ (proj₂ (proj₂ ha))) hc (open′ v₁ (proj₂ (proj₂ hc)))
                where
                  ha = open′ v₀ mr
                  hc = open′ v₁ ms

            refute : mem v₀ r → mem v₁ s → ⊥
            refute = from

          -- a rational of ℓ(p₀) ℓ′(p₁) outside Y
          excluded : ∀ q → (mem Y q → ⊥) → mem ((map ℓ ⟨$⟩ (θ₀ , ψ₀)) * (map ℓ′ ⟨$⟩ (θ₁ , ψ₁))) q → ⊥
          excluded q nY (inj₁ q<0) = nY (neg Y q<0)
          excluded q nY (inj₂ (r₀ , s₀ , 0<r₀ , 0<s₀ , mr₀ , ms₀ , q≤)) =
            from (open′ (map ℓ ⟨$⟩ (θ₀ , ψ₀)) mr₀) (open′ (map ℓ′ ⟨$⟩ (θ₁ , ψ₁)) ms₀)
            where
              from : Σ ℚᵘ (λ r → r₀ < r × mem (map ℓ ⟨$⟩ (θ₀ , ψ₀)) r) →
                Σ ℚᵘ (λ s → s₀ < s × mem (map ℓ′ ⟨$⟩ (θ₁ , ψ₁)) s) → ⊥
              from (r , r₀<r , mr) (s , s₀<s , ms) =
                Refute.refute q (proj₁ (outside Y q nY)) (proj₂ (outside Y q nY))
                  (<-trans 0<r₀ r₀<r) (<-trans 0<s₀ s₀<s) (≤-<-trans q≤ lt) mr ms
                where
                  lt : r₀ *ℚ s₀ < r *ℚ s
                  lt = <-trans (≃-<ˡ (ℚP.*-comm s₀ r₀) (≃-<ʳ (ℚP.*-comm s₀ r) (*-mono-<-pos 0<s₀ r₀<r)))
                    (*-mono-<-pos (<-trans 0<r₀ r₀<r) s₀<s)

          decide : ∀ q → mem ((map ℓ ⟨$⟩ (θ₀ , ψ₀)) * (map ℓ′ ⟨$⟩ (θ₁ , ψ₁))) q → mem Y q ⊎ (mem Y q → ⊥) → mem Y q
          decide q _ (inj₁ h) = h
          decide q mq (inj₂ nY) = ⊥-elim (excluded q nY mq)

        -- ℓ(p₀) ℓ′(p₁) ≤ ℓ(p₁) ℓ′(p₀)
        below-cross : ((map ℓ ⟨$⟩ (θ₀ , ψ₀)) * (map ℓ′ ⟨$⟩ (θ₁ , ψ₁))) ≤ ((map ℓ ⟨$⟩ (θ₁ , ψ₁)) * (map ℓ′ ⟨$⟩ (θ₀ , ψ₀)))
        below-cross = mk⊑ (λ q mq → decide q mq (lem (mem Y q)))

    peak-ratio : PeakRatio {Θ} {Ψ}
    peak-ratio 𝒩 E sub ℓ ℓ′ ℓZ θ₀ ψ₀ θ₁ ψ₁ g₀ g₁ often = ≤-antisym
      (Cross.below-cross 𝒩 E sub ℓ ℓ′ ℓZ θ₀ ψ₀ θ₁ ψ₁ g₀ g₁ often)
      (Cross.below-cross 𝒩 E sub ℓ ℓ′ ℓZ θ₁ ψ₁ θ₀ ψ₀ g₁ g₀ swapped)
      where
        swapped : Often E ℓ ℓ′ ℓZ θ₁ θ₀
        swapped M = proj₁ h , proj₁ (proj₂ h) , sym (proj₂ (proj₂ h))
          where h = often M
