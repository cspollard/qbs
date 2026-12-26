{-# OPTIONS --safe --without-K #-}

-- A sublinear functional E of the likelihood with many copies zᵐ of a data set that peaks: E (l zᵐ) / E (zᵐ) is eventually
-- close to l at the peak (plan 07, "What the head learns"; used by `HeadsPeak`):
--   * `SubFacts`: a sublinear E respects pointwise equality, scaling and order, and is subadditive on weighted pairs;
--   * `Split`: what continuity and a peak of z give for one likelihood l: at every point z ≤ r or a ≤ l ≤ b, and
--     E (zᵐ) ≥ u sᵐ with r < s;
--   * `Bounds.upper`, `Bounds.lower`: hence E (l zᵐ) ≤ (b + 2h) E (zᵐ) and a′ E (zᵐ) ≤ E (l zᵐ) (a′ < a) for all large m.
-- Route: with m = k + m₀, pointwise l zᵐ ≤ b zᵐ + rᵏ l z^{m₀} and a zᵐ ≤ l zᵐ + a rᵏ z^{m₀} (`HeadsPeakAlg.PointAlg`), and
-- rᵏ is eventually small against sᵏ (`eventually-smaller`), so the error terms are a small multiple of E (zᵐ) (`dominate`);
-- the finite one is cancelled.  No indicator functions and no limits of integrals are needed.
module QBS.Inference.HeadsPeakCopies where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _⊔_) renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base
  using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; ½; -_; _<_; *≡*) renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_; _*_ to _*ℚ_; _≃_ to _≃ℚ_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Data.Rational.Unnormalised.Solver using (module +-*-Solver)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.CommutativeSemiring.Exp as Exp
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (subst)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑; _⊗_; ⊗-mono; ⊕-mono; ⊑-refl)
open import QBS.Analysis.LowerRealsNear using (module Near)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas
  using (<-trans; <-≤-trans; ≃-refl; *-pos; +-pos; 0<1; 0<½; pos-or-nonpos; pos-diff; add-sub)
open import QBS.Analysis.MeasFun using (ratC; ratC-mono)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Inference.NuisanceProfileAlg
  using (Below; powC; powQ; powQ-pos; powC-mono; below-mul; below-pow; mem-scaled)
open import QBS.Inference.HeadsPeakAlg
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open Cut
open _⊑_

open Exp (CommutativeRing.commutativeSemiring ℚP.+-*-commutativeRing) using (^-homo-*)

-- one likelihood l at a peak of z: outside a neighbourhood z ≤ r, inside a ≤ l ≤ b; J m = E (zᵐ) ≥ u sᵐ
record Split {P : Set₁} (z l : P → Cut) (J : ℕ → Cut) (a b : ℚᵘ) : Set₁ where
  constructor split
  field
    r s u : ℚᵘ
    0<r : 0ℚᵘ < r
    r<s : r < s
    0<u : 0ℚᵘ < u
    near : ∀ p → (z p ⊑ ratC r) ⊎ ((ratC a ⊑ l p) × (l p ⊑ ratC b))
    reached : ∀ m → mem (J m) (u *ℚ powQ s m)

module HeadsPeakCopies (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using ( _≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm; zeroˡ; +-identityʳ; distribʳ
          ; ≤-trans; ≤-reflexive; *-identityʳ )
  open PointAlg (OmegaSemiring.ordered A) using (upper-point; lower-point; cross; cross′; cancel-unit)
  open Weights lem using (WQ; constW)
  open Bounded A using (Bnd)
  open SignedLog lem₁ using (PosQ)
  open LebesgueShiftAlg lem using (bnd-rat)
  open SFiniteReweight lem using (mulH)
  open Near lem using (cancel-bnd-⊑)
  open Eventually lem using (eventually-smaller)
  open NuisanceStatements lem₁
  open HeadsStatements lem₁
  open Hom

  ----------------------------------------------------------------------------
  -- a sublinear functional

  module SubFacts {X : QBS S} (E : Hom S X WQ → Cut) (sub : Sublinear {X} E) where
    scale : ∀ c f → E (mulH {X} (constW {X} c) f) ≈ c * E f
    scale c f = proj₂ sub c f (mulH {X} (constW {X} c) f) (λ x → refl)

    cong : ∀ f g → (∀ x → map f ⟨$⟩ x ≈ map g ⟨$⟩ x) → E f ≈ E g
    cong f g e = trans (proj₂ sub 1# g f (λ x → trans (e x) (sym (OmegaSemiring.*-identityˡ A _))))
      (OmegaSemiring.*-identityˡ A _)

    mono : ∀ f g → (∀ x → map f ⟨$⟩ x ≤ map g ⟨$⟩ x) → E f ≤ E g
    mono f g le = ≤-trans (proj₁ sub g none f (λ x → ≤-trans (le x) (≤-reflexive (sym (+-identityʳ _)))))
      (≤-reflexive (trans (+-cong refl null) (+-identityʳ _)))
      where
        none = constW {X} 0#
        null : E none ≈ 0#
        null = trans (proj₂ sub 0# g none (λ x → sym (zeroˡ _))) (zeroˡ _)

    two : ∀ c d f g h → (∀ x → map h ⟨$⟩ x ≤ (c * (map f ⟨$⟩ x)) + (d * (map g ⟨$⟩ x))) → E h ≤ (c * E f) + (d * E g)
    two c d f g h le = ≤-trans (proj₁ sub (mulH {X} (constW {X} c) f) (mulH {X} (constW {X} d) g) h le)
      (≤-reflexive (+-cong (scale c f) (scale d g)))

  pow-at : ∀ {X : QBS S} (v : Hom S X WQ) m x → map (pow {X} m v) ⟨$⟩ x ≈ powC (map v ⟨$⟩ x) m
  pow-at v zero x = refl
  pow-at v (suc m) x = *-cong refl (pow-at v m x)

  -- a finite value lies below a positive rational
  rat-bound : ∀ x → Bnd x → Σ ℚᵘ (λ N → 0ℚᵘ < N × Below x N)
  rat-bound x bx = pick (pos-or-nonpos (proj₁ (bnd-rat x bx)))
    where
      h = proj₂ (bnd-rat x bx)
      pick : 0ℚᵘ < proj₁ (bnd-rat x bx) ⊎ proj₁ (bnd-rat x bx) ≤ℚ 0ℚᵘ → Σ ℚᵘ (λ N → 0ℚᵘ < N × Below x N)
      pick (inj₁ 0<N) = _ , 0<N , h
      pick (inj₂ N≤0) = 1ℚᵘ , 0<1 , λ q mq → <-trans (<-≤-trans (h q mq) N≤0) 0<1

  -- for all large m
  Ev : ∀ {ℓ} → (ℕ → Set ℓ) → Set ℓ
  Ev P = Σ ℕ (λ M → ∀ m → M ≤ℕ m → P m)

  both : ∀ {ℓ ℓ′} {P : ℕ → Set ℓ} {Q : ℕ → Set ℓ′} → Ev P → Ev Q → Ev (λ m → P m × Q m)
  both (M , p) (N , q) = M ⊔ N , λ m h → p m (ℕP.m⊔n≤o⇒m≤o M N h) , q m (ℕP.m⊔n≤o⇒n≤o M N h)

  -- from m = k + m₀ with k large to all large m
  from-offset : ∀ {ℓ} {P : ℕ → Set ℓ} m₀ → Σ ℕ (λ K → ∀ k → K ≤ℕ k → P (k +ℕ m₀)) → Ev P
  from-offset {P = P} m₀ (K , h) = K +ℕ m₀ , λ m le →
    subst P (ℕP.m∸n+n≡m (ℕP.≤-trans (ℕP.m≤n+m m₀ K) le))
      (h (m ∸ m₀) (subst (_≤ℕ m ∸ m₀) (ℕP.m+n∸n≡m K m₀) (ℕP.∸-monoˡ-≤ m₀ le)))

  ----------------------------------------------------------------------------
  -- the reduced likelihood of l with m copies of z

  module Copies {X : QBS S} (E : Hom S X WQ → Cut) (sub : Sublinear {X} E) (z : Hom S X WQ) where
    open SubFacts {X} E sub

    W : Hom S X WQ → ℕ → Hom S X WQ
    W l m = mulH {X} l (pow {X} m z)

    one : Hom S X WQ
    one = constW {X} 1#

    I : Hom S X WQ → ℕ → Cut
    I l m = E (W l m)

    J : ℕ → Cut
    J = I one

    private
      Z L : Pt X → Hom S X WQ → Cut
      Z x _ = map z ⟨$⟩ x
      L x l = map l ⟨$⟩ x

      W-at : ∀ l m x → map (W l m) ⟨$⟩ x ≈ (map l ⟨$⟩ x) * powC (map z ⟨$⟩ x) m
      W-at l m x = *-cong refl (pow-at z m x)

    SplitFor : Hom S X WQ → ℚᵘ → ℚᵘ → Set₁
    SplitFor l a b = Split {Pt X} (λ x → map z ⟨$⟩ x) (λ x → map l ⟨$⟩ x) J a b

    -- z ≥ s on a set that E charges gives E (zᵐ) ≥ u sᵐ
    private
      under : ∀ (v w : Cut) s → v ≤ 1# → (PosQ v → ratC s ≤ w) → ∀ m → (powC (ratC s) m * v) ≤ (1# * powC w m)
      under v w s v≤1 reach m = mk⊑ below
        where
          below : ∀ q → mem (powC (ratC s) m ⊗ v) q → mem (1# ⊗ powC w m) q
          below q (inj₁ q<0) = inj₁ q<0
          below q (inj₂ (t , y , 0<t , 0<y , mt , my , h)) = ap (≤-reflexive (*-comm (powC w m) 1#)) q
            (inj₂ (t , y , 0<t , 0<y , ap (powC-mono (reach (y , 0<y , my)) m) t mt , ap v≤1 y my , h))

    reaches-low : ∀ (U : Hom S X WQ) s s₁ u → (∀ x → map U ⟨$⟩ x ≤ 1#) → (∀ x → PosQ (map U ⟨$⟩ x) → mem (map z ⟨$⟩ x) s) →
      0ℚᵘ < s₁ → s₁ < s → 0ℚᵘ < u → mem (E U) u → ∀ m → mem (J m) (u *ℚ powQ s₁ m)
    reaches-low U s s₁ u U≤1 reach 0<s₁ s₁<s 0<u mu m = ap le _ (mem-scaled {E U} {ratC s} 0<u mu 0<s₁ (inj₁ s₁<s) m)
      where
        c = powC (ratC s) m
        point : ∀ x → map (mulH {X} (constW {X} c) U) ⟨$⟩ x ≤ map (W one m) ⟨$⟩ x
        point x = ≤-trans (under (map U ⟨$⟩ x) (map z ⟨$⟩ x) s (U≤1 x) (λ p → rat⊑ (reach x p)) m)
          (≤-reflexive (sym (W-at one m x)))
        le : (E U * c) ≤ J m
        le = ≤-trans (≤-reflexive (trans (*-comm _ _) (sym (scale c U)))) (mono _ (W one m) point)

    ----------------------------------------------------------------------------
    -- the two bounds

    module Bounds {l : Hom S X WQ} {a b : ℚᵘ} (sp : SplitFor l a b) where
      open Split sp

      private
        0<s : 0ℚᵘ < s
        0<s = <-trans 0<r r<s

        rk : ℕ → Cut
        rk k = powC (ratC r) k

        rk-below : ∀ k → Below (rk k) (powQ r k)
        rk-below = below-pow 0<r (below-rat 0<r)

        -- rᵏ N is eventually a small multiple of u s^{k + m₀}
        small : ∀ N h m₀ → 0ℚᵘ < h →
          Σ ℕ (λ K → ∀ k → K ≤ℕ k → powQ r k *ℚ N ≤ℚ h *ℚ (u *ℚ powQ s (k +ℕ m₀)))
        small N h m₀ 0<h = K , λ k le → ℚP.≤-trans (proj₂ ev k le) (ℚP.≤-reflexive (regroup k))
          where
            w = (h *ℚ u) *ℚ powQ s m₀
            ev = eventually-smaller {r} {s} {N} {w} 0<r r<s (*-pos (*-pos 0<h 0<u) (powQ-pos 0<s m₀))
            K = proj₁ ev
            regroup : ∀ k → w *ℚ powQ s k ≃ℚ h *ℚ (u *ℚ powQ s (k +ℕ m₀))
            regroup k = ℚP.≃-trans
              (solve 4 (λ h u p q → ((h :* u) :* p) :* q := h :* (u :* (q :* p))) ≃-refl h u (powQ s m₀) (powQ s k))
              (ℚP.*-cong (≃-refl {h}) (ℚP.*-cong (≃-refl {u}) (ℚP.≃-sym (^-homo-* s k m₀))))
              where open +-*-Solver using (solve; _:*_; _:=_)

        at-reached : ∀ m → 0ℚᵘ < u *ℚ powQ s m
        at-reached m = *-pos 0<u (powQ-pos 0<s m)

        upper-choice : ∀ x → (map z ⟨$⟩ x ≤ ratC r) ⊎ (map l ⟨$⟩ x ≤ ratC b)
        upper-choice x = pick (near x)
          where
            pick : _ ⊎ (_ × _) → _
            pick (inj₁ h) = inj₁ h
            pick (inj₂ (_ , h)) = inj₂ h

        lower-choice : ∀ x → (map z ⟨$⟩ x ≤ ratC r) ⊎ (ratC a ≤ map l ⟨$⟩ x)
        lower-choice x = pick (near x)
          where
            pick : _ ⊎ (_ × _) → _
            pick (inj₁ h) = inj₁ h
            pick (inj₂ (h , _)) = inj₂ h

        upper-split : ∀ k m₀ → I l (k +ℕ m₀) ≤ (ratC b * J (k +ℕ m₀)) + (rk k * I l m₀)
        upper-split k m₀ = two (ratC b) (rk k) (W one (k +ℕ m₀)) (W l m₀) (W l (k +ℕ m₀)) (λ x →
          ≤-trans (≤-reflexive (W-at l (k +ℕ m₀) x)) (≤-trans (upper-point (upper-choice x) k m₀)
            (≤-reflexive (+-cong (*-cong refl (sym (W-at one (k +ℕ m₀) x))) (*-cong refl (sym (W-at l m₀ x)))))))

        lower-split : ∀ k m₀ → (ratC a * J (k +ℕ m₀)) ≤ (1# * I l (k +ℕ m₀)) + ((ratC a * rk k) * J m₀)
        lower-split k m₀ = ≤-trans (≤-reflexive (sym (scale (ratC a) (W one (k +ℕ m₀)))))
          (two 1# (ratC a * rk k) (W l (k +ℕ m₀)) (W one m₀) (mulH {X} (constW {X} (ratC a)) (W one (k +ℕ m₀))) (λ x →
            ≤-trans (≤-reflexive (*-cong refl (W-at one (k +ℕ m₀) x))) (≤-trans (lower-point (lower-choice x) k m₀)
              (≤-reflexive (+-cong (trans (sym (W-at l (k +ℕ m₀) x)) (sym (OmegaSemiring.*-identityˡ A _)))
                (*-cong refl (sym (W-at one m₀ x))))))))

      upper : Ev (λ m → Bnd (I l m)) → 0ℚᵘ < b → ∀ {h} → 0ℚᵘ < h → Ev (λ m → I l m ≤ ratC (b +ℚ (h +ℚ h)) * J m)
      upper (m₀ , fin) 0<b {h} 0<h = from-offset m₀ (proj₁ ev , at-k)
        where
          bound = rat-bound (I l m₀) (fin m₀ ℕP.≤-refl)
          N = proj₁ bound
          ev = small N h m₀ 0<h
          at-k : ∀ k → proj₁ ev ≤ℕ k → I l (k +ℕ m₀) ≤ ratC (b +ℚ (h +ℚ h)) * J (k +ℕ m₀)
          at-k k le = ≤-trans (upper-split k m₀) (≤-trans (⊕-mono ⊑-refl error)
            (≤-trans (≤-reflexive (sym (distribʳ (J m) (ratC b) (ratC (h +ℚ h)))))
              (⊗-mono (rat-add 0<b (+-pos 0<h 0<h)) ⊑-refl)))
            where
              m = k +ℕ m₀
              error : (rk k * I l m₀) ≤ (ratC (h +ℚ h) * J m)
              error = dominate
                (below-mul {rk k} {I l m₀} (powQ-pos 0<r k) (proj₁ (proj₂ bound)) (rk-below k) (proj₂ (proj₂ bound)))
                (reached m) 0<h (at-reached m) (proj₂ ev k le)

      -- the lower bound, with the gap a − a′ = c = h + h
      private
        module Lower (m₀ : ℕ) (fin : ∀ m → m₀ ≤ℕ m → Bnd (J m)) {a′ : ℚᵘ} (0<a′ : 0ℚᵘ < a′) (a′<a : a′ < a) where
          c h N : ℚᵘ
          c = a +ℚ - a′
          h = c *ℚ ½
          bound = rat-bound (J m₀) (fin m₀ ℕP.≤-refl)
          N = proj₁ bound

          0<c : 0ℚᵘ < c
          0<c = pos-diff a′<a

          0<h : 0ℚᵘ < h
          0<h = *-pos 0<c 0<½

          0<a : 0ℚᵘ < a
          0<a = <-trans 0<a′ a′<a

          halves : h +ℚ h ≃ℚ c
          halves = ℚP.≃-trans (ℚP.≃-sym (ℚP.*-distribˡ-+ c ½ ½))
            (ℚP.≃-trans (ℚP.*-cong (≃-refl {c}) two-halves) (ℚP.*-identityʳ c))
            where
              two-halves : ½ +ℚ ½ ≃ℚ 1ℚᵘ
              two-halves = *≡* ≡.refl

          sum : (ratC c + ratC a′) ≤ ratC a
          sum = ≤-trans (≤-reflexive (+-comm _ _))
            (≤-trans (rat-add 0<a′ 0<c) (ratC-mono (ℚP.≤-reflexive (add-sub a′ a))))

          ev = small (a *ℚ N) h m₀ 0<h

          error : ∀ k → proj₁ ev ≤ℕ k → ((ratC a * rk k) * J m₀) ≤ (ratC c * J (k +ℕ m₀))
          error k le = ≤-trans (dominate (below-mul {ratC a * rk k} {J m₀} (*-pos 0<a (powQ-pos 0<r k))
              (proj₁ (proj₂ bound)) (below-mul {ratC a} {rk k} 0<a (powQ-pos 0<r k) (below-rat 0<a) (rk-below k))
              (proj₂ (proj₂ bound)))
            (reached (k +ℕ m₀)) 0<h (at-reached (k +ℕ m₀)) (ℚP.≤-trans (ℚP.≤-reflexive regroup) (proj₂ ev k le)))
            (⊗-mono (ratC-mono (ℚP.≤-reflexive halves)) ⊑-refl)
            where
              open +-*-Solver using (solve; _:*_; _:=_)
              regroup : (a *ℚ powQ r k) *ℚ N ≃ℚ powQ r k *ℚ (a *ℚ N)
              regroup = solve 3 (λ a p N → (a :* p) :* N := p :* (a :* N)) ≃-refl a (powQ r k) N

          at-k : ∀ k → proj₁ ev ≤ℕ k → (ratC a′ * J (k +ℕ m₀)) ≤ I l (k +ℕ m₀)
          at-k k le = cancel-bnd-⊑ {ratC c * J m} fin-cj (≤-trans (≤-reflexive (sym (distribʳ (J m) (ratC c) (ratC a′))))
            (≤-trans (⊗-mono sum ⊑-refl) (≤-trans (lower-split k m₀)
              (≤-trans (⊕-mono (≤-reflexive (OmegaSemiring.*-identityˡ A _)) (error k le)) (≤-reflexive (+-comm _ _))))))
            where
              m = k +ℕ m₀
              finite-J = rat-bound (J m) (fin m (ℕP.m≤n+m m₀ k))
              fin-cj = _ , below-mul {ratC c} {J m} 0<c (proj₁ (proj₂ finite-J)) (below-rat 0<c) (proj₂ (proj₂ finite-J))

      lower : Ev (λ m → Bnd (J m)) → ∀ {a′} → 0ℚᵘ < a′ → a′ < a → Ev (λ m → (ratC a′ * J m) ≤ I l m)
      lower (m₀ , fin) 0<a′ a′<a = from-offset m₀ (proj₁ (Lower.ev m₀ fin 0<a′ a′<a) , Lower.at-k m₀ fin 0<a′ a′<a)
