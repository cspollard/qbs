{-# OPTIONS --safe --without-K #-}

-- One prior: from posteriors to likelihood ratios (plan 07, "What the head learns").  The statements are types of
-- `HeadsStatements`:
--   * `atom-seen`: a prior with an atom at x sees x (`Seen`), for all weights v, w;
--   * `full-head`: equal normalised posteriors v · μ and w · μ, with μ seeing every point, give equal ratios of v and w;
--   * `ratio-proportional`: equal ratios, with one point where both values are in (0, ∞), make v proportional to w.
-- Route: equal posteriors tested on U give n ∫U v dμ = n′ ∫U w dμ (`∫-normPre`, `∫ᴹ-reweight`).  With U from `Seen`,
-- v ≥ a and w ≤ b where U > 0, so n a ∫U ≤ n′ b ∫U, and ∫U, positive and finite, cancels; `corner` then gives
-- n v(x) ≤ n′ w(x) at every point, and by symmetry the converse.  For an atom, U is the indicator of {v ≥ a′} ∩ {w < b′}
-- (`Intervals.indH`, `ge-borel`).
module QBS.Inference.HeadsPrior where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Rational.Unnormalised.Base
  using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _<_) renaming (_≤_ to _≤ℚ_; _+_ to _+ℚ_; _*_ to _*ℚ_; _≃_ to _≃ℚ_)
import Data.Rational.Unnormalised.Properties as ℚP
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑; _⊗_; ⊗-mono; ⊑-refl)
open import QBS.Analysis.LowerInverse using (invC; pos-of-inverse)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas
  using (dense; <-irrefl; <-trans; ≤-<-trans; <-≤-trans; <-≤; ≃-refl; *-pos; +-pos; 0<1; lt-add; inv; *-mono-<-posʳ; ≃-<ʳ; nonneg)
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
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.Product using (module Product)
open import QBS.Borel.Core using (compl)
open import QBS.Inference.NuisanceProfileAlg using (Below; below-mul; mem-mul)
open import QBS.Inference.HeadsPeakAlg
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)
open Cut
open _⊑_

module HeadsPrior (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using ( _≈_; _≤_; _*_; 1#; refl; sym; trans; *-cong; *-comm; *-assoc; *-identityˡ; *-identityʳ; ≤-trans; ≤-reflexive
          ; ≤-antisym; commutativeSemiring )
  open PointAlg (OmegaSemiring.ordered A) using (cancel-unit)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:*_; _:=_)
  open Weights lem using (WQ; constW)
  open Bounded A using (Bnd; finite)
  open SignedLog lem₁ using (PosQ; PosQ-mul)
  open MonusAlg lem₁ using (rat-bnd)
  open LebesgueShiftAlg lem using (bnd-rat)
  open Intervals lem using (Ge; Ge-resp; ge-borel; indH; tv; tv-in; tv-out)
  open SFinite lem using (module C; XW; ∫ᴹ)
  open SFiniteReweight lem using (reweightPre; mulH; ∫ᴹ-reweight)
  open SFiniteNorm lem using (massP; ∫-normPre; inv-ok; inv-pos; inv-fin)
  open Product lem using (cmul)
  open Nuisance lem₁ using (∫ᴹ-≤)
  open Corner lem using (Above; corner)
  open NuisanceStatements lem₁
  open HeadsStatements lem₁
  open C using (Pre)
  open Hom

  -- an inverse pair is positive and finite
  private
    pos-of : ∀ {m n} → m * n ≈ 1# → PosQ n
    pos-of {m} {n} h = let _ , b , _ , 0<b , _ , mb = inv-pos m n h in b , 0<b , mb

    fin-of : ∀ {m n} → m * n ≈ 1# → Σ ℚᵘ (λ ρ → mem m ρ → ⊥)
    fin-of {m} {n} h = inv-fin m n h

    -- a rational not in x bounds it
    bound-of : ∀ (x : Cut) → Σ ℚᵘ (λ ρ → mem x ρ → ⊥) → Σ ℚᵘ (λ X → 0ℚᵘ < X × Below x X)
    bound-of x (ρ , no) = ρ +ℚ 1ℚᵘ , ≤-<-trans (proj₁ (outside x ρ no)) (lt-add 0<1)
      , λ q mq → <-trans (proj₂ (outside x ρ no) q mq) (lt-add 0<1)

    inverse-of : ∀ x → PosQ x → Σ ℚᵘ (λ ρ → mem x ρ → ⊥) → Σ Cut (λ n → x * n ≈ 1#)
    inverse-of x px fx = invC x , inv-ok x px fx

    -- cuts only matter where the first factor is positive
    on-support : ∀ (u x y : Cut) → (PosQ u → x ≤ y) → (u * x) ≤ (u * y)
    on-support u x y h = mk⊑ below
      where
        below : ∀ q → mem (u ⊗ x) q → mem (u ⊗ y) q
        below q (inj₁ q<0) = inj₁ q<0
        below q (inj₂ (r , s , 0<r , 0<s , mr , ms , le)) = inj₂ (r , s , 0<r , 0<s , mr , ap (h (r , 0<r , mr)) s ms , le)

    -- a factor of a finite value by a positive one is finite
    finite-factor : ∀ (a u m : Cut) → PosQ a → Σ ℚᵘ (λ ρ → mem m ρ → ⊥) → (a * u) ≤ m → Σ ℚᵘ (λ ρ → mem u ρ → ⊥)
    finite-factor a u m (a₀ , 0<a₀ , ma) (ρ , no) le = z , λ mz → no (ap le ρ (down (a ⊗ u) (≤-trans-ℚ mz)
      (mem-mul {a} {u} 0<a₀ 0<z ma mz)))
      where
        0≤ρ = proj₁ (outside m ρ no)
        i = proj₁ (inv 0<a₀)
        0<ρ+1 = ≤-<-trans 0≤ρ (lt-add {ρ} 0<1)
        z = (ρ +ℚ 1ℚᵘ) *ℚ i
        0<z : 0ℚᵘ < z
        0<z = *-pos 0<ρ+1 (pos-of-inverse 0<a₀ (proj₂ (inv 0<a₀)))
        whole : a₀ *ℚ z ≃ℚ ρ +ℚ 1ℚᵘ
        whole = ℚP.≃-trans (ℚP.*-comm a₀ z) (ℚP.≃-trans (ℚP.*-assoc (ρ +ℚ 1ℚᵘ) i a₀)
          (ℚP.≃-trans (ℚP.*-cong (≃-refl {ρ +ℚ 1ℚᵘ}) (proj₂ (inv 0<a₀))) (ℚP.*-identityʳ _)))
        ≤-trans-ℚ : mem u z → ρ ≤ℚ a₀ *ℚ z
        ≤-trans-ℚ _ = <-≤ (≃-<ʳ (ℚP.≃-sym whole) (lt-add {ρ} 0<1))

  ----------------------------------------------------------------------------
  -- an atom sees

  private
    geH : ℚᵘ → Hom S WQ WQ
    geH q = indH (λ x → Ge (ratC q) x) (λ {x} {y} e → Ge-resp {ratC q} {x} {y} e) (λ m → ge-borel (ratC q) m)

    notGeH : ℚᵘ → Hom S WQ WQ
    notGeH q = indH (λ x → Ge (ratC q) x → ⊥)
      (λ {x} {y} e n g → n (Ge-resp {ratC q} {y} {x} (OmegaSemiring.sym A e) g)) (λ m → compl (ge-borel (ratC q) m))

    tv-≤1 : ∀ P → P ⊎ (P → ⊥) → tv P ≤ 1#
    tv-≤1 P (inj₁ p) = ≤-reflexive (tv-in p)
    tv-≤1 P (inj₂ n) = ≤-trans (≤-reflexive (tv-out n)) (OmegaSemiring.0-least A)

    tv-pos : ∀ P → P ⊎ (P → ⊥) → PosQ (tv P) → P
    tv-pos P (inj₁ p) _ = p
    tv-pos P (inj₂ n) (r , 0<r , mr) = ⊥-elim (<-irrefl ≃-refl (ℚP.<-trans 0<r (ap (≤-reflexive (tv-out n)) r mr)))

    pos-factor : ∀ (x y : Cut) → PosQ (x * y) → PosQ x × PosQ y
    pos-factor x y (q , 0<q , inj₁ q<0) = ⊥-elim (<-irrefl ≃-refl (<-trans 0<q q<0))
    pos-factor x y (q , 0<q , inj₂ (r , s , 0<r , 0<s , mr , ms , _)) = (r , 0<r , mr) , (s , 0<s , ms)

    module Indicator {X : QBS S} (v w : Hom S X WQ) (a b : ℚᵘ) where
      P Q : Pt X → Set
      P y = Ge (ratC a) (map v ⟨$⟩ y)
      Q y = Ge (ratC b) (map w ⟨$⟩ y) → ⊥

      U : Hom S X WQ
      U = mulH {X} (_∘H_ S (geH a) v) (_∘H_ S (notGeH b) w)

      U≤1 : ∀ y → map U ⟨$⟩ y ≤ 1#
      U≤1 y = ≤-trans (⊗-mono (tv-≤1 (P y) (lem _)) (tv-≤1 (Q y) (lem _))) (≤-reflexive (*-identityˡ 1#))

      support : ∀ y → PosQ (map U ⟨$⟩ y) → P y × Q y
      support y p = let l , r = pos-factor (tv (P y)) (tv (Q y)) p in tv-pos (P y) (lem _) l , tv-pos (Q y) (lem _) r

      one : ∀ y → P y → Q y → map U ⟨$⟩ y ≈ 1#
      one y p q = trans (*-cong (tv-in p) (tv-in q)) (*-identityˡ 1#)

  private
    -- a set of positive mass on which v > a and w < b
    Sees : (X : QBS S) → Pre (XW X) → (v w : Hom S X WQ) → (a b : ℚᵘ) → Set₁
    Sees X μ v w a b = Σ (Hom S X WQ) (λ U → (∀ y → map U ⟨$⟩ y ≤ 1#) ×
      (∀ y → PosQ (map U ⟨$⟩ y) → mem (map v ⟨$⟩ y) a × (mem (map w ⟨$⟩ y) b → ⊥)) × PosQ (∫ᴹ {X} μ U))

    module AtAtom {X : QBS S} (v w : Hom S X WQ) (x : Pt X) {a b₀ b a′ b′ : ℚᵘ}
        (a<a′ : a < a′) (ma′ : mem (map v ⟨$⟩ x) a′) (nb : mem (map w ⟨$⟩ x) b₀ → ⊥) (b₀<b′ : b₀ < b′) (b′<b : b′ < b) where
      open Indicator {X} v w a′ b′ public

      one-at-x : map U ⟨$⟩ x ≈ 1#
      one-at-x = one x (ap (rat⊑ {map v ⟨$⟩ x} ma′)) (λ g → nb (g b₀ (inj₁ b₀<b′)))

      inside : ∀ y → PosQ (map U ⟨$⟩ y) → mem (map v ⟨$⟩ y) a × (mem (map w ⟨$⟩ y) b → ⊥)
      inside y p = proj₁ (support y p) a (inj₁ a<a′)
        , λ mb → proj₂ (support y p) (λ q mq → ap (rat⊑ {map w ⟨$⟩ y} (down (map w ⟨$⟩ y) (<-≤ b′<b) mb)) q mq)

  atom-seen : AtomSeen
  atom-seen {X} μ x (c , (t , 0<t , mt) , atom) v w a b₀ b ma nb b₀<b =
    from (open′ (map v ⟨$⟩ x) ma) (dense b₀<b)
    where
      from : Σ ℚᵘ (λ a′ → a < a′ × mem (map v ⟨$⟩ x) a′) → Σ ℚᵘ (λ b′ → b₀ < b′ × b′ < b) → Sees X μ v w a b
      from (a′ , a<a′ , ma′) (b′ , b₀<b′ , b′<b) = U , U≤1 , inside , t , 0<t , ap (≤-trans mass (atom U)) t mt
        where
          open AtAtom {X} v w x a<a′ ma′ nb b₀<b′ b′<b
          mass : c ≤ (c * (map U ⟨$⟩ x))
          mass = ≤-reflexive (sym (trans (*-cong refl one-at-x) (*-identityʳ c)))

  ----------------------------------------------------------------------------
  -- equal posteriors

  module _ {X : QBS S} (μ : Pre (XW X)) (v w : Hom S X WQ) (n n′ : Cut)
      (hn : massP {X} (reweightPre {X} v μ) * n ≈ 1#) (hn′ : massP {X} (reweightPre {X} w μ) * n′ ≈ 1#)
      (tested : ∀ f → n * ∫ᴹ {X} μ (mulH {X} v f) ≈ n′ * ∫ᴹ {X} μ (mulH {X} w f)) where
      mass = massP {X} (reweightPre {X} v μ)

      -- ∫U between a ∫U and b ∫U, for a set U where v ≥ a and w ≤ b
      module Compare (U : Hom S X WQ) (a b : ℚᵘ) (U≤1 : ∀ y → map U ⟨$⟩ y ≤ 1#)
          (on : ∀ y → PosQ (map U ⟨$⟩ y) → (ratC a ≤ map v ⟨$⟩ y) × (map w ⟨$⟩ y ≤ ratC b)) where
        u = ∫ᴹ {X} μ U

        swap : ∀ (s x y : Cut) → (PosQ s → x ≤ y) → (x * s) ≤ (y * s)
        swap s x y h = ≤-trans (≤-reflexive (*-comm _ _)) (≤-trans (on-support s x y h) (≤-reflexive (*-comm _ _)))

        low : (ratC a * u) ≤ ∫ᴹ {X} μ (mulH {X} v U)
        low = ≤-trans (≤-reflexive (sym (cmul {X} μ (ratC a) U))) (∫ᴹ-≤ {X} μ (mulH {X} (constW {X} (ratC a)) U)
          (mulH {X} v U) (λ y → swap (map U ⟨$⟩ y) (ratC a) (map v ⟨$⟩ y) (λ p → proj₁ (on y p))))

        high : ∫ᴹ {X} μ (mulH {X} w U) ≤ (ratC b * u)
        high = ≤-trans (∫ᴹ-≤ {X} μ (mulH {X} w U) (mulH {X} (constW {X} (ratC b)) U)
            (λ y → swap (map U ⟨$⟩ y) (map w ⟨$⟩ y) (ratC b) (λ p → proj₂ (on y p))))
          (≤-reflexive (cmul {X} μ (ratC b) U))

        below-mass : (ratC a * u) ≤ mass
        below-mass = ≤-trans low (≤-trans (∫ᴹ-≤ {X} μ (mulH {X} v U) (mulH {X} v (constW {X} 1#))
            (λ y → ⊗-mono (⊑-refl {map v ⟨$⟩ y}) (U≤1 y)))
          (≤-reflexive (sym (∫ᴹ-reweight {X} v μ (constW {X} 1#)))))

      -- n a ≤ n′ b, from such a set of positive mass
      compare : ∀ (U : Hom S X WQ) a₀ a b → 0ℚᵘ < a₀ → a₀ < a → (∀ y → map U ⟨$⟩ y ≤ 1#) → PosQ (∫ᴹ {X} μ U) →
        (∀ y → PosQ (map U ⟨$⟩ y) → (ratC a ≤ map v ⟨$⟩ y) × (map w ⟨$⟩ y ≤ ratC b)) → (n * ratC a) ≤ (n′ * ratC b)
      compare U a₀ a b 0<a₀ a₀<a U≤1 pu on = cancel-unit (proj₂ inverse)
        (≤-trans (≤-reflexive (*-assoc n (ratC a) u)) (≤-trans (⊗-mono (⊑-refl {n}) low)
          (≤-trans (≤-reflexive (tested U)) (≤-trans (⊗-mono (⊑-refl {n′}) high) (≤-reflexive (sym (*-assoc n′ (ratC b) u)))))))
        where
          open Compare U a b U≤1 on
          inverse = inverse-of u pu (finite-factor (ratC a) u mass (a₀ , 0<a₀ , inj₁ a₀<a) (fin-of {mass} {n} hn) below-mass)

      -- a grid point above (n′, w(x)) with product under r a₀, where r ∈ n and a₀ < a ∈ v(x), contradicts `Seen`
      module Contra (x : Pt X) (seen : Seen {X} μ v w x) {r a₀ a : ℚᵘ} (0<r : 0ℚᵘ < r) (0<a₀ : 0ℚᵘ < a₀) (a₀<a : a₀ < a)
          (mr : mem n r) (ma : mem (map v ⟨$⟩ x) a) (C : Above n′ (map w ⟨$⟩ x) (r *ℚ a₀)) where
        open Above C using (d; u; 0<d; 0≤u; u-out; le) renaming (v to t; 0≤v to 0≤t; v-out to t-out)
        β b : ℚᵘ
        β = ((u +ℚ d) +ℚ d) +ℚ (d +ℚ d)
        b = (t +ℚ d) +ℚ d

        up : ∀ {p} → 0ℚᵘ ≤ℚ p → 0ℚᵘ < p +ℚ d
        up h = ≤-<-trans h (lt-add 0<d)

        above-u : u +ℚ d < β
        above-u = <-trans (lt-add {u +ℚ d} 0<d) (lt-add {(u +ℚ d) +ℚ d} (+-pos 0<d 0<d))

        0<b : 0ℚᵘ < b
        0<b = <-trans (up 0≤t) (lt-add {t +ℚ d} 0<d)

        0<β : 0ℚᵘ < β
        0<β = <-trans (up 0≤u) above-u

        n′≤ : n′ ≤ ratC β
        n′≤ = ⊑rat (λ e me → <-trans (proj₂ (outside n′ (u +ℚ d) u-out) e me) above-u)

        member : mem (n ⊗ ratC a) (r *ℚ a₀)
        member = mem-mul {n} {ratC a} 0<r 0<a₀ mr (inj₁ a₀<a)

        small : β *ℚ b ≤ℚ r *ℚ a₀
        small = ℚP.≤-trans (ℚP.*-monoʳ-≤-nonNeg β {{nonneg (<-≤ 0<β)}} (<-≤ (lt-add {b} (+-pos 0<d 0<d)))) le

        refute : Sees X μ v w a b → ⊥
        refute (U , U≤1 , on , pu) = <-irrefl ≃-refl
          (<-≤-trans (below-mul {ratC β} {ratC b} 0<β 0<b (below-rat 0<β) (below-rat 0<b) _ (ap both _ member)) small)
          where
            both : (n * ratC a) ≤ (ratC β * ratC b)
            both = ≤-trans (compare U a₀ a b 0<a₀ a₀<a U≤1 pu (λ p h → rat⊑ (proj₁ (on p h))
                , ⊑rat (proj₂ (outside (map w ⟨$⟩ p) b (proj₂ (on p h))))))
              (⊗-mono n′≤ (⊑-refl {ratC b}))

        absurd : ⊥
        absurd = refute (seen a (t +ℚ d) b ma t-out (lt-add {t +ℚ d} 0<d))

      -- a rational q that n′ w(x) does not contain is not in n v(x)
      module Excluded (x : Pt X) (q : ℚᵘ) (no : mem (n′ ⊗ (map w ⟨$⟩ x)) q → ⊥) where
        y = map w ⟨$⟩ x
        0≤q = proj₁ (outside (n′ ⊗ y) q no)
        below-q = proj₂ (outside (n′ ⊗ y) q no)

        bn′ = bound-of n′ (fin-of {n′} {massP {X} (reweightPre {X} w μ)} (trans (*-comm _ _) hn′))

        fin-q : Σ ℚᵘ (λ ρ → mem (ratC (q +ℚ 1ℚᵘ)) ρ → ⊥)
        fin-q = q +ℚ 1ℚᵘ , λ { (inj₁ lt) → <-irrefl ≃-refl lt
                              ; (inj₂ lt) → <-irrefl ≃-refl (<-trans (≤-<-trans 0≤q (lt-add {q} 0<1)) lt) }

        fin-y : Σ ℚᵘ (λ ρ → mem y ρ → ⊥)
        fin-y = finite-factor n′ y (ratC (q +ℚ 1ℚᵘ)) (pos-of {massP {X} (reweightPre {X} w μ)} {n′} hn′) fin-q
          (⊑rat (λ t mt → <-trans (below-q t mt) (lt-add {q} 0<1)))

        corners : ∀ {T} → q < T → Above n′ y T
        corners q<T = corner {n′} {y} 0≤q q<T below-q (proj₂ (proj₂ bn′))
          (proj₂ (proj₂ (bound-of y fin-y))) (proj₁ (proj₂ bn′)) (proj₁ (proj₂ (bound-of y fin-y)))

      scaled-≤ : ∀ x → Seen {X} μ v w x → (n * (map v ⟨$⟩ x)) ≤ (n′ * (map w ⟨$⟩ x))
      scaled-≤ x seen = mk⊑ (λ q mq → decide q mq (lem (mem (n′ ⊗ y) q)))
        where
          y = map w ⟨$⟩ x
          z = map v ⟨$⟩ x

          excluded : ∀ q → (mem (n′ ⊗ y) q → ⊥) → mem (n ⊗ z) q → ⊥
          excluded q no (inj₁ q<0) = no (inj₁ q<0)
          excluded q no (inj₂ (r₀ , a₀ , 0<r₀ , 0<a₀ , mr₀ , ma₀ , q≤)) = from (open′ n mr₀) (open′ z ma₀)
            where
              from : Σ ℚᵘ (λ r → r₀ < r × mem n r) → Σ ℚᵘ (λ a → a₀ < a × mem z a) → ⊥
              from (r , r₀<r , mr) (a , a₀<a , ma) = Contra.absurd x seen (<-trans 0<r₀ r₀<r) 0<a₀ a₀<a mr ma
                (Excluded.corners x q no (≤-<-trans q≤ (*-mono-<-posʳ 0<a₀ r₀<r)))

          decide : ∀ q → mem (n ⊗ z) q → mem (n′ ⊗ y) q ⊎ (mem (n′ ⊗ y) q → ⊥) → mem (n′ ⊗ y) q
          decide q _ (inj₁ h) = h
          decide q mq (inj₂ no) = ⊥-elim (excluded q no mq)

  private
    -- equal posteriors, tested on f, and their scaled weights
    module Both {X : QBS S} (μ : Pre (XW X)) (v w : Hom S X WQ) (n n′ : Cut)
        (hn : massP {X} (reweightPre {X} v μ) * n ≈ 1#) (hn′ : massP {X} (reweightPre {X} w μ) * n′ ≈ 1#)
        (same : SamePosterior {X} μ v w) (seen : ∀ x → Seen {X} μ v w x) (seen′ : ∀ x → Seen {X} μ w v x) where
      mv = massP {X} (reweightPre {X} v μ)
      mw = massP {X} (reweightPre {X} w μ)

      tested : ∀ f → n * ∫ᴹ {X} μ (mulH {X} v f) ≈ n′ * ∫ᴹ {X} μ (mulH {X} w f)
      tested f = trans (*-cong refl (sym (∫ᴹ-reweight {X} v μ f))) (trans (sym (∫-normPre {X} (reweightPre {X} v μ) n hn f))
        (trans (same n n′ hn hn′ f) (trans (∫-normPre {X} (reweightPre {X} w μ) n′ hn′ f)
          (*-cong refl (∫ᴹ-reweight {X} w μ f)))))

      scaled : ∀ x → n * (map v ⟨$⟩ x) ≈ n′ * (map w ⟨$⟩ x)
      scaled x = ≤-antisym (scaled-≤ {X} μ v w n n′ hn hn′ tested x (seen x))
        (scaled-≤ {X} μ w v n′ n hn′ hn (λ f → sym (tested f)) x (seen′ x))

      cancel : ∀ {p q} → (n * n′) * p ≈ (n * n′) * q → p ≈ q
      cancel {p} {q} e = trans (sym (back p)) (trans (*-cong refl e) (back q))
        where
          back : ∀ t → (mv * mw) * ((n * n′) * t) ≈ t
          back t = trans (solve 5 (λ a b c d t → (a :* b) :* ((c :* d) :* t) := ((a :* c) :* (b :* d)) :* t) refl mv mw n n′ t)
            (trans (*-cong (trans (*-cong hn hn′) (*-identityˡ 1#)) refl) (*-identityˡ t))

  full-head : FullHead
  full-head {X} μ v w (n , hn) (n′ , hn′) same seen seen′ x₀ x₁ = cancel (trans (sym (regroup _ _ _ _))
      (trans (*-cong (scaled x₀) (sym (scaled x₁))) (trans (*-comm _ _) (regroup _ _ _ _))))
    where
      open Both {X} μ v w n n′ hn hn′ same seen seen′
      regroup : ∀ a b c d → (a * b) * (c * d) ≈ (a * c) * (b * d)
      regroup = solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* c) :* (b :* d)) refl

  ----------------------------------------------------------------------------

  ratio-proportional : RatioProportional
  ratio-proportional {X} v w x₀ (pv , bv) (pw , bw) same =
    c , (PosQ-mul {map v ⟨$⟩ x₀} {iy} pv (pos-of {y₀} {iy} (proj₂ inverse)) , SubSemiring.Is-* finite bv bound-iy) , factor
    where
      y₀ = map w ⟨$⟩ x₀

      fin-y₀ : Σ ℚᵘ (λ ρ → mem y₀ ρ → ⊥)
      fin-y₀ = proj₁ (bnd-rat y₀ bw) , λ m → <-irrefl ≃-refl (proj₂ (bnd-rat y₀ bw) _ m)

      inverse = inverse-of y₀ pw fin-y₀
      iy = proj₁ inverse

      bound-iy : Bnd iy
      bound-iy = rat-bnd iy (let b = bound-of iy (fin-of {iy} {y₀} (trans (*-comm _ _) (proj₂ inverse))) in
        proj₁ b , proj₂ (proj₂ b))

      c = (map v ⟨$⟩ x₀) * iy

      factor : ∀ x → map v ⟨$⟩ x ≈ c * (map w ⟨$⟩ x)
      factor x = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym (proj₂ inverse)))
        (trans (sym (*-assoc _ _ _)) (trans (*-cong (same x x₀) refl)
          (solve 3 (λ a b i → (a :* b) :* i := (a :* i) :* b) refl (map v ⟨$⟩ x₀) (map w ⟨$⟩ x) iy))))
