{-# OPTIONS --safe --without-K #-}

-- Algebra, cuts and rationals for the peak argument (plan 07, "What the head learns"; used by `HeadsPeak`):
--   * `PointAlg R`, over an ordered semiring: the two pointwise bounds `upper-point` and `lower-point`, rearrangements,
--     and `cancel-unit` (cancellation of an invertible factor in an inequality);
--   * `rat⊑`, `⊑rat`, `rat-add`, `dominate`: rational cuts, their sums, and x ≤ h y from a rational bound of x;
--   * `eventually-smaller`: rᵏ N ≤ w sᵏ for all large k when 0 < r < s and 0 < w;
--   * `corner`: for finite cuts x, y with x y below q < T, rationals just above x and y whose product is at most T.
-- Route: `eventually-smaller` is `NuisanceProfileAlg.no-geometric` read classically.  `corner` walks a grid of mesh d up to the
-- first point outside x (`first-outside`), and the same for y; then (u + 4d)(v + 4d) = u v + 4d (u + v + 4d).
module QBS.Inference.HeadsPeakAlg where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_≤_ to _≤ℕ_)
open import Data.Nat.Properties using (n≤1+n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Rational.Unnormalised.Base using (ℚᵘ; 0ℚᵘ; 1ℚᵘ; _+_; _*_; -_; _<_; _≤_; _≃_)
import Data.Rational.Unnormalised.Properties as P
open import Data.Rational.Unnormalised.Solver using (module +-*-Solver)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Algebra.Properties.CommutativeSemiring.Exp as Exp

open import QBS.Analysis.LowerReals using (Cut; _⊑_; mk⊑; _⊕_; _⊗_)
open import QBS.Analysis.Omega using (OrderedSemiring)
open import QBS.Analysis.RationalLemmas hiding (≤-+ʳ)
open import QBS.Analysis.LowerInverse using (pos-of-inverse)
open import QBS.Analysis.MeasFun using (ratC)
open import QBS.Classical using (LEM₀)
open import QBS.Inference.NuisanceProfileAlg using (Below; powQ; mem-mul; no-geometric)
open Cut
open _⊑_

----------------------------------------------------------------------------
-- over an ordered semiring

module PointAlg {ℓ} (R : OrderedSemiring ℓ) where
  open OrderedSemiring R using (commutativeSemiring)
    renaming ( _≈_ to _≈R_; _≤_ to _≤R_; _+_ to _⊞_; _*_ to _·_; 1# to 1R; refl to reflR; sym to symR; trans to transR
             ; *-cong to ·-cong; *-assoc to ·-assoc; *-comm to ·-comm; *-identityˡ to ·-identityˡ; +-comm to ⊞-comm
             ; *-identityʳ to ·-identityʳ; ≤-trans to ≤R-trans; ≤-reflexive to ≤R-reflexive; ≤-refl to ≤R-refl )
  open OrderedSemiring R using (≤-+ʳ; *-mono)
  open Exp commutativeSemiring using (_^_; ^-homo-*)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:*_; _:=_)

  ·-mono : ∀ {a b c d} → a ≤R b → c ≤R d → (a · c) ≤R (b · d)
  ·-mono {a} {b} {c} {d} h g = ≤R-trans (*-mono a g)
    (≤R-trans (≤R-reflexive (·-comm a d)) (≤R-trans (*-mono d h) (≤R-reflexive (·-comm d b))))

  ^-mono : ∀ {x y} → x ≤R y → ∀ m → (x ^ m) ≤R (y ^ m)
  ^-mono h zero = ≤R-refl
  ^-mono h (suc m) = ·-mono h (^-mono h m)

  private
    ≤-+ˡ : ∀ {a b} → b ≤R (a ⊞ b)
    ≤-+ˡ {a} {b} = ≤R-trans ≤-+ʳ (≤R-reflexive (⊞-comm b a))

    tail : ∀ {z r} → z ≤R r → ∀ k m₀ → (z ^ (k Data.Nat.Base.+ m₀)) ≤R ((r ^ k) · (z ^ m₀))
    tail {z} h k m₀ = ≤R-trans (≤R-reflexive (^-homo-* z k m₀)) (·-mono (^-mono h k) ≤R-refl)

  upper-point : ∀ {z r l b} → (z ≤R r) ⊎ (l ≤R b) → ∀ k m₀ →
    (l · (z ^ (k Data.Nat.Base.+ m₀))) ≤R ((b · (1R · (z ^ (k Data.Nat.Base.+ m₀)))) ⊞ ((r ^ k) · (l · (z ^ m₀))))
  upper-point {l = l} {b} (inj₂ h) k m₀ =
    ≤R-trans (·-mono h (≤R-reflexive (symR (·-identityˡ _)))) ≤-+ʳ
  upper-point {z} {r} {l} (inj₁ h) k m₀ = ≤R-trans (·-mono ≤R-refl (tail h k m₀))
    (≤R-trans (≤R-reflexive (solve 3 (λ l p q → l :* (p :* q) := p :* (l :* q)) reflR l (r ^ k) (z ^ m₀))) ≤-+ˡ)

  lower-point : ∀ {z r l a} → (z ≤R r) ⊎ (a ≤R l) → ∀ k m₀ →
    (a · (1R · (z ^ (k Data.Nat.Base.+ m₀)))) ≤R ((l · (z ^ (k Data.Nat.Base.+ m₀))) ⊞ ((a · (r ^ k)) · (1R · (z ^ m₀))))
  lower-point (inj₂ h) k m₀ = ≤R-trans (·-mono h (≤R-reflexive (·-identityˡ _))) ≤-+ʳ
  lower-point {z} {r} {l} {a} (inj₁ h) k m₀ =
    ≤R-trans (·-mono ≤R-refl (≤R-trans (≤R-reflexive (·-identityˡ _)) (tail h k m₀)))
      (≤R-trans (≤R-reflexive (transR (symR (·-assoc _ _ _)) (·-cong reflR (symR (·-identityˡ _))))) ≤-+ˡ)

  cross : ∀ a b x y → ((a · x) · (b · y)) ≈R ((a · b) · (x · y))
  cross = solve 4 (λ a b x y → (a :* x) :* (b :* y) := (a :* b) :* (x :* y)) reflR

  cross′ : ∀ a b x y → ((a · y) · (b · x)) ≈R ((a · b) · (x · y))
  cross′ = solve 4 (λ a b x y → (a :* y) :* (b :* x) := (a :* b) :* (x :* y)) reflR

  cancel-unit : ∀ {x y z n} → (z · n) ≈R 1R → (x · z) ≤R (y · z) → x ≤R y
  cancel-unit {x} {y} {z} {n} inv h =
    ≤R-trans (≤R-reflexive (symR (back x))) (≤R-trans (·-mono h ≤R-refl) (≤R-reflexive (back y)))
    where
      back : ∀ w → ((w · z) · n) ≈R w
      back w = transR (·-assoc w z n) (transR (·-cong reflR inv) (·-identityʳ w))

----------------------------------------------------------------------------
-- rational cuts

rat⊑ : ∀ {x a} → mem x a → ratC a ⊑ x
rat⊑ {x} m = mk⊑ (λ { s (inj₁ s<a) → down x (<-≤ s<a) m ; s (inj₂ s<0) → neg x s<0 })

⊑rat : ∀ {x b} → Below x b → x ⊑ ratC b
⊑rat h = mk⊑ (λ q m → inj₁ (h q m))

below-rat : ∀ {a} → 0ℚᵘ < a → Below (ratC a) a
below-rat 0<a q (inj₁ q<a) = q<a
below-rat 0<a q (inj₂ q<0) = <-trans q<0 0<a

-- a cut lies below any rational that is not in it
outside : ∀ (x : Cut) q → (mem x q → ⊥) → 0ℚᵘ ≤ q × Below x q
outside x q nx = positive (neg-or-nonneg q) , λ z mz → pick z mz (≤-or-> q z)
  where
    positive : q < 0ℚᵘ ⊎ 0ℚᵘ ≤ q → 0ℚᵘ ≤ q
    positive (inj₁ q<0) = ⊥-elim (nx (neg x q<0))
    positive (inj₂ h) = h
    pick : ∀ z → mem x z → q ≤ z ⊎ z < q → z < q
    pick z mz (inj₁ q≤z) = ⊥-elim (nx (down x q≤z mz))
    pick z mz (inj₂ z<q) = z<q

rat-add : ∀ {b c} → 0ℚᵘ < b → 0ℚᵘ < c → (ratC b ⊕ ratC c) ⊑ ratC (b + c)
rat-add 0<b 0<c = mk⊑ (λ { q (r , s , mr , ms , le) →
  inj₁ (≤-<-trans le (+-mono-< (below-rat 0<b r mr) (below-rat 0<c s ms))) })

open +-*-Solver using () renaming (solve to ℚsolve; _:+_ to _⊹_; _:*_ to _⊛_; :-_ to ⊝_; _:=_ to _≜_)

-- x lies below X ≤ h w with w in y: then x ≤ (h + h) y
dominate : ∀ {x y X h w} → Below x X → mem y w → 0ℚᵘ < h → 0ℚᵘ < w → X ≤ h * w → x ⊑ (ratC (h + h) ⊗ y)
dominate {x} {y} {X} {h} {w} bx my 0<h 0<w le = mk⊑ (λ q mq →
  down (ratC (h + h) ⊗ y) (<-≤ (<-≤-trans (bx q mq) le))
    (mem-mul {ratC (h + h)} {y} 0<h 0<w (inj₁ h<2h) my))
  where
    h<2h : h < h + h
    h<2h = ≃-<ˡ (+-identityʳ h) (+-mono-≤-< (≤-refl {h}) 0<h)

module Eventually (lem : LEM₀) where

  private
    module Geometric (r s N w : ℚᵘ) where
      Fits : ℕ → Set
      Fits k = powQ r k * N ≤ w * powQ s k

      Good Beaten : Set
      Good = Σ ℕ (λ K → ∀ k → K ≤ℕ k → Fits k)
      Beaten = ∀ M → Σ ℕ (λ m → M ≤ℕ m × w * powQ s m < N * powQ r m)

      -- if no m ≥ M beats the bound, every k ≥ M fits
      fit : ∀ M → (Σ ℕ (λ m → M ≤ℕ m × w * powQ s m < N * powQ r m) → ⊥) → ∀ k → M ≤ℕ k → Fits k
      fit M none k M≤k = decide (≤-or-> (powQ r k * N) (w * powQ s k))
        where
          decide : Fits k ⊎ w * powQ s k < powQ r k * N → Fits k
          decide (inj₁ h) = h
          decide (inj₂ h) = ⊥-elim (none (k , M≤k , ≃-<ʳ (P.*-comm (powQ r k) N) h))

      fails : (Good → ⊥) → Beaten
      fails bad M = choose (lem (Σ ℕ (λ m → M ≤ℕ m × w * powQ s m < N * powQ r m)))
        where
          choose : _ ⊎ _ → Σ ℕ (λ m → M ≤ℕ m × w * powQ s m < N * powQ r m)
          choose (inj₁ h) = h
          choose (inj₂ none) = ⊥-elim (bad (M , fit M none))

  eventually-smaller : ∀ {r s N w} → 0ℚᵘ < r → r < s → 0ℚᵘ < w →
    Σ ℕ (λ K → ∀ k → K ≤ℕ k → powQ r k * N ≤ w * powQ s k)
  eventually-smaller {r} {s} {N} {w} 0<r r<s 0<w = pick (lem Good)
    where
      open Geometric r s N w
      pick : Good ⊎ (Good → ⊥) → Good
      pick (inj₁ g) = g
      pick (inj₂ bad) = ⊥-elim (no-geometric 0<w 0<r r<s (fails bad))

----------------------------------------------------------------------------
-- rationals just above two finite cuts

module Corner (lem : LEM₀) where

  -- the last grid point inside x (or 0), one mesh below a point outside
  Outside : Cut → ℚᵘ → ℚᵘ → Set
  Outside x d u = (u ≃ 0ℚᵘ ⊎ (0ℚᵘ < u × mem x u)) × (mem x (u + d) → ⊥)

  private
    first-outside : ∀ x {d} → 0ℚᵘ < d → ∀ n → (mem x (nat (suc n) * d) → ⊥) → Σ ℚᵘ (Outside x d)
    first-outside x {d} 0<d zero out = 0ℚᵘ , inj₁ ≃-refl ,
      λ m → out (down x (≤-≃ (≃-trans (nat-suc* 0 d) (+-cong (*-zeroˡ d) (≃-refl {d})))) m)
    first-outside x {d} 0<d (suc n) out = pick (lem (mem x (nat (suc n) * d)))
      where
        0<nd : 0ℚᵘ < nat (suc n) * d
        0<nd = <-≤-trans 0<d (≤-trans (≤-≃ (≃-sym (≃-trans (+-cong (*-zeroˡ d) (≃-refl {d})) (+-identityˡ d))))
          (≤-trans (+-mono-≤ (*-mono-≤-nnʳ (<-≤ 0<d) (nat-nonneg n)) (≤-refl {d})) (≤-≃ (≃-sym (nat-suc* n d)))))
        pick : mem x (nat (suc n) * d) ⊎ (mem x (nat (suc n) * d) → ⊥) → Σ ℚᵘ (Outside x d)
        pick (inj₂ no) = first-outside x 0<d n no
        pick (inj₁ m) = nat (suc n) * d , inj₂ (0<nd , m) , λ m′ → out (down x (≤-≃ (nat-suc* (suc n) d)) m′)

    walk : ∀ x {d X} → Below x X → 0ℚᵘ < d → Σ ℚᵘ (Outside x d)
    walk x {d} {X} bx 0<d = first-outside x 0<d (proj₁ ar) out
      where
        ar = arch X 0<d
        out : mem x (nat (suc (proj₁ ar)) * d) → ⊥
        out m = <-irrefl ≃-refl (<-≤-trans (bx _ m) (≤-trans (proj₂ ar) (*-mono-≤-nnʳ (<-≤ 0<d) (nat-mono (n≤1+n _)))))

    -- a mesh at most 1 with C d ≤ gap: d = gap / (C + gap)
    module Mesh {C gap : ℚᵘ} (0<C : 0ℚᵘ < C) (0<g : 0ℚᵘ < gap) where
      den i d : ℚᵘ
      den = C + gap
      0<den : 0ℚᵘ < den
      0<den = +-pos 0<C 0<g
      i = proj₁ (inv 0<den)
      d = gap * i
      0<i : 0ℚᵘ < i
      0<i = pos-of-inverse 0<den (proj₂ (inv 0<den))
      0<d : 0ℚᵘ < d
      0<d = *-pos 0<g 0<i
      unit : den * i ≃ 1ℚᵘ
      unit = ≃-trans (P.*-comm den i) (proj₂ (inv 0<den))
      d≤1 : d ≤ 1ℚᵘ
      d≤1 = ≤-trans (*-mono-≤-nnʳ (<-≤ 0<i) (≤-trans (≤-≃ (≃-sym (+-identityˡ gap))) (+-mono-≤ (<-≤ 0<C) (≤-refl {gap}))))
        (≤-≃ unit)
      cd : C * d ≤ gap
      cd = ≤-trans (*-mono-≤-nnʳ (<-≤ 0<d) (≤-trans (≤-≃ (≃-sym (+-identityʳ C))) (+-mono-≤ (≤-refl {C}) (<-≤ 0<g))))
        (≤-≃ (≃-trans (ℚsolve 3 (λ D g i → D ⊛ (g ⊛ i) ≜ g ⊛ (D ⊛ i)) ≃-refl den gap i)
          (≃-trans (*-cong (≃-refl {gap}) unit) (P.*-identityʳ gap))))

  private
    module Bound {x y : Cut} {q T X Y : ℚᵘ} (0≤q : 0ℚᵘ ≤ q) (xy : Below (x ⊗ y) q) (bx : Below x X) (by : Below y Y)
        (0<X : 0ℚᵘ < X) (0<Y : 0ℚᵘ < Y) where
      four : ℚᵘ → ℚᵘ
      four d = (d + d) + (d + d)
      C : ℚᵘ
      C = (X + Y) + four 1ℚᵘ

      nonneg-of : ∀ {z d u} → Outside z d u → 0ℚᵘ ≤ u
      nonneg-of (inj₁ e , _) = ≤-≃ (≃-sym e)
      nonneg-of (inj₂ (0<u , _) , _) = <-≤ 0<u

      under : ∀ {z d u Z} → Outside z d u → Below z Z → 0ℚᵘ < Z → u ≤ Z
      under (inj₁ e , _) bz 0<Z = ≤-trans (≤-≃ e) (<-≤ 0<Z)
      under (inj₂ (_ , m) , _) bz 0<Z = <-≤ (bz _ m)

      product : ∀ {d u v} → Outside x d u → Outside y d v → u * v ≤ q
      product {u = u} {v} (inj₁ e , _) _ = ≤-trans (≤-≃ (≃-trans (*-cong e (≃-refl {v})) (*-zeroˡ v))) 0≤q
      product {u = u} {v} (inj₂ _ , _) (inj₁ e , _) = ≤-trans (≤-≃ (≃-trans (*-cong (≃-refl {u}) e) (P.*-zeroʳ u))) 0≤q
      product (inj₂ (0<u , mu) , _) (inj₂ (0<v , mv) , _) = <-≤ (xy _ (mem-mul {x} {y} 0<u 0<v mu mv))

      square : ∀ {d u v} → 0ℚᵘ < d → d ≤ 1ℚᵘ → Outside x d u → Outside y d v → (u + four d) * (v + four d) ≤ q + (four C) * d
      square {d} {u} {v} 0<d d≤1 ou ov = ≤-trans (≤-≃ expand) (+-mono-≤ (product ou ov) rest)
        where
          expand : (u + four d) * (v + four d) ≃ u * v + four d * ((u + v) + four d)
          expand = ℚsolve 3 (λ u v d → (u ⊹ ((d ⊹ d) ⊹ (d ⊹ d))) ⊛ (v ⊹ ((d ⊹ d) ⊹ (d ⊹ d)))
            ≜ u ⊛ v ⊹ ((d ⊹ d) ⊹ (d ⊹ d)) ⊛ ((u ⊹ v) ⊹ ((d ⊹ d) ⊹ (d ⊹ d)))) ≃-refl u v d
          le : (u + v) + four d ≤ C
          le = +-mono-≤ (+-mono-≤ (under {x} ou bx 0<X) (under {y} ov by 0<Y)) (+-mono-≤ (+-mono-≤ d≤1 d≤1) (+-mono-≤ d≤1 d≤1))
          0≤4d : 0ℚᵘ ≤ four d
          0≤4d = <-≤ (+-pos (+-pos 0<d 0<d) (+-pos 0<d 0<d))
          rest : four d * ((u + v) + four d) ≤ four C * d
          rest = ≤-trans (*-mono-≤-nn 0≤4d le)
            (≤-≃ (ℚsolve 2 (λ d C → ((d ⊹ d) ⊹ (d ⊹ d)) ⊛ C ≜ ((C ⊹ C) ⊹ (C ⊹ C)) ⊛ d) ≃-refl d C))

  record Above (x y : Cut) (T : ℚᵘ) : Set where
    constructor above
    field
      d u v : ℚᵘ
      0<d : 0ℚᵘ < d
      0≤u : 0ℚᵘ ≤ u
      0≤v : 0ℚᵘ ≤ v
      u-out : mem x (u + d) → ⊥
      v-out : mem y (v + d) → ⊥
      le : (((u + d) + d) + (d + d)) * (((v + d) + d) + (d + d)) ≤ T

  private
    module Grid {x y : Cut} {q T X Y : ℚᵘ} (0≤q : 0ℚᵘ ≤ q) (q<T : q < T) (xy : Below (x ⊗ y) q) (bx : Below x X)
        (by : Below y Y) (0<X : 0ℚᵘ < X) (0<Y : 0ℚᵘ < Y) where
      open Bound {x} {y} {q} {T} {X} {Y} 0≤q xy bx by 0<X 0<Y public

      0<4 : ∀ {c} → 0ℚᵘ < c → 0ℚᵘ < four c
      0<4 0<c = +-pos (+-pos 0<c 0<c) (+-pos 0<c 0<c)

      0<C : 0ℚᵘ < C
      0<C = +-pos (+-pos 0<X 0<Y) (0<4 0<1)

      open Mesh {four C} {T + - q} (0<4 0<C) (pos-diff q<T) using (d; 0<d; d≤1; cd) public

      wu : Σ ℚᵘ (Outside x d)
      wu = walk x bx 0<d
      wv : Σ ℚᵘ (Outside y d)
      wv = walk y by 0<d

      shape : ∀ w → ((w + d) + d) + (d + d) ≃ w + four d
      shape w = ℚsolve 2 (λ w d → ((w ⊹ d) ⊹ d) ⊹ (d ⊹ d) ≜ w ⊹ ((d ⊹ d) ⊹ (d ⊹ d))) ≃-refl w d

      final : (((proj₁ wu + d) + d) + (d + d)) * (((proj₁ wv + d) + d) + (d + d)) ≤ T
      final = ≤-trans (≤-≃ (*-cong (shape (proj₁ wu)) (shape (proj₁ wv))))
        (≤-trans (square 0<d d≤1 (proj₂ wu) (proj₂ wv))
          (≤-trans (+-mono-≤ (≤-refl {q}) cd) (≤-≃ (add-sub q T))))

  corner : ∀ {x y q T X Y} → 0ℚᵘ ≤ q → q < T → Below (x ⊗ y) q → Below x X → Below y Y → 0ℚᵘ < X → 0ℚᵘ < Y → Above x y T
  corner {x} {y} {q} {T} {X} {Y} 0≤q q<T xy bx by 0<X 0<Y =
    above d (proj₁ wu) (proj₁ wv) 0<d (nonneg-of {x} (proj₂ wu)) (nonneg-of {y} (proj₂ wv)) (proj₂ (proj₂ wu))
      (proj₂ (proj₂ wv)) final
    where open Grid {x} {y} {q} {T} {X} {Y} 0≤q q<T xy bx by 0<X 0<Y
