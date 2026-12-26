{-# OPTIONS --safe --without-K #-}

-- Semiring algebra for the quadratic KL bound (plan 07, item 83; used by `Continuous/ExpSieveQuad`).
-- Over an ω-semiring whose order is total, with differences `split` and cancellation `cancel+` for finite elements:
--   * `cosh-mono`: if t t′ = 1 = a a′ and t, t′ both lie in [a′, a], then t + t′ ≤ a + a′;
--   * `am-gm`: 4 A B ≤ (A + B)²;
--   * `product-bound`: A + B ≤ m and m² ≤ 4 X give A B ≤ X.
-- Over any commutative ring (`ExpSieveQuadRing`): `recentre`, `back`, `split-ratio` and `swap-diff`, the exponents used there.
-- Route: write the larger element as the smaller plus a difference, expand, and cancel the finite part.
open import Level using (suc; zero)
open import QBS.Analysis.Omega using (OmegaSemiring)

module QBS.Continuous.ExpSieveQuadAlg where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; [_,_]′)
open import Algebra.Bundles using (CommutativeRing)

module ExpSieveQuadAlg (A : OmegaSemiring (suc zero))
  (Fin : OmegaSemiring.Carrier A → Set₁)
  (total : ∀ a b → OmegaSemiring._≤_ A a b ⊎ OmegaSemiring._≤_ A b a)
  (split : ∀ a b → Fin a → OmegaSemiring._≤_ A a b → Σ (OmegaSemiring.Carrier A) (λ d →
    OmegaSemiring._≈_ A b (OmegaSemiring._+_ A a d)))
  (cancel+ : ∀ c a b → Fin c → OmegaSemiring._≤_ A (OmegaSemiring._+_ A c a) (OmegaSemiring._+_ A c b) →
    OmegaSemiring._≤_ A a b)
  (Fin-1 : Fin (OmegaSemiring.1# A))
  (Fin-+ : ∀ a b → Fin a → Fin b → Fin (OmegaSemiring._+_ A a b))
  (Fin-* : ∀ a b → Fin a → Fin b → Fin (OmegaSemiring._*_ A a b))
  where
  open OmegaSemiring A
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

  private
    four : Carrier
    four = (1# + 1#) * (1# + 1#)

    *1 : ∀ {t u} → u ≤ 1# → t * u ≤ t
    *1 {t} le = ≤-trans (*-mono t le) (≤-reflexive (*-identityʳ t))

    -- t′ ≤ t and t t′ = 1 give t′ ≤ 1 ≤ t
    around-one : ∀ t t′ → t * t′ ≈ 1# → t′ ≤ t → (t′ ≤ 1#) × (1# ≤ t)
    around-one t t′ inv le = low , high
      where
        above : 1# ≤ t′ → t′ ≤ 1#
        above l = ≤-trans (≤-reflexive (sym (*-identityˡ t′)))
          (≤-trans (≤-trans (≤-reflexive (*-comm 1# t′)) (≤-trans (*-mono t′ (≤-trans l le))
            (≤-reflexive (*-comm t′ t)))) (≤-reflexive inv))
        below : t ≤ 1# → 1# ≤ t
        below h = ≤-trans (≤-reflexive (sym inv)) (*1 (≤-trans le h))
        low : t′ ≤ 1#
        low = [ (λ l → l) , above ]′ (total t′ 1#)
        high : 1# ≤ t
        high = [ below , (λ h → h) ]′ (total t 1#)

    module Ordered (t t′ a a′ : Carrier) (ft : Fin t) (fa′ : Fin a′) (tt : t * t′ ≈ 1#) (aa : a * a′ ≈ 1#)
      (le : t′ ≤ t) (ta : t ≤ a) (at′ : a′ ≤ t′) where

      d d′ : Carrier
      d = proj₁ (split t a ft ta)
      d′ = proj₁ (split a′ t′ fa′ at′)

      a≈ : a ≈ t + d
      a≈ = proj₂ (split t a ft ta)

      t′≈ : t′ ≈ a′ + d′
      t′≈ = proj₂ (split a′ t′ fa′ at′)

      cross : t * d′ ≈ d * a′ → d′ ≤ d
      cross e = ≤-trans (≤-reflexive (sym (*-identityˡ d′)))
        (≤-trans (≤-trans (≤-reflexive (*-comm 1# d′)) (≤-trans (*-mono d′ (proj₂ (around-one t t′ tt le)))
          (≤-reflexive (*-comm d′ t)))) (≤-trans (≤-reflexive e)
          (*1 (≤-trans at′ (proj₁ (around-one t t′ tt le))))))

      products : t * d′ ≈ d * a′
      products = ≤-antisym (cancel+ (t * a′) _ _ fin (≤-reflexive eq)) (cancel+ (t * a′) _ _ fin (≤-reflexive (sym eq)))
        where
          fin : Fin (t * a′)
          fin = Fin-* t a′ ft fa′
          eq : t * a′ + t * d′ ≈ t * a′ + d * a′
          eq = trans (sym (distribˡ t a′ d′)) (trans (*-cong refl (sym t′≈)) (trans tt
            (trans (sym aa) (trans (*-cong a≈ refl) (distribʳ a′ t d)))))

      bound : t + t′ ≤ a + a′
      bound = ≤-trans (≤-reflexive (trans (+-cong refl t′≈) (sym (+-assoc t a′ d′))))
        (≤-trans (+-mono (≤-refl {t + a′}) (cross products))
          (≤-reflexive (trans (solve 3 (λ t a d → t :+ a :+ d := t :+ d :+ a) refl t a′ d)
            (+-cong (sym a≈) refl))))

  cosh-mono : ∀ t t′ a a′ → Fin t → Fin t′ → Fin a′ → t * t′ ≈ 1# → a * a′ ≈ 1# →
    t ≤ a → t′ ≤ a → a′ ≤ t → a′ ≤ t′ → t + t′ ≤ a + a′
  cosh-mono t t′ a a′ ft ft′ fa′ tt aa ta t′a at at′ =
    [ (λ le → Ordered.bound t t′ a a′ ft fa′ tt aa le ta at′)
    , (λ le → ≤-trans (≤-reflexive (+-comm t t′))
        (Ordered.bound t′ t a a′ ft′ fa′ (trans (*-comm t′ t) tt) aa le t′a at))
    ]′ (total t′ t)

  private
    am-gm-le : ∀ x y → Fin x → x ≤ y → four * (x * y) ≤ (x + y) * (x + y)
    am-gm-le x y fx le = ≤-trans (≤-+ʳ {four * (x * y)} {d * d})
      (≤-reflexive (trans (+-cong (*-cong refl (*-cong refl e)) refl)
        (trans (solve 2 (λ x d → (con 2 :* con 2) :* (x :* (x :+ d)) :+ d :* d := (x :+ (x :+ d)) :* (x :+ (x :+ d)))
          refl x d) (*-cong (+-cong refl (sym e)) (+-cong refl (sym e))))))
      where
        d = proj₁ (split x y fx le)
        e = proj₂ (split x y fx le)

  am-gm : ∀ x y → Fin x → Fin y → four * (x * y) ≤ (x + y) * (x + y)
  am-gm x y fx fy =
    [ am-gm-le x y fx
    , (λ le → ≤-trans (≤-reflexive (*-cong refl (*-comm x y)))
        (≤-trans (am-gm-le y x fy le) (≤-reflexive (*-cong (+-comm y x) (+-comm y x)))))
    ]′ (total x y)

  private
    -- the case x ≤ y: the difference is at most 0
    four-cancel-le : ∀ x y → Fin x → x ≤ y → four * y ≤ four * x → y ≤ x
    four-cancel-le x y fx l le = ≤-trans (≤-reflexive e) (≤-trans (+-mono (≤-refl {x}) d0) (≤-reflexive (+-identityʳ x)))
      where
        d = proj₁ (split x y fx l)
        e = proj₂ (split x y fx l)
        fin : Fin (four * x)
        fin = Fin-* four x (Fin-* _ _ (Fin-+ _ _ Fin-1 Fin-1) (Fin-+ _ _ Fin-1 Fin-1)) fx
        quad : four * d ≈ d + (d + d + d)
        quad = solve 1 (λ d → (con 1 :+ con 1) :* (con 1 :+ con 1) :* d := d :+ (d :+ d :+ d)) refl d
        d0 : d ≤ 0#
        d0 = ≤-trans (≤-+ʳ {d} {d + d + d}) (≤-trans (≤-reflexive (sym quad))
          (cancel+ (four * x) _ _ fin (≤-trans (≤-reflexive (trans (sym (distribˡ four x d)) (*-cong refl (sym e))))
            (≤-trans le (≤-reflexive (sym (+-identityʳ (four * x))))))))

    four-cancel : ∀ x y → Fin x → four * y ≤ four * x → y ≤ x
    four-cancel x y fx le = [ (λ l → l) , (λ l → four-cancel-le x y fx l le) ]′ (total y x)

  product-bound : ∀ x y m z → Fin x → Fin y → Fin z → x + y ≤ m → m * m ≤ four * z → x * y ≤ z
  product-bound x y m z fx fy fz sum sq =
    four-cancel z (x * y) fz (≤-trans (am-gm x y fx fy) (≤-trans (≤-trans (*-mono (x + y) sum)
      (≤-trans (≤-reflexive (*-comm (x + y) m)) (*-mono m sum))) sq))

-- ring identities for the signed exponents; negatives are variables of the semiring solver, then cancelled
module ExpSieveQuadRing {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R
  open import Algebra.Properties.Ring ring using (-‿+-comm; -‿involutive)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring

  -- (d − o) + (o + (w − d)) ≈ w
  recentre : ∀ d o w → (d + - o) + (o + (w + - d)) ≈ w
  recentre d o w = trans
    (solve 5 (λ d n o w m → (d :+ n) :+ (o :+ (w :+ m)) := w :+ ((d :+ m) :+ (o :+ n))) refl d (- o) o w (- d))
    (trans (+-cong refl (trans (+-cong (-‿inverseʳ d) (-‿inverseʳ o)) (+-identityˡ 0#))) (+-identityʳ w))

  -- a − (a − b) ≈ b
  back : ∀ a b → a + - (a + - b) ≈ b
  back a b = trans (+-cong refl (trans (sym (-‿+-comm a (- b))) (+-cong refl (-‿involutive b))))
    (trans (sym (+-assoc a (- a) b)) (trans (+-cong (-‿inverseʳ a) refl) (+-identityˡ b)))

  -- (a − l) − (b − m) ≈ (a − b) + (−l + m)
  split-ratio : ∀ a b l m → (a + - l) + - (b + - m) ≈ (a + - b) + (- l + m)
  split-ratio a b l m = trans
    (+-cong refl (trans (sym (-‿+-comm b (- m))) (+-cong refl (-‿involutive m))))
    (solve 4 (λ a l y m → (a :+ l) :+ (y :+ m) := (a :+ y) :+ (l :+ m)) refl a (- l) (- b) m)

  -- −(a − b) ≈ b − a
  swap-diff : ∀ a b → - (a + - b) ≈ b + - a
  swap-diff a b = trans (sym (-‿+-comm a (- b))) (trans (+-cong refl (-‿involutive b)) (+-comm (- a) b))
