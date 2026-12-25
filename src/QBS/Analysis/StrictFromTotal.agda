{-# OPTIONS --safe --without-K #-}

-- The strict order and the lattice of a total order with decidable `≤`, in the forms of a pseudo-order.  For
-- `x < y = ¬ y ≤ x` and `x # y = x < y ⊎ y < x`, over any total order on a setoid with decidable `≤`:
--   * `≤-stable` (¬ y < x → x ≤ y), `≤⇒≯`;
--   * `<-resp-≈`, `<-asym`, `<-cotrans`, `<-tight` (¬ y < x → ¬ x < y → x ≈ y), `#⇔<⊎>`, `<-isStrictPartialOrder`;
--   * `max` and `min`, congruent, with ¬ max x y < x, z < max x y → z < x ⊎ z < y, and dually.
-- Route: asymmetry is totality; cotransitivity and stability decide `≤`.  `max x y` is y or x by the case of totality, so
-- the splitting laws are that case split, and congruence follows from the least upper bound property and antisymmetry
-- (dually for `min`).  Plan 07, item 81.
open import Relation.Binary.Core using (Rel)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Binary.Structures using (IsTotalOrder)

module QBS.Analysis.StrictFromTotal {a ℓ ℓ₂} {S : Set a} {_≈_ : Rel S ℓ} {_≤_ : Rel S ℓ₂}
  (isTotalOrder : IsTotalOrder _≈_ _≤_) (_≤?_ : Decidable _≤_) where

open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.Definitions using (Asymmetric; Cotransitive; Transitive; Irreflexive; _Respects₂_)
open import Relation.Binary.Structures using (IsStrictPartialOrder)
open import Relation.Nullary.Decidable.Core using (yes; no; decidable-stable)
open import Relation.Nullary.Negation.Core using (¬_)

open IsTotalOrder isTotalOrder using (total; antisym; isEquivalence; module Eq)
  renaming (refl to ≤-refl; trans to ≤-trans; reflexive to ≤-reflexive)

infix 4 _<_ _#_
_<_ : Rel S ℓ₂
x < y = ¬ (y ≤ x)

_#_ : Rel S ℓ₂
x # y = x < y ⊎ y < x

≤-stable : ∀ {x y} → ¬ (y < x) → x ≤ y
≤-stable {x} {y} h = decidable-stable (x ≤? y) h

≤⇒≯ : ∀ {x y} → x ≤ y → ¬ (y < x)
≤⇒≯ h n = n h

<-resp-≈ : _<_ Respects₂ _≈_
<-resp-≈ = (λ e x<y y′≤x → x<y (≤-trans (≤-reflexive e) y′≤x))
         , (λ e x<y y≤x′ → x<y (≤-trans y≤x′ (≤-reflexive (Eq.sym e))))

<-asym : Asymmetric _<_
<-asym {x} {y} x<y y<x = [ y<x , x<y ]′ (total x y)

<-cotrans : Cotransitive _<_
<-cotrans {x} {y} x<y z with z ≤? x
... | no x<z = inj₁ x<z
... | yes z≤x = inj₂ (λ y≤z → x<y (≤-trans y≤z z≤x))

<-tight : ∀ {x y} → ¬ (y < x) → ¬ (x < y) → x ≈ y
<-tight p q = antisym (≤-stable p) (≤-stable q)

#⇔<⊎> : ∀ {x y} → x # y ⇔ (x < y ⊎ y < x)
#⇔<⊎> = mk⇔ (λ p → p) (λ p → p)

<-irrefl : Irreflexive _≈_ _<_
<-irrefl e x<y = x<y (≤-reflexive (Eq.sym e))

≤-<-trans : ∀ {x y z} → x ≤ y → y < z → x < z
≤-<-trans x≤y y<z z≤x = y<z (≤-trans z≤x x≤y)

<-trans : Transitive _<_
<-trans {x} {y} x<y y<z z≤x = [ (λ x≤y → y<z (≤-trans z≤x x≤y)) , (λ y≤x → x<y y≤x) ]′ (total x y)

<-isStrictPartialOrder : IsStrictPartialOrder _≈_ _<_
<-isStrictPartialOrder = record
  { isEquivalence = isEquivalence ; irrefl = <-irrefl ; trans = <-trans ; <-resp-≈ = <-resp-≈ }

------------------------------------------------------------------------
-- the lattice

max min : S → S → S
max x y = [ (λ _ → y) , (λ _ → x) ]′ (total x y)
min x y = [ (λ _ → x) , (λ _ → y) ]′ (total x y)

x≤max : ∀ x y → x ≤ max x y
x≤max x y with total x y
... | inj₁ x≤y = x≤y
... | inj₂ _ = ≤-refl

y≤max : ∀ x y → y ≤ max x y
y≤max x y with total x y
... | inj₁ _ = ≤-refl
... | inj₂ y≤x = y≤x

max-lub : ∀ {x y z} → x ≤ z → y ≤ z → max x y ≤ z
max-lub {x} {y} p q with total x y
... | inj₁ _ = q
... | inj₂ _ = p

min≤x : ∀ x y → min x y ≤ x
min≤x x y with total x y
... | inj₁ _ = ≤-refl
... | inj₂ y≤x = y≤x

min≤y : ∀ x y → min x y ≤ y
min≤y x y with total x y
... | inj₁ x≤y = x≤y
... | inj₂ _ = ≤-refl

min-glb : ∀ {x y z} → z ≤ x → z ≤ y → z ≤ min x y
min-glb {x} {y} p q with total x y
... | inj₁ _ = p
... | inj₂ _ = q

max-mono : ∀ {x x′ y y′} → x ≤ x′ → y ≤ y′ → max x y ≤ max x′ y′
max-mono {x′ = x′} {y′ = y′} p q = max-lub (≤-trans p (x≤max x′ y′)) (≤-trans q (y≤max x′ y′))

min-mono : ∀ {x x′ y y′} → x ≤ x′ → y ≤ y′ → min x y ≤ min x′ y′
min-mono {x} {y = y} p q = min-glb (≤-trans (min≤x x y) p) (≤-trans (min≤y x y) q)

max-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → max x y ≈ max x′ y′
max-cong e f = antisym (max-mono (≤-reflexive e) (≤-reflexive f))
  (max-mono (≤-reflexive (Eq.sym e)) (≤-reflexive (Eq.sym f)))

min-cong : ∀ {x x′ y y′} → x ≈ x′ → y ≈ y′ → min x y ≈ min x′ y′
min-cong e f = antisym (min-mono (≤-reflexive e) (≤-reflexive f))
  (min-mono (≤-reflexive (Eq.sym e)) (≤-reflexive (Eq.sym f)))

max-<-split : ∀ {x y z} → z < max x y → z < x ⊎ z < y
max-<-split {x} {y} h with total x y
... | inj₁ _ = inj₂ h
... | inj₂ _ = inj₁ h

min-<-split : ∀ {x y z} → min x y < z → x < z ⊎ y < z
min-<-split {x} {y} h with total x y
... | inj₁ _ = inj₁ h
... | inj₂ _ = inj₂ h
