{-# OPTIONS --safe --without-K #-}

-- The rationals as an ordered ring inside the signed values `Sg` over the extended non-negative reals (plan 08,
-- item 78).  `ratS p = rc p − rc (−p)`, where `LogRat.rc p` is the cut of max(p , 0):
--   * `ratS-cong`, `ratS-0`, `ratS-1`, `ratS-+`, `ratS-neg`, `ratS-*`: a ring homomorphism from `ℚᵘ`;
--   * `ratS-mono`, `ratS-reflect`: it preserves and reflects the order `SignedOrder._≤S_`, hence `ratS-injective`;
--   * the same for the normalised `ℚ` through `toℚᵘ`: `ratℚ` with `ratℚ-0`, `-1`, `-+`, `-neg`, `-*`, `-mono`,
--     `-reflect`, `-injective`;
--   * on the cuts themselves: `rc-⊕`, `rc-⊗` on non-negative arguments, `rc-⊕-sub`: rc (a + b) ⊑ rc a ⊕ rc b for all
--     a, b, and `rc-⊗ˡ`: rc a ⊗ rc b ≋ rc (a b) for a ≥ 0 and any b.
-- Route: every rational is a − b with a, b ≥ 0, rc p = rc a and rc (−p) = rc b (`Parts`), and on non-negative arguments
-- `rc` preserves sums and products (`LowerRealsArch.qC-add`, `ExpLower.qC-mul`; zero apart).  Each law then reduces to
-- an identity of rationals, by the ring solver.  Reflection cancels the finite witness (`LowerRealsNear.cancel-bnd-⊑`)
-- and separates the cuts by density.
module QBS.Continuous.RationalSigned where

open import Data.Nat.Base using (zero; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Data.Rational.Base as ℚ using (ℚ; toℚᵘ; 0ℚ; 1ℚ)
import Data.Rational.Properties as ℚ
open import Data.Rational.Unnormalised.Base using (ℚᵘ; _+_; _*_; -_; _<_; _≤_; _≃_)
import Data.Rational.Unnormalised.Properties as ℚᵘ
open import Data.Rational.Unnormalised.Solver using (module +-*-Solver)
open +-*-Solver using (solve; _:+_; _:*_; _:=_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Analysis.RationalLemmas renaming (nat to natℚ)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals
open import QBS.Analysis.LowerRealsArch using (qC-add)
open import QBS.Analysis.ExpLower using (qC-mul)
open import QBS.Analysis.LowerRealsNear using (BndQ; module Near)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Continuous.LogRat using (rc; rc≋qC; rc-mono)
open import QBS.Classical using (LEM₀)
open Cut
open _⊑_

module RationalSigned (lem : LEM₀) where
  open Bounded (LowerRealsOmega lem) using (Sg; module Sg; 0S; 1S; _+S_; _*S_; -S_; _−_[_,_]; Bnd; nat)
    renaming (_≃_ to _≃S_; mk≃ to mk≃S; ≃-sym to ≃S-sym; ≃-trans to ≃S-trans)
  open SignedOrder (LowerRealsOmega lem) using (_≤S_; mk≤S; ≃⇒≤S)
  open Near lem using (cancel-bnd-⊑)
  open SetoidReasoning (OmegaSemiring.setoid (LowerRealsOmega lem))

  ----------------------------------------------------------------------------
  -- the cuts rc p

  rc-cong : ∀ {p q} → p ≃ q → rc p ≋ rc q
  rc-cong e = rc-mono (≤-≃ e) , rc-mono (≤-≃ (≃-sym e))

  rc-nonpos : ∀ {p} → p ≤ 0ℚᵘ → rc p ≋ zeroC
  rc-nonpos le = mk⊑ (λ { t (inj₁ lt) → <-≤-trans lt le ; t (inj₂ lt) → lt }) , mk⊑ (λ t lt → inj₂ lt)

  rc-1 : rc 1ℚᵘ ≋ oneC
  rc-1 = mk⊑ (λ { t (inj₁ lt) → lt ; t (inj₂ lt) → <-trans lt 0<1 }) , mk⊑ (λ t lt → inj₁ lt)

  private
    -- a zero summand or factor
    ⊕-zero : ∀ {a b} → a ≤ 0ℚᵘ → 0ℚᵘ ≤ a → rc a ⊕ rc b ≋ rc (a + b)
    ⊕-zero {a} {b} a≤0 0≤a = ≋-trans (⊕-cong (rc-nonpos a≤0) ≋-refl) (≋-trans (⊕-identityˡ (rc b))
      (rc-cong (≃-sym (≃-trans (+-cong (≤-antisym a≤0 0≤a) ≃-refl) (+-identityˡ b)))))

    ⊗-zero : ∀ {a b} → a ≤ 0ℚᵘ → 0ℚᵘ ≤ a → rc a ⊗ rc b ≋ rc (a * b)
    ⊗-zero {a} {b} a≤0 0≤a = ≋-trans (⊗-cong (rc-nonpos a≤0) ≋-refl) (≋-trans (⊗-zeroˡ (rc b))
      (≋-sym (rc-nonpos (≤-≃ (≃-trans (*-cong (≤-antisym a≤0 0≤a) ≃-refl) (*-zeroˡ b))))))

  private
    -- a non-negative rational above the given one, with the same cut
    pos-part : ∀ p → Σ ℚᵘ (λ a → 0ℚᵘ ≤ a × p ≤ a × rc p ≋ rc a)
    pos-part p with pos-or-nonpos p
    ... | inj₁ 0<p = p , <-≤ 0<p , ≤-refl , ≋-refl
    ... | inj₂ p≤0 = 0ℚᵘ , ≤-refl , p≤0 , ≋-trans (rc-nonpos p≤0) (≋-sym (rc-nonpos ≤-refl))

  rc-⊕ : ∀ {a b} → 0ℚᵘ ≤ a → 0ℚᵘ ≤ b → rc a ⊕ rc b ≋ rc (a + b)
  rc-⊕ {a} {b} 0≤a 0≤b with pos-or-nonpos a | pos-or-nonpos b
  ... | inj₂ a≤0 | _ = ⊕-zero a≤0 0≤a
  ... | inj₁ _ | inj₂ b≤0 = ≋-trans (⊕-comm (rc a) (rc b)) (≋-trans (⊕-zero b≤0 0≤b) (rc-cong (+-comm b a)))
  ... | inj₁ 0<a | inj₁ 0<b = ≋-trans (⊕-cong (rc≋qC 0<a) (rc≋qC 0<b))
    (≋-trans (qC-add 0<a 0<b) (≋-sym (rc≋qC (+-pos 0<a 0<b))))

  rc-⊗ : ∀ {a b} → 0ℚᵘ ≤ a → 0ℚᵘ ≤ b → rc a ⊗ rc b ≋ rc (a * b)
  rc-⊗ {a} {b} 0≤a 0≤b with pos-or-nonpos a | pos-or-nonpos b
  ... | inj₂ a≤0 | _ = ⊗-zero a≤0 0≤a
  ... | inj₁ _ | inj₂ b≤0 = ≋-trans (⊗-comm (rc a) (rc b)) (≋-trans (⊗-zero b≤0 0≤b) (rc-cong (*-comm b a)))
  ... | inj₁ 0<a | inj₁ 0<b = ≋-trans (⊗-cong (rc≋qC 0<a) (rc≋qC 0<b))
    (≋-trans (qC-mul 0<a 0<b) (≋-sym (rc≋qC (*-pos 0<a 0<b))))

  -- `rc` is subadditive on all rationals: it keeps only the positive part of each argument
  rc-⊕-sub : ∀ a b → rc (a + b) ⊑ rc a ⊕ rc b
  rc-⊕-sub a b with pos-part a | pos-part b
  ... | a′ , 0≤a′ , a≤a′ , ea | b′ , 0≤b′ , b≤b′ , eb = ⊑-trans (rc-mono (+-mono-≤ a≤a′ b≤b′))
    (proj₁ (≋-trans (≋-sym (rc-⊕ 0≤a′ 0≤b′)) (⊕-cong (≋-sym ea) (≋-sym eb))))

  -- multiplicative as soon as one factor is non-negative
  rc-⊗ˡ : ∀ {a} b → 0ℚᵘ ≤ a → rc a ⊗ rc b ≋ rc (a * b)
  rc-⊗ˡ {a} b 0≤a with pos-or-nonpos b
  ... | inj₁ 0<b = rc-⊗ 0≤a (<-≤ 0<b)
  ... | inj₂ b≤0 = ≋-trans (⊗-cong ≋-refl (rc-nonpos b≤0)) (≋-trans (⊗-comm (rc a) zeroC)
    (≋-trans (⊗-zeroˡ (rc a)) (≋-sym (rc-nonpos (≤-resp ≃-refl (ℚᵘ.*-zeroʳ a)
      (ℚᵘ.*-monoʳ-≤-nonNeg a {{nonneg 0≤a}} b≤0))))))

  rc-reflect : ∀ {x y} → 0ℚᵘ ≤ y → rc x ⊑ rc y → x ≤ y
  rc-reflect {x} {y} 0≤y le with ≤-or-> x y
  ... | inj₁ h = h
  ... | inj₂ y<x with dense y<x
  ...   | t , y<t , t<x with ap le t (inj₁ t<x)
  ...     | inj₁ t<y = ⊥-elim (<-irrefl ≃-refl (<-trans y<t t<y))
  ...     | inj₂ t<0 = ⊥-elim (<-irrefl ≃-refl (<-≤-trans (<-trans y<t t<0) 0≤y))

  ----------------------------------------------------------------------------
  -- finiteness

  -- the natural numbers of the semiring are the rational ones
  rc-nat : ∀ k → rc (natℚ k) ≋ nat k
  rc-nat zero = rc-nonpos ≤-refl
  rc-nat (suc k) = begin
    rc (natℚ (suc k))        ≈⟨ rc-cong (nat-suc k) ⟩
    rc (natℚ k + 1ℚᵘ)        ≈⟨ ≋-sym (rc-⊕ (nat-nonneg k) (<-≤ 0<1)) ⟩
    rc (natℚ k) ⊕ rc 1ℚᵘ     ≈⟨ ⊕-cong (rc-nat k) rc-1 ⟩
    nat k ⊕ oneC             ≈⟨ ⊕-comm (nat k) oneC ⟩
    oneC ⊕ nat k ∎

  rc-fin : ∀ p → Bnd (rc p)
  rc-fin p = k , ⊑-trans (rc-mono le) (proj₁ (rc-nat k))
    where
      k = proj₁ (nat-bound p)
      le = proj₂ (nat-bound p)

  private
    fin-BndQ : ∀ {c} → Bnd c → BndQ c
    fin-BndQ (k , h) = natℚ k + 1ℚᵘ , λ r m → below r (ap (⊑-trans h (proj₂ (rc-nat k))) r m)
      where
        0<M = <-≤-trans 0<1 (≤-trans (≤-≃ (≃-sym (+-identityˡ 1ℚᵘ))) (+-mono-≤ (nat-nonneg k) ≤-refl))
        below : ∀ r → mem (rc (natℚ k)) r → r < natℚ k + 1ℚᵘ
        below r (inj₁ lt) = <-trans lt (lt-add 0<1)
        below r (inj₂ lt) = <-trans lt 0<M

  ----------------------------------------------------------------------------
  -- the embedding

  ratS : ℚᵘ → Sg
  ratS p = rc p − rc (- p) [ rc-fin p , rc-fin (- p) ]

  private
    -- p = a − b with a, b ≥ 0 the positive and negative parts
    record Parts (p : ℚᵘ) : Set₁ where
      constructor mkParts
      field
        a b : ℚᵘ
        0≤a : 0ℚᵘ ≤ a
        0≤b : 0ℚᵘ ≤ b
        sum : p + b ≃ a
        posᶜ : rc p ≋ rc a
        negᶜ : rc (- p) ≋ rc b

    parts : ∀ p → Parts p
    parts p with pos-or-nonpos p
    ... | inj₁ 0<p = mkParts p 0ℚᵘ (<-≤ 0<p) ≤-refl (+-identityʳ p) ≋-refl
      (≋-trans (rc-nonpos (ℚᵘ.neg-mono-≤ (<-≤ 0<p))) (≋-sym (rc-nonpos ≤-refl)))
    ... | inj₂ p≤0 = mkParts 0ℚᵘ (- p) ≤-refl (ℚᵘ.neg-mono-≤ p≤0) (+-inverseʳ p)
      (≋-trans (rc-nonpos p≤0) (≋-sym (rc-nonpos ≤-refl))) ≋-refl

    by-parts : ∀ {x y : Sg} → Sg.pos x ⊕ Sg.neg y ≋ Sg.pos y ⊕ Sg.neg x → x ≃S y
    by-parts e = mk≃S zeroC (0 , ⊑-refl) (⊕-cong e ≋-refl)

  ratS-cong : ∀ {p q} → p ≃ q → ratS p ≃S ratS q
  ratS-cong e = by-parts (⊕-cong (rc-cong e) (rc-cong (ℚᵘ.-‿cong (≃-sym e))))

  ratS-0 : ratS 0ℚᵘ ≃S 0S
  ratS-0 = by-parts (⊕-cong (rc-nonpos ≤-refl) (≋-sym (rc-nonpos ≤-refl)))

  ratS-1 : ratS 1ℚᵘ ≃S 1S
  ratS-1 = by-parts (⊕-cong rc-1 (≋-sym (rc-nonpos (ℚᵘ.neg-mono-≤ (<-≤ 0<1)))))

  ratS-neg : ∀ p → ratS (- p) ≃S -S ratS p
  ratS-neg p = by-parts (⊕-cong ≋-refl (≋-sym (rc-cong (ℚᵘ.neg-involutive p))))

  private
    +-id : ∀ {p q a b c d e f} → p + b ≃ a → q + d ≃ c → (p + q) + f ≃ e → e + (b + d) ≃ (a + c) + f
    +-id {p} {q} {a} {b} {c} {d} {e} {f} h₁ h₂ h₃ = ≃-trans (+-cong (≃-sym h₃) ≃-refl)
      (≃-trans (solve 5 (λ p q b d f → ((p :+ q) :+ f) :+ (b :+ d) := ((p :+ b) :+ (q :+ d)) :+ f) ≃-refl p q b d f)
        (+-cong (+-cong h₁ h₂) ≃-refl))

    *-id : ∀ {p q a b c d e f} → p + b ≃ a → q + d ≃ c → p * q + f ≃ e → e + (a * d + b * c) ≃ (a * c + b * d) + f
    *-id {p} {q} {a} {b} {c} {d} {e} {f} h₁ h₂ h₃ = ≃-trans
      (+-cong (≃-sym h₃) (+-cong (*-cong (≃-sym h₁) ≃-refl) (*-cong ≃-refl (≃-sym h₂))))
      (≃-trans (solve 5 (λ p q b d f → (p :* q :+ f) :+ ((p :+ b) :* d :+ b :* (q :+ d))
                                        := ((p :+ b) :* (q :+ d) :+ b :* d) :+ f) ≃-refl p q b d f)
        (+-cong (+-cong (*-cong h₁ h₂) ≃-refl) ≃-refl))

    nn-+ : ∀ {x y} → 0ℚᵘ ≤ x → 0ℚᵘ ≤ y → 0ℚᵘ ≤ x + y
    nn-+ hx hy = ≤-trans (≤-≃ (≃-sym (+-identityˡ 0ℚᵘ))) (+-mono-≤ hx hy)

    nn-* : ∀ {x y} → 0ℚᵘ ≤ x → 0ℚᵘ ≤ y → 0ℚᵘ ≤ x * y
    nn-* {x} {y} hx hy = ≤-trans (≤-≃ (≃-sym (*-zeroˡ y))) (ℚᵘ.*-monoˡ-≤-nonNeg y {{nonneg hy}} hx)

    -- sums of products of non-negative cuts
    two-⊗ : ∀ {a b c d} → 0ℚᵘ ≤ a → 0ℚᵘ ≤ b → 0ℚᵘ ≤ c → 0ℚᵘ ≤ d → (rc a ⊗ rc b) ⊕ (rc c ⊗ rc d) ≋ rc (a * b + c * d)
    two-⊗ ha hb hc hd = ≋-trans (⊕-cong (rc-⊗ ha hb) (rc-⊗ hc hd)) (rc-⊕ (nn-* ha hb) (nn-* hc hd))

    -- an equation of cuts from one of non-negative rationals
    sum-cuts : ∀ {e m n f x y z w} → 0ℚᵘ ≤ e → 0ℚᵘ ≤ m → 0ℚᵘ ≤ n → 0ℚᵘ ≤ f → e + m ≃ n + f →
      x ≋ rc e → y ≋ rc m → z ≋ rc n → w ≋ rc f → x ⊕ y ≋ z ⊕ w
    sum-cuts {e} {m} {n} {f} {x} {y} {z} {w} 0≤e 0≤m 0≤n 0≤f h ex ey ez ew = begin
      x ⊕ y          ≈⟨ ⊕-cong ex ey ⟩
      rc e ⊕ rc m    ≈⟨ rc-⊕ 0≤e 0≤m ⟩
      rc (e + m)     ≈⟨ rc-cong h ⟩
      rc (n + f)     ≈⟨ ≋-sym (rc-⊕ 0≤n 0≤f) ⟩
      rc n ⊕ rc f    ≈⟨ ≋-sym (⊕-cong ez ew) ⟩
      z ⊕ w ∎

    +-cuts : ∀ {p q} → Parts p → Parts q → Parts (p + q) →
      rc (p + q) ⊕ (rc (- p) ⊕ rc (- q)) ≋ (rc p ⊕ rc q) ⊕ rc (- (p + q))
    +-cuts (mkParts a b 0≤a 0≤b h₁ x₁ y₁) (mkParts c d 0≤c 0≤d h₂ x₂ y₂) (mkParts e f 0≤e 0≤f h₃ x₃ y₃) =
      sum-cuts 0≤e (nn-+ 0≤b 0≤d) (nn-+ 0≤a 0≤c) 0≤f (+-id h₁ h₂ h₃) x₃
        (≋-trans (⊕-cong y₁ y₂) (rc-⊕ 0≤b 0≤d)) (≋-trans (⊕-cong x₁ x₂) (rc-⊕ 0≤a 0≤c)) y₃

    *-cuts : ∀ {p q} → Parts p → Parts q → Parts (p * q) →
      rc (p * q) ⊕ ((rc p ⊗ rc (- q)) ⊕ (rc (- p) ⊗ rc q)) ≋ ((rc p ⊗ rc q) ⊕ (rc (- p) ⊗ rc (- q))) ⊕ rc (- (p * q))
    *-cuts (mkParts a b 0≤a 0≤b h₁ x₁ y₁) (mkParts c d 0≤c 0≤d h₂ x₂ y₂) (mkParts e f 0≤e 0≤f h₃ x₃ y₃) =
      sum-cuts 0≤e (nn-+ (nn-* 0≤a 0≤d) (nn-* 0≤b 0≤c)) (nn-+ (nn-* 0≤a 0≤c) (nn-* 0≤b 0≤d)) 0≤f (*-id h₁ h₂ h₃) x₃
        (≋-trans (⊕-cong (⊗-cong x₁ y₂) (⊗-cong y₁ x₂)) (two-⊗ 0≤a 0≤d 0≤b 0≤c))
        (≋-trans (⊕-cong (⊗-cong x₁ x₂) (⊗-cong y₁ y₂)) (two-⊗ 0≤a 0≤c 0≤b 0≤d)) y₃

  ratS-+ : ∀ p q → ratS (p + q) ≃S ratS p +S ratS q
  ratS-+ p q = by-parts (+-cuts (parts p) (parts q) (parts (p + q)))

  ratS-* : ∀ p q → ratS (p * q) ≃S ratS p *S ratS q
  ratS-* p q = by-parts (*-cuts (parts p) (parts q) (parts (p * q)))

  ----------------------------------------------------------------------------
  -- the order

  private
    -- p ≤ q as an inequality of the positive and negative parts
    shift : ∀ {p q a b c d} → p + b ≃ a → q + d ≃ c → p ≤ q → a + d ≤ c + b
    shift {p} {q} {a} {b} {c} {d} h₁ h₂ le = ≤-resp (+-cong h₁ ≃-refl)
      (≃-trans (solve 3 (λ q b d → (q :+ b) :+ d := (q :+ d) :+ b) ≃-refl q b d) (+-cong h₂ ≃-refl))
      (+-mono-≤ (+-mono-≤ le (≤-refl {b})) (≤-refl {d}))

    unshift : ∀ {p q a b c d} → p + b ≃ a → q + d ≃ c → a + d ≤ c + b → p ≤ q
    unshift {p} {q} {a} {b} {c} {d} h₁ h₂ le = ≤-resp (strip p (b + d)) (strip q (b + d))
      (+-mono-≤ moved (≤-refl {(- (b + d))}))
      where
        strip : ∀ x y → (x + y) + - y ≃ x
        strip x y = ≃-trans (+-assoc x y (- y)) (≃-trans (+-cong ≃-refl (+-inverseʳ y)) (+-identityʳ x))
        moved : p + (b + d) ≤ q + (b + d)
        moved = ≤-resp
          (≃-trans (+-cong (≃-sym h₁) ≃-refl) (+-assoc p b d))
          (≃-trans (+-cong (≃-sym h₂) ≃-refl)
            (solve 3 (λ q b d → (q :+ d) :+ b := q :+ (b :+ d)) ≃-refl q b d))
          le

    mono-cuts : ∀ {p q} → Parts p → Parts q → p ≤ q → rc p ⊕ rc (- q) ⊑ rc q ⊕ rc (- p)
    mono-cuts (mkParts a b 0≤a 0≤b h₁ x₁ y₁) (mkParts c d 0≤c 0≤d h₂ x₂ y₂) le =
      ⊑-trans (proj₁ (≋-trans (⊕-cong x₁ y₂) (rc-⊕ 0≤a 0≤d)))
        (⊑-trans (rc-mono (shift h₁ h₂ le)) (proj₂ (≋-trans (⊕-cong x₂ y₁) (rc-⊕ 0≤c 0≤b))))

    reflect-cuts : ∀ {p q} → Parts p → Parts q → rc p ⊕ rc (- q) ⊑ rc q ⊕ rc (- p) → p ≤ q
    reflect-cuts (mkParts a b 0≤a 0≤b h₁ x₁ y₁) (mkParts c d 0≤c 0≤d h₂ x₂ y₂) le = unshift h₁ h₂
      (rc-reflect (nn-+ 0≤c 0≤b) (⊑-trans (proj₂ (≋-trans (⊕-cong x₁ y₂) (rc-⊕ 0≤a 0≤d)))
        (⊑-trans le (proj₁ (≋-trans (⊕-cong x₂ y₁) (rc-⊕ 0≤c 0≤b))))))

  ratS-mono : ∀ {p q} → p ≤ q → ratS p ≤S ratS q
  ratS-mono {p} {q} le = mk≤S zeroC (0 , ⊑-refl) (⊕-mono (mono-cuts (parts p) (parts q) le) ⊑-refl)

  ratS-reflect : ∀ {p q} → ratS p ≤S ratS q → p ≤ q
  ratS-reflect {p} {q} (mk≤S k fin le) = reflect-cuts (parts p) (parts q)
    (cancel-bnd-⊑ (fin-BndQ fin) (⊑-trans (proj₁ (⊕-comm k _)) (⊑-trans le (proj₁ (⊕-comm _ k)))))

  ratS-injective : ∀ {p q} → ratS p ≃S ratS q → p ≃ q
  ratS-injective e = ≤-antisym (ratS-reflect (≃⇒≤S e)) (ratS-reflect (≃⇒≤S (≃S-sym e)))

  ----------------------------------------------------------------------------
  -- the normalised rationals

  ratℚ : ℚ → Sg
  ratℚ p = ratS (toℚᵘ p)

  ratℚ-0 : ratℚ 0ℚ ≃S 0S
  ratℚ-0 = ratS-0

  ratℚ-1 : ratℚ 1ℚ ≃S 1S
  ratℚ-1 = ratS-1

  ratℚ-+ : ∀ p q → ratℚ (p ℚ.+ q) ≃S ratℚ p +S ratℚ q
  ratℚ-+ p q = ≃S-trans (ratS-cong (ℚ.toℚᵘ-homo-+ p q)) (ratS-+ (toℚᵘ p) (toℚᵘ q))

  ratℚ-neg : ∀ p → ratℚ (ℚ.- p) ≃S -S ratℚ p
  ratℚ-neg p = ≃S-trans (ratS-cong (ℚ.toℚᵘ-homo‿- p)) (ratS-neg (toℚᵘ p))

  ratℚ-* : ∀ p q → ratℚ (p ℚ.* q) ≃S ratℚ p *S ratℚ q
  ratℚ-* p q = ≃S-trans (ratS-cong (ℚ.toℚᵘ-homo-* p q)) (ratS-* (toℚᵘ p) (toℚᵘ q))

  ratℚ-mono : ∀ {p q} → p ℚ.≤ q → ratℚ p ≤S ratℚ q
  ratℚ-mono le = ratS-mono (ℚ.toℚᵘ-mono-≤ le)

  ratℚ-reflect : ∀ {p q} → ratℚ p ≤S ratℚ q → p ℚ.≤ q
  ratℚ-reflect le = ℚ.toℚᵘ-cancel-≤ (ratS-reflect le)

  ratℚ-injective : ∀ {p q} → ratℚ p ≃S ratℚ q → p ≡ q
  ratℚ-injective e = ℚ.toℚᵘ-injective (ratS-injective e)
