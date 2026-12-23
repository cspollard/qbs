{-# OPTIONS --safe --without-K #-}

-- Excluded middle, named once.  Every module that needs classical logic takes `lem : LEM₀` (or `LEM₁`, `LEM ℓ`) as a
-- parameter; `docs/Classical.md` lists which modules do and why.  `lemOf` turns `LEM₁` into `LEM₀`.
module QBS.Classical where

import Level as L
open import Level using (Lift; lift; suc)
open import Data.Empty using (⊥)
open import Data.Empty.Polymorphic using () renaming (⊥ to ⊥′)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- every proposition in `Set ℓ` is decided, refutation landing in `⊥` at the same level
LEM : ∀ ℓ → Set (suc ℓ)
LEM ℓ = ∀ (A : Set ℓ) → A ⊎ (A → ⊥′ {ℓ})

-- the commonest form: propositions in `Set`
LEM₀ : Set₁
LEM₀ = ∀ (P : Set) → P ⊎ (P → ⊥)

-- propositions in `Set₁`, refutation into `⊥ : Set` (the form `lemOf` and `Analysis/Riesz` consume)
LEM₁ : Set₂
LEM₁ = ∀ (P : Set₁) → P ⊎ (P → ⊥)

-- classical logic at `Set` from classical logic at `Set₁`
lemOf : LEM₁ → LEM₀
lemOf lem₁ P with lem₁ (Lift (L.suc L.zero) P)
... | inj₁ (lift p) = inj₁ p
... | inj₂ n = inj₂ (λ p → n (lift p))
