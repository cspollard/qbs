{-# OPTIONS --safe --without-K #-}

-- Models of an equational theory `T` in a category `C`: an object `X` whose hom-sets `Z ⇒ X` carry the operations of `T`,
-- naturally in `Z` (precomposition), and satisfy the equations.  By Yoneda this is a model `Xⁿ → X` in the Lawvere sense,
-- without needing the powers `Xⁿ` to exist.
--   `Operations X`           the operations on the hom-sets `Z ⇒ X`, with `eval` of a term
--   `IsModel X`              `Operations` satisfying the equations
--   `IsHom MX MY u`          a morphism `u : X ⇒ Y` of models commutes with the operations (on every hom-set `Z ⇒ -`)
--   `Models`, `Forget`       the category of models and homomorphisms, and its forgetful functor to `C`
--   `Model.Adjoint`          for `L ⊣ R`, a model `X` of `D` gives a model `R X` of `C`
--   `Model.Exponential`      in particular, a model `X` gives a model `X ^ A`
open import Categories.Category.Core using (Category)
open import Categories.Theory.Equational using (Theory)

module Categories.Theory.Equational.Model {o h e} (C : Category o h e) (T : Theory) where

open import Level using (_⊔_)
open import Data.Fin.Base using (Fin)
open import Data.Product using (Σ; _,_; proj₁; proj₂)

open import Categories.Functor using (Functor)
open import Categories.Theory.Equational using (var; app)

open Category C hiding (op)
open Theory T

record Operations (X : Obj) : Set (o ⊔ h ⊔ e) where
  field
    op : ∀ (φ : Op) {Z} → (Fin (arity φ) → Z ⇒ X) → Z ⇒ X
    op-cong : ∀ (φ : Op) {Z} {gs hs : Fin (arity φ) → Z ⇒ X} → (∀ i → gs i ≈ hs i) → op φ gs ≈ op φ hs
    -- a change of context is linear
    op-resp-∘ : ∀ (φ : Op) {Z W} (gs : Fin (arity φ) → Z ⇒ X) (g : W ⇒ Z) → op φ gs ∘ g ≈ op φ (λ i → gs i ∘ g)

  -- the value of a term under an assignment of its variables
  eval : ∀ {n Z} → Tm n → (Fin n → Z ⇒ X) → Z ⇒ X
  eval (var i) ρ = ρ i
  eval (app φ ts) ρ = op φ (λ i → eval (ts i) ρ)

record IsModel (X : Obj) : Set (o ⊔ h ⊔ e) where
  field
    operations : Operations X
  open Operations operations public

  field
    laws : ∀ (q : Eqn) {Z} (ρ : Fin (vars q) → Z ⇒ X) → eval (lhs q) ρ ≈ eval (rhs q) ρ

-- a morphism of models: commutes with the operations
IsHom : ∀ {X Y} → IsModel X → IsModel Y → X ⇒ Y → Set (o ⊔ h ⊔ e)
IsHom {Y = Y} MX MY u = ∀ (φ : Op) {Z} (gs : Fin (arity φ) → Z ⇒ _)
  → u ∘ IsModel.op MX φ gs ≈ IsModel.op MY φ (λ i → u ∘ gs i)

IsHom-id : ∀ {X} (MX : IsModel X) → IsHom MX MX id
IsHom-id MX φ gs = Equiv.trans identityˡ (IsModel.op-cong MX φ (λ i → Equiv.sym identityˡ))

IsHom-∘ : ∀ {X Y W} {MX : IsModel X} {MY : IsModel Y} {MW : IsModel W} {v : Y ⇒ W} {u : X ⇒ Y}
  → IsHom MY MW v → IsHom MX MY u → IsHom MX MW (v ∘ u)
IsHom-∘ {MX = MX} {MY} {MW} {v} {u} hv hu φ gs = begin
  (v ∘ u) ∘ IsModel.op MX φ gs                  ≈⟨ assoc ⟩
  v ∘ (u ∘ IsModel.op MX φ gs)                  ≈⟨ ∘-resp-≈ʳ (hu φ gs) ⟩
  v ∘ IsModel.op MY φ (λ i → u ∘ gs i)          ≈⟨ hv φ (λ i → u ∘ gs i) ⟩
  IsModel.op MW φ (λ i → v ∘ (u ∘ gs i))        ≈⟨ IsModel.op-cong MW φ (λ i → sym-assoc) ⟩
  IsModel.op MW φ (λ i → (v ∘ u) ∘ gs i)        ∎
  where open HomReasoning

-- the category of models of `T` in `C` and their homomorphisms (equality as in `C`)
Models : Category (o ⊔ h ⊔ e) (h ⊔ o ⊔ e) e
Models = record
  { Obj = Σ Obj IsModel
  ; _⇒_ = λ (X , MX) (Y , MY) → Σ (X ⇒ Y) (IsHom MX MY)
  ; _≈_ = λ (u , _) (v , _) → u ≈ v
  ; id = λ {A} → id , IsHom-id (proj₂ A)
  ; _∘_ = λ {A B D} (v , hv) (u , hu) → v ∘ u , IsHom-∘ {MX = proj₂ A} {proj₂ B} {proj₂ D} hv hu
  ; assoc = assoc
  ; sym-assoc = sym-assoc
  ; identityˡ = identityˡ
  ; identityʳ = identityʳ
  ; identity² = identity²
  ; equiv = record { refl = Equiv.refl ; sym = Equiv.sym ; trans = Equiv.trans }
  ; ∘-resp-≈ = ∘-resp-≈
  }

Forget : Functor Models C
Forget = record
  { F₀ = proj₁
  ; F₁ = proj₁
  ; identity = Equiv.refl
  ; homomorphism = Equiv.refl
  ; F-resp-≈ = λ eq → eq
  }
