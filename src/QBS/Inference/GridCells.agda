{-# OPTIONS --safe --without-K #-}

-- Points of cells and the cells of the grid on the cube (plan 07, items 87 and 96; the statements are in
-- `Inference/GridStatements`):
--   * `has-points : HasPoints`: one point in each cell that is not empty;
--   * `idx h t n`: the largest i ≤ n with i h ≤ t (0 if there is none), with `idx-spec` and `idx-cong`;
--   * `mesh-nonneg`: 0 ≤ h if (1 + m) h = 1;
--   * `gridCell`, `fine-gridCell`, `grid-cells : ∀ ξ → GridCells ξ`: the (1 + m)ᵈ cells, in which all coordinates are
--     within h.
-- Route: excluded middle picks the points.  `idx` is defined by recursion on n, deciding i h ≤ t (`_≤S?_`), so that
-- it is a function of the value; then i h ≤ t ≤ (i + 1) h on [0, 1], and two values with the same index are within h.
-- For d coordinates the indices are combined by `funToFin` and read back by `finToFun-funToFin`.
module QBS.Inference.GridCells where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin; zero; suc; toℕ; fromℕ; inject₁; funToFin; finToFun)
open import Data.Fin.Properties using (finToFun-funToFin; toℕ-fromℕ; toℕ-inject₁; toℕ≤pred[n])
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _^_; s≤s)
open import Data.Nat.Properties using (m≤n⇒m<n∨m≡n)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Nullary.Negation.Core using (¬_)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.GridStatements using (module GridStatements)

module GridCells (lem₁ : LEM₁) where
  private A = Lebesgue.A (lemOf lem₁)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-sym; _+S_; 0S; 1S; signedRing)
  open SgLinAlg signedRing using (Vec) renaming (Σ-0 to ΣS-0)
  open ExpFamAlg signedRing using (scaleA)
  open CommutativeRing signedRing using () renaming (+-comm to +S-comm)
  open SignedOrderTotal lem₁ using (_≤S_; _≤S?_; ≤S-total; ≤S-trans; ≤S-resp; ≤S-refl; ≃⇒≤S; +S-mono-≤; 0<1S)
  open EmbeddingSizeAux lem₁ using (Σ-mono-≤)
  open GridStatements lem₁

  has-points : HasPoints
  has-points {X} {k} cell x₀ = pt , λ x → right x (lem₁ (Σ X (λ y → cell y ≡ cell x)))
    where
      pick : ∀ {j} → Σ X (λ x → cell x ≡ j) ⊎ ¬ Σ X (λ x → cell x ≡ j) → X
      pick = [ proj₁ , (λ _ → x₀) ]′
      pt : Fin k → X
      pt j = pick (lem₁ (Σ X (λ x → cell x ≡ j)))
      right : ∀ x (s : Σ X (λ y → cell y ≡ cell x) ⊎ ¬ Σ X (λ y → cell y ≡ cell x)) → cell (pick s) ≡ cell x
      right x (inj₁ (y , e)) = e
      right x (inj₂ none) = ⊥-elim (none (x , ≡.refl))

  -- 0 ≤ h
  mesh-nonneg : ∀ m h → Mesh m h → 0S ≤S h
  mesh-nonneg m h mesh = [ (λ le → le) , (λ h≤0 → ⊥-elim (0<1S (≤S-resp mesh (ΣS-0 (suc m))
    (Σ-mono-≤ (suc m) (λ _ → h) (λ _ → 0S) (λ _ → h≤0))))) ]′ (≤S-total 0S h)

  ----------------------------------------------------------------------------
  -- the index of a value

  module _ (h t : Sg) where

    step : ∀ {n} {P : Set₁} → Dec P → Fin (suc n) → Fin (suc (suc n))
    step {n} (yes _) _ = fromℕ (suc n)
    step (no _) k = inject₁ k

    idx : ∀ n → Fin (suc n)
    idx zero = zero
    idx (suc n) = step (scaleA (suc n) h ≤S? t) (idx n)

    Spec : ℕ → ℕ → Set₁
    Spec n i = (scaleA i h ≤S t) × (i < n → t ≤S scaleA (suc i) h)

    private
      spec-step : ∀ n (d : Dec (scaleA (suc n) h ≤S t)) (k : Fin (suc n)) → Spec n (toℕ k) →
        Spec (suc n) (toℕ (step d k))
      spec-step n (yes le) k sp = ≡.subst (Spec (suc n)) (≡.sym (toℕ-fromℕ (suc n))) (le , λ lt → ⊥-elim (irr lt))
        where
          irr : ∀ {a} → ¬ a < a
          irr {suc a} (s≤s p) = irr p
      spec-step n (no nle) k (lo , hi) = ≡.subst (Spec (suc n)) (≡.sym (toℕ-inject₁ k))
        (lo , λ _ → [ hi , top ]′ (m≤n⇒m<n∨m≡n (toℕ≤pred[n] k)))
        where
          top : toℕ k ≡ n → t ≤S scaleA (suc (toℕ k)) h
          top e = ≡.subst (λ i → t ≤S scaleA (suc i) h) (≡.sym e)
            ([ (λ le → ⊥-elim (nle le)) , (λ ge → ge) ]′ (≤S-total (scaleA (suc n) h) t))

    idx-spec : 0S ≤S t → ∀ n → Spec n (toℕ (idx n))
    idx-spec t≥0 zero = t≥0 , λ ()
    idx-spec t≥0 (suc n) = spec-step n (scaleA (suc n) h ≤S? t) (idx n) (idx-spec t≥0 n)

  private
    step-cong : ∀ {n} {P Q : Set₁} (d : Dec P) (e : Dec Q) → (P → Q) → (Q → P) → ∀ {k l : Fin (suc n)} → k ≡ l →
      step 0S 0S d k ≡ step 0S 0S e l
    step-cong (yes p) (yes q) f g eq = ≡.refl
    step-cong (yes p) (no nq) f g eq = ⊥-elim (nq (f p))
    step-cong (no np) (yes q) f g eq = ⊥-elim (np (g q))
    step-cong (no np) (no nq) f g eq = ≡.cong inject₁ eq

  idx-cong : ∀ h {t t′} → t ≃ t′ → ∀ n → idx h t n ≡ idx h t′ n
  idx-cong h e zero = ≡.refl
  idx-cong h {t} {t′} e (suc n) = step-cong (scaleA (suc n) h ≤S? t) (scaleA (suc n) h ≤S? t′)
    (λ le → ≤S-resp ≃-refl e le) (λ le → ≤S-resp ≃-refl (≃-sym e) le) (idx-cong h e n)

  ----------------------------------------------------------------------------
  -- two values with one index are within h

  private
    upper : ∀ m h t → Mesh m h → 0S ≤S t → t ≤S 1S → t ≤S scaleA (suc (toℕ (idx h t m))) h
    upper m h t mesh t≥0 t≤1 = [ proj₂ (idx-spec h t t≥0 m) , top ]′ (m≤n⇒m<n∨m≡n (toℕ≤pred[n] (idx h t m)))
      where
        top : toℕ (idx h t m) ≡ m → t ≤S scaleA (suc (toℕ (idx h t m))) h
        top e = ≡.subst (λ i → t ≤S scaleA (suc i) h) (≡.sym e) (≤S-trans t≤1 (≃⇒≤S (≃-sym mesh)))

    one-side : ∀ m h t t′ → Mesh m h → 0S ≤S t → t ≤S 1S → 0S ≤S t′ → idx h t m ≡ idx h t′ m → t ≤S t′ +S h
    one-side m h t t′ mesh t≥0 t≤1 t′≥0 eq = ≤S-resp ≃-refl (+S-comm h t′)
      (≤S-trans (upper m h t mesh t≥0 t≤1) (+S-mono-≤ (≤S-refl {h})
        (≡.subst (λ k → scaleA (toℕ k) h ≤S t′) (≡.sym eq) (proj₁ (idx-spec h t′ t′≥0 m)))))

  idx-close : ∀ m h t t′ → Mesh m h → (0S ≤S t) × (t ≤S 1S) → (0S ≤S t′) × (t′ ≤S 1S) →
    idx h t m ≡ idx h t′ m → Close h t t′
  idx-close m h t t′ mesh (a , b) (a′ , b′) eq =
    one-side m h t t′ mesh a b a′ eq , one-side m h t′ t mesh a′ b′ a (≡.sym eq)

  ----------------------------------------------------------------------------
  -- the grid

  gridCell : ∀ {ξ} {X : Set ξ} {d} → (X → Vec d) → ∀ m → Sg → X → Fin (suc m ^ d)
  gridCell c m h x = funToFin (λ i → idx h (c x i) m)

  fine-gridCell : ∀ {ξ} {X : Set ξ} {d} (c : X → Vec d) → InCube c → ∀ m h → Mesh m h → Fine c (gridCell c m h) h
  fine-gridCell c cube m h mesh x y eq i = idx-close m h (c x i) (c y i) mesh (cube x i) (cube y i) same
    where
      fx = λ i → idx h (c x i) m
      fy = λ i → idx h (c y i) m
      same : fx i ≡ fy i
      same = ≡.trans (≡.sym (finToFun-funToFin fx i))
        (≡.trans (≡.cong (λ j → finToFun j i) eq) (finToFun-funToFin fy i))

  grid-cells : ∀ ξ → GridCells ξ
  grid-cells ξ c cube m h mesh = gridCell c m h , fine-gridCell c cube m h mesh
