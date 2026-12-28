{-# OPTIONS --safe --without-K #-}

-- Embeddings with an explicit number of outputs, from cells (plan 07, items 87 and 96; the statements are in
-- `Inference/GridStatements`):
--   * `cell-separated`: the log-likelihoods at one point of Θ in each cell are `Separated`;
--   * `histogram-separated`: so is the indicator of the cell of the datum, with weights the log-likelihoods at one datum
--     in each cell;
--   * `grid-separated`, `grid-histogram`: on the grid of the cube, (1 + m)ᵈ outputs give the error L h, for d the number
--     of coordinates of the parameters, or of the data;
--   * `fine-enough`: every ε > 0 is reached.
-- Route: `cell-separated` is `EmbeddingSize.choice-separated` with the point of the cell of θ; for the histogram the
-- product ⟨w(θ), T(x)⟩ has one term that is not zero (`EmbeddingSizeAux.Σ-single`).  The grid results take the cells of
-- `GridCells` and `GridMeasurable`, the points of `has-points`, and the Lipschitz bound at e = h.  For `fine-enough`,
-- m > L ε⁻¹ (`SignedField.archimedeanS`) gives L < (1 + m) ε by `*S-pos`.
module QBS.Inference.Grid where

open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (_≟_)
open import Data.Nat.Base using (ℕ; zero; suc; _^_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_; _≢_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Algebra.Bundles using (CommutativeRing)
import Algebra.Properties.Ring as RingProperties

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSize using (module EmbeddingSize)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Inference.GridAlg using (module GridAlg)
open import QBS.Inference.GridCells using (module GridCells)
open import QBS.Inference.GridMeasurable using (module GridMeasurable)
open import QBS.Inference.GridStatements using (module GridStatements)

module Grid (lem₁ : LEM₁) where
  private A = Lebesgue.A (lemOf lem₁)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-sym; ≃-trans; +S-cong; _+S_; _*S_; -S_; 0S; 1S; signedRing;
    +S-identityˡ; +S-inverseʳ)
  open SgLinAlg signedRing using (Vec; _·_)
  open ExpFamAlg signedRing using (scaleA)
  private module R = CommutativeRing signedRing
  private module RP = RingProperties R.ring
  open SignedOrderTotal lem₁ using (_≤S_; _<S_; ≤S-resp; ≤S-refl; ≤S-trans; ≤S-total; +S-mono-≤;
    <S-resp-≃; <S-trans; +S-mono-<; 0<1S)
  open SignedField lem₁ using (*S-pos; #⇒invertibleS; fromℕS; archimedeanS)
  open SignedTest lem₁ using (SgT; FinT; constT; FinT-constT)
  open ExpWeight lem₁ using (atSg)
  open ExpFamilyPostAux lem₁ using (atSg-const)
  open EmbeddingSize lem₁ using (choice-separated)
  open EmbeddingSizeAux lem₁ using (Σ-single; Σ-mono-≤)
  open EmbeddingSizeStatements lem₁ using (at; atPoints)
  open GridAlg signedRing using (scaleA-×; scaleA-scale; lt-sum)
  open GridCells lem₁ using (has-points; mesh-nonneg; grid-cells)
  open GridMeasurable lem₁ using (grid-measurable)
  open GridStatements lem₁
  open QBS

  module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

    cell-separated : CellSeparated s fin
    cell-separated {k} cell w fw ind pt rep ε flat a fa a0 = choice-separated s fin pt ε w fw a fa a0
      (λ θ → cell θ , flat θ (pt (cell θ)) (≡.sym (rep θ)) , proj₁ (ind θ) , proj₂ (ind θ))

    histogram-separated : HistogramSeparated s fin
    histogram-separated {k} cell pt rep ε flat T unit a fa a0 x θ =
      ≤S-resp ≃-refl (+S-cong (≃-sym value) (≃-refl {ε})) (proj₁ near) , ≤S-resp (≃-sym value) ≃-refl (proj₂ near)
      where
        j = cell x
        near = flat x (pt j) (≡.sym (rep x)) θ
        W : Vec k
        W i = at s fin (pt i) θ
        dot : W · T x ≃ W j
        dot = ≃-trans (Σ-single k (λ i → W i *S T x i) j
            (λ i ne → ≃-trans (R.*-cong (≃-refl {W i}) (proj₂ (unit x) i ne)) (R.zeroʳ (W i))))
          (≃-trans (R.*-cong (≃-refl {W j}) (proj₁ (unit x))) (R.*-identityʳ (W j)))
        value : (atSg a fa θ +S 0S) +S (W · T x) ≃ at s fin (pt j) θ
        value = ≃-trans (+S-cong (≃-trans (R.+-identityʳ (atSg a fa θ)) (a0 θ)) dot) (+S-identityˡ (W j))

    grid-separated : GridSeparated s fin
    grid-separated θ₀ cᵗ fc cube L lip m h mesh =
      atPoints s fin pt (L *S h) , w , fw , constT 0S , FinT-constT 0S ,
      cell-separated cell w fw ind pt rep (L *S h) flat (constT 0S) (FinT-constT 0S) (λ θ → atSg-const {Θ} 0S θ)
      where
        G = grid-measurable {Θ} cᵗ fc cube m h mesh
        cell = proj₁ G
        fine = proj₁ (proj₂ G)
        w = proj₁ (proj₂ (proj₂ G))
        fw = proj₁ (proj₂ (proj₂ (proj₂ G)))
        ind = proj₂ (proj₂ (proj₂ (proj₂ G)))
        P = has-points cell θ₀
        pt = proj₁ P
        rep = proj₂ P
        flat : FlatΘ s fin cell (L *S h)
        flat θ θ′ eq = lip θ θ′ h (mesh-nonneg m h mesh) (fine θ θ′ eq)

  private
    -- the indicator of j, as a vector
    unit : ∀ {k} (j i : Fin k) → Dec (j ≡ i) → Sg
    unit j i (yes _) = 1S
    unit j i (no _) = 0S

    unit-is : ∀ {k} (j : Fin k) → IsUnit j (λ i → unit j i (j ≟ i))
    unit-is j = on (j ≟ j) , λ i ne → off i ne (j ≟ i)
      where
        on : (d : Dec (j ≡ j)) → unit j j d ≃ 1S
        on (yes _) = ≃-refl
        on (no n) = ⊥-elim (n ≡.refl)
        off : ∀ i → i ≢ j → (d : Dec (j ≡ i)) → unit j i d ≃ 0S
        off i ne (yes e) = ⊥-elim (ne (≡.sym e))
        off i ne (no _) = ≃-refl

  grid-histogram : GridHistogram
  grid-histogram {Θ} {D} s fin x₀ c cube L lip m h mesh =
    T , (λ j → s (pt j)) , (λ j → fin (pt j)) , constT 0S , FinT-constT 0S ,
    histogram-separated s fin cell pt rep (L *S h) flat T (λ x → unit-is (cell x)) (constT 0S) (FinT-constT 0S)
      (λ θ → atSg-const {Θ} 0S θ)
    where
      G = grid-cells _ c cube m h mesh
      cell = proj₁ G
      P = has-points cell x₀
      pt = proj₁ P
      rep = proj₂ P
      T : D → Vec (suc m ^ _)
      T x i = unit (cell x) i (cell x ≟ i)
      flat : FlatD s fin cell (L *S h)
      flat x y eq = lip x y h (mesh-nonneg m h mesh) (proj₂ G x y eq)

  ----------------------------------------------------------------------------
  -- fine enough

  private
    pos-diff : ∀ {a b} → a <S b → 0S <S (b +S (-S a))
    pos-diff {a} {b} a<b = proj₂ <S-resp-≃ {b +S (-S a)} {a +S (-S a)} {0S} (+S-inverseʳ a)
      (+S-mono-< {a} {b} (-S a) a<b)

    lt-of-diff : ∀ {a b} → 0S <S (b +S (-S a)) → a <S b
    lt-of-diff {a} {b} d = proj₁ <S-resp-≃ {a} {(b +S (-S a)) +S a} {b} back
      (proj₂ <S-resp-≃ {(b +S (-S a)) +S a} {0S +S a} {a} (+S-identityˡ a) (+S-mono-< {0S} {b +S (-S a)} a d))
      where
        back : (b +S (-S a)) +S a ≃ b
        back = ≃-trans (R.+-assoc b (-S a) a) (≃-trans (+S-cong (≃-refl {b}) (R.-‿inverseˡ a)) (R.+-identityʳ b))

    -- L ε⁻¹ < n gives L < n ε
    below : ∀ L ε i n → ε *S i ≃ 1S → (L *S i) <S fromℕS n → 0S <S ε → L <S scaleA n ε
    below L ε i n inv lt 0<ε = proj₁ <S-resp-≃ {L} {N *S ε} {scaleA n ε} (≃-sym (scaleA-× n ε))
      (lt-of-diff {L} {N *S ε} (proj₁ <S-resp-≃ {0S} {(N +S (-S (L *S i))) *S ε} {(N *S ε) +S (-S L)} eq
        (*S-pos (pos-diff {L *S i} {N} lt) 0<ε)))
      where
        N = fromℕS n
        eq : (N +S (-S (L *S i))) *S ε ≃ (N *S ε) +S (-S L)
        eq = ≃-trans (R.*-cong (+S-cong (≃-refl {N}) (RP.-‿distribˡ-* L i)) (≃-refl {ε}))
          (lt-sum N (-S L) ε i (≃-trans (R.*-comm i ε) inv))

    -- L < (1 + n) ε, for some n
    above : ∀ L ε → 0S <S ε → Σ ℕ (λ n → L <S scaleA (suc n) ε)
    above L ε 0<ε = n , <S-trans {L} {scaleA n ε} {scaleA (suc n) ε} (below L ε i n (proj₂ inv) (proj₂ big) 0<ε)
      (proj₂ <S-resp-≃ {scaleA (suc n) ε} {0S +S scaleA n ε} {scaleA n ε} (+S-identityˡ (scaleA n ε))
        (+S-mono-< {0S} {ε} (scaleA n ε) 0<ε))
      where
        inv = #⇒invertibleS (inj₂ 0<ε)
        i = proj₁ inv
        big : Σ ℕ (λ n → (L *S i) <S fromℕS n)
        big = archimedeanS (L *S i)
        n = proj₁ big

    nat-nonneg : ∀ n → 0S ≤S fromℕS n
    nat-nonneg zero = ≤S-refl
    nat-nonneg (suc n) = ≤S-resp (+S-identityˡ 0S) ≃-refl (+S-mono-≤ 0≤1 (nat-nonneg n))
      where
        0≤1 : 0S ≤S 1S
        0≤1 = [ (λ le → le) , (λ 1≤0 → ⊥-elim (0<1S 1≤0)) ]′ (≤S-total 0S 1S)

    nat-pos : ∀ n → 0S <S fromℕS (suc n)
    nat-pos n le = 0<1S (≤S-trans (≤S-resp (R.+-identityʳ 1S) ≃-refl (+S-mono-≤ (≤S-refl {1S}) (nat-nonneg n))) le)

  fine-enough : FineEnough
  fine-enough L ε _ 0<ε = n , h , mesh , [ (λ le → le) , (λ ge → ⊥-elim (proj₂ A′ (too-big ge))) ]′ (≤S-total (L *S h) ε)
    where
      A′ = above L ε 0<ε
      n = proj₁ A′
      inv = #⇒invertibleS (inj₂ (nat-pos n))
      h = proj₁ inv
      mesh : Mesh n h
      mesh = ≃-trans (scaleA-× (suc n) h) (proj₂ inv)
      too-big : ε ≤S (L *S h) → scaleA (suc n) ε ≤S L
      too-big ge = ≤S-resp ≃-refl (scaleA-scale (suc n) L h mesh)
        (Σ-mono-≤ (suc n) (λ _ → ε) (λ _ → L *S h) (λ _ → ge))
