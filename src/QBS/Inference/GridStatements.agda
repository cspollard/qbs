{-# OPTIONS --safe --without-K #-}

-- Embeddings with an explicit number of outputs, from cells: statements, as types (plan 07, items 87 and 96).
-- The log-likelihood of one datum is s x : SgT Θ, finite at every θ, and `Separated` (`EmbeddingSizeStatements`) says that s x θ
-- is within ε of a(θ) + b(x) + Σⱼ wⱼ(θ) Tⱼ(x).  Here a = 0 and b = 0.
-- Cells of a set X are a map `cell : X → Fin k`.
--   * `Represents cell pt`: pt j lies in cell j, for every cell that is not empty; `HasPoints`: there are such points;
--   * `Indicators cell w`: wⱼ is measurable, and is 1 on cell j and 0 off it;
--   * `FlatΘ cell ε`: parameters in one cell have log-likelihoods within ε of each other, for all data;  `FlatD cell ε`: data in
--     one cell have log-likelihoods within ε of each other, for all θ;
--   * `CellSeparated` (item 87): then the log-likelihoods at k points pt j of Θ, one for each cell, are `Separated` with ε;
--   * `HistogramSeparated` (item 96): and so is the indicator of the cell of x, with weights the log-likelihoods at k data.  Its
--     pool is the vector of the counts, a histogram.  The cells of the data need not be measurable.
-- The grid on the cube: coordinates c x i in [0, 1] for i < d, and h = 1/(1 + m).
--   * `GridCells`: (1 + m)ᵈ cells, and in one cell all coordinates are within h;
--   * `GridMeasurable`: the same on a space, for measurable coordinates, with the indicators of the cells;
--   * `Lipschitz L`: s is L-Lipschitz in the coordinates, in the sup norm;
--   * `GridSeparated`, `GridHistogram`: so k = (1 + m)ᵈ outputs give the error L h, for d the number of coordinates of Θ, or of D;
--   * `FineEnough`: every ε > 0 is reached: L h ≤ ε for some m.
-- Nothing is said about a lower bound on k, nor about smoother log-likelihoods, for which other weights do better.
module QBS.Inference.GridStatements where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc; _^_)
open import Data.Product.Base using (Σ; _×_)
open import Level using (Level; _⊔_) renaming (suc to lsuc; zero to 0ℓ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

module GridStatements (lem₁ : LEM₁) where
  private A = Lebesgue.A (lemOf lem₁)
  open Bounded A using (Sg; _≃_; _+S_; _*S_; 0S; 1S; signedRing)
  open SgLinAlg signedRing using (Vec)
  open ExpFamAlg signedRing using (scaleA)
  open SignedOrderTotal lem₁ using (_≤S_; _<S_)
  open SignedTest lem₁ using (SgT; FinT; FinTs)
  open ExpWeight lem₁ using (atSg)
  open EmbeddingSizeStatements lem₁ using (at; atPoints; Separated)
  open QBS

  -- |s − t| ≤ e
  Close : Sg → Sg → Sg → Set₁
  Close e s t = (s ≤S t +S e) × (t ≤S s +S e)

  ----------------------------------------------------------------------------
  -- cells

  module _ {ξ : Level} {X : Set ξ} {k : ℕ} (cell : X → Fin k) where

    Represents : (Fin k → X) → Set ξ
    Represents pt = ∀ x → cell (pt (cell x)) ≡ cell x

  HasPoints : Set (lsuc (lsuc 0ℓ))
  HasPoints = ∀ {X : Set₁} {k} (cell : X → Fin k) → X → Σ (Fin k → X) (Represents cell)

  Indicators : ∀ {Θ : QBS S} {k} → (∣ Θ ∣ → Fin k) → (w : Fin k → SgT Θ) → FinTs w → Set₁
  Indicators cell w fw = ∀ θ → (atSg (w (cell θ)) (fw (cell θ)) θ ≃ 1S) ×
    (∀ i → i ≢ cell θ → atSg (w i) (fw i) θ ≃ 0S)

  -- the indicator of the cell, as an embedding
  IsUnit : ∀ {k} → Fin k → Vec k → Set₁
  IsUnit j v = (v j ≃ 1S) × (∀ i → i ≢ j → v i ≃ 0S)

  module _ {δ : Level} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

    FlatΘ : ∀ {k} → (∣ Θ ∣ → Fin k) → Sg → Set (δ ⊔ lsuc 0ℓ)
    FlatΘ cell ε = ∀ θ θ′ → cell θ ≡ cell θ′ → ∀ x → Close ε (at s fin x θ) (at s fin x θ′)

    FlatD : ∀ {k} → (D → Fin k) → Sg → Set (δ ⊔ lsuc 0ℓ)
    FlatD cell ε = ∀ x y → cell x ≡ cell y → ∀ θ → Close ε (at s fin x θ) (at s fin y θ)

    CellSeparated : Set (δ ⊔ lsuc 0ℓ)
    CellSeparated = ∀ {k} (cell : ∣ Θ ∣ → Fin k) (w : Fin k → SgT Θ) (fw : FinTs w) → Indicators {Θ} cell w fw →
      ∀ pt → Represents cell pt → ∀ ε → FlatΘ cell ε → ∀ (a : SgT Θ) (fa : FinT a) → (∀ θ → atSg a fa θ ≃ 0S) →
      Separated s fin w a fw fa (atPoints s fin pt ε) (λ _ → 0S) ε

    HistogramSeparated : Set (δ ⊔ lsuc 0ℓ)
    HistogramSeparated = ∀ {k} (cell : D → Fin k) (pt : Fin k → D) → Represents cell pt → ∀ ε → FlatD cell ε →
      ∀ (T : D → Vec k) → (∀ x → IsUnit (cell x) (T x)) → ∀ (a : SgT Θ) (fa : FinT a) → (∀ θ → atSg a fa θ ≃ 0S) →
      Separated s fin (λ j → s (pt j)) a (λ j → fin (pt j)) fa T (λ _ → 0S) ε

  ----------------------------------------------------------------------------
  -- the grid

  -- h = 1/(1 + m)
  Mesh : ℕ → Sg → Set₁
  Mesh m h = scaleA (suc m) h ≃ 1S

  InCube : ∀ {ξ} {X : Set ξ} {d} → (X → Vec d) → Set (ξ ⊔ lsuc 0ℓ)
  InCube c = ∀ x i → (0S ≤S c x i) × (c x i ≤S 1S)

  -- in one cell all coordinates are within h
  Fine : ∀ {ξ} {X : Set ξ} {d k} → (X → Vec d) → (X → Fin k) → Sg → Set (ξ ⊔ lsuc 0ℓ)
  Fine c cell h = ∀ x y → cell x ≡ cell y → ∀ i → Close h (c x i) (c y i)

  GridCells : ∀ ξ → Set (lsuc ξ ⊔ lsuc 0ℓ)
  GridCells ξ = ∀ {X : Set ξ} {d} (c : X → Vec d) → InCube c → ∀ m h → Mesh m h →
    Σ (X → Fin (suc m ^ d)) (λ cell → Fine c cell h)

  coords : ∀ {Θ : QBS S} {d} (cᵗ : Fin d → SgT Θ) → FinTs cᵗ → ∣ Θ ∣ → Vec d
  coords cᵗ fc θ i = atSg (cᵗ i) (fc i) θ

  GridMeasurable : Set (lsuc (lsuc 0ℓ))
  GridMeasurable = ∀ {Θ : QBS S} {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) → ∀ m h → Mesh m h →
    Σ (∣ Θ ∣ → Fin (suc m ^ d)) (λ cell → Fine (coords {Θ} cᵗ fc) cell h ×
      Σ (Fin (suc m ^ d) → SgT Θ) (λ w → Σ (FinTs w) (Indicators {Θ} cell w)))

  module _ {δ : Level} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

    LipschitzΘ : ∀ {d} → (∣ Θ ∣ → Vec d) → Sg → Set (δ ⊔ lsuc 0ℓ)
    LipschitzΘ c L = ∀ θ θ′ e → 0S ≤S e → (∀ i → Close e (c θ i) (c θ′ i)) → ∀ x → Close (L *S e) (at s fin x θ) (at s fin x θ′)

    LipschitzD : ∀ {d} → (D → Vec d) → Sg → Set (δ ⊔ lsuc 0ℓ)
    LipschitzD c L = ∀ x y e → 0S ≤S e → (∀ i → Close e (c x i) (c y i)) → ∀ θ → Close (L *S e) (at s fin x θ) (at s fin y θ)

    -- some embedding with k outputs, and weights, are Separated with error ε
    SeparatedWith : ℕ → Sg → Set (δ ⊔ lsuc 0ℓ)
    SeparatedWith k ε = Σ (D → Vec k) (λ T → Σ (Fin k → SgT Θ) (λ w → Σ (FinTs w) (λ fw → Σ (SgT Θ) (λ a → Σ (FinT a) (λ fa →
      Separated s fin w a fw fa T (λ _ → 0S) ε)))))

    -- k = (1 + m)ᵈ, d the dimension of the parameters
    GridSeparated : Set (δ ⊔ lsuc 0ℓ)
    GridSeparated = ∣ Θ ∣ → ∀ {d} (cᵗ : Fin d → SgT Θ) (fc : FinTs cᵗ) → InCube (coords {Θ} cᵗ fc) →
      ∀ L → LipschitzΘ (coords {Θ} cᵗ fc) L → ∀ m h → Mesh m h → SeparatedWith (suc m ^ d) (L *S h)

  -- k = (1 + m)ᵈ, d the dimension of the data
  GridHistogram : Set (lsuc (lsuc 0ℓ))
  GridHistogram = ∀ {Θ : QBS S} {D : Set₁} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) → D →
    ∀ {d} (c : D → Vec d) → InCube c → ∀ L → LipschitzD {Θ = Θ} s fin c L → ∀ m h → Mesh m h →
    SeparatedWith {Θ = Θ} s fin (suc m ^ d) (L *S h)

  FineEnough : Set₁
  FineEnough = ∀ L ε → 0S ≤S L → 0S <S ε → Σ ℕ (λ m → Σ Sg (λ h → Mesh m h × (L *S h) ≤S ε))
