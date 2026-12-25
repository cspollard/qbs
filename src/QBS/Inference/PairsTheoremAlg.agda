{-# OPTIONS --safe --without-K #-}

-- Sums of affine images of vectors, over any commutative ring (algebra for `Inference/PairsTheorem`; plan 07, item 65).
-- For a k × m matrix M and a vector b in the ring:
--   * `affine M b y = M y + b`, with `affine-cong`;
--   * `sumV-affine`: Σᵢ (M yᵢ + b) ≈ M (Σᵢ yᵢ) + N b for N vectors yᵢ, where `copies N b = N b` is the N-fold sum of b;
--   * `sumV-affine-cong`: N vectors yᵢ and N vectors zᵢ with equal sums have affine images with equal sums.  The number
--     N is the same on both sides; without that the terms N b would differ.
-- Route: one row at a time, `SgLinAlg.Σ-+` splits the sum and `ExpFamAlg.·-sumV` moves the row past it.
module QBS.Inference.PairsTheoremAlg where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)

open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)

module PairsTheoremAlg {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R using (_*_; _+_; +-cong; *-cong; refl; sym; setoid)
  open SgLinAlg R using (Vec; Mat; _≈V_; _+V_; _·_; _*Mv_; Σ; Σ-cong; Σ-+)
  open ExpFamAlg R using (sumV; ·-sumV; scaleA)
  open import Relation.Binary.Reasoning.Setoid setoid

  affine : ∀ {k m} → Mat k m → Vec k → Vec m → Vec k
  affine M b y = M *Mv y +V b

  affine-cong : ∀ {k m} (M : Mat k m) (b : Vec k) {y z : Vec m} → y ≈V z → affine M b y ≈V affine M b z
  affine-cong {m = m} M b h j = +-cong (Σ-cong m (λ l → *-cong refl (h l))) refl

  -- N b, the N-fold sum of b
  copies : ∀ {k} → ℕ → Vec k → Vec k
  copies N b j = scaleA N (b j)

  sumV-affine : ∀ {N k m} (M : Mat k m) (b : Vec k) (y : Fin N → Vec m) →
    sumV (λ i → affine M b (y i)) ≈V affine M (copies N b) (sumV y)
  sumV-affine {N} M b y j = begin
    Σ N (λ i → M j · y i + b j)              ≈⟨ Σ-+ N (λ i → M j · y i) (λ _ → b j) ⟩
    Σ N (λ i → M j · y i) + scaleA N (b j)   ≈⟨ +-cong (sym (·-sumV (M j) y)) refl ⟩
    M j · sumV y + scaleA N (b j)            ∎

  sumV-affine-cong : ∀ {N k m} (M : Mat k m) (b : Vec k) (y z : Fin N → Vec m) → sumV y ≈V sumV z →
    sumV (λ i → affine M b (y i)) ≈V sumV (λ i → affine M b (z i))
  sumV-affine-cong {N} M b y z h j = begin
    sumV (λ i → affine M b (y i)) j    ≈⟨ sumV-affine M b y j ⟩
    affine M (copies N b) (sumV y) j   ≈⟨ affine-cong M (copies N b) h j ⟩
    affine M (copies N b) (sumV z) j   ≈⟨ sym (sumV-affine M b z j) ⟩
    sumV (λ i → affine M b (z i)) j    ∎
