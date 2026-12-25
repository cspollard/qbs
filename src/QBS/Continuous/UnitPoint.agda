{-# OPTIONS --safe --without-K #-}

-- The points of the unit interval `AQ` as signed values, and a retraction of the signed values onto them:
--   * `emb x`, the signed value of the point x (`emb-cong`, `emb-inj`), with 0S ≤S emb x ≤S 1S (`emb-nonneg`, `emb≤1`);
--   * `clamp s`, the point min (max s 0) 1, for any signed value s;
--   * `emb-clamp` : 0S ≤S s → s ≤S 1S → emb (clamp s) ≃ s, and `clamp-emb` : clamp (emb x) is x.
-- Route: a point is a cut a ≤ 1, so it is finite and `emb x = ι a`.  min (max s 0) 1 is nonnegative, so it is ι d for a
-- bounded cut d (`SignedField.nonneg-rep`), and d ≤ 1.  Bounds by `SignedLattice`, injectivity by `≤S-cancel`.
-- Plan 07, item 66 (b).
module QBS.Continuous.UnitPoint where

open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_]′)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Sample using (module UnitInterval)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedLattice using (module SignedLattice)
open import QBS.Continuous.SignedField using (module SignedField)

module UnitPoint (lem₁ : LEM₁) where
  private
    A = Lebesgue.A (lemOf lem₁)
  open OmegaSemiring A using (_≈_; _≤_; _+_; 0#; 1#; refl; +-cong; +-identityʳ; +-mono; 0-least;
    ≤-refl; ≤-trans; ≤-reflexive; ≤-antisym) renaming (sym to symᴬ)
  open Bounded A using (finite; Bnd; Sg; _≃_; mk≃; ≃-refl; ≃-sym; ≃-trans; 0S; 1S; ι)
  open SubSemiring finite using (Is-0; Is-1)
  open SignedOrderTotal lem₁ using (_≤S_; ≤S-intro; ≤S-cancel; ≤S-total; ≤S-refl; ≤S-resp; ≤S-antisym; ≃⇒≤S;
    ≤S-stable; ≤S-trans; 0<1S)
  open SignedLattice lem₁ using (maxS; minS; x≤maxS; y≤maxS; minS≤x; minS≤y; maxS-lub; minS-glb)
  open SignedField lem₁ using (nonneg-rep)
  open UnitInterval A using (AQ)
  open QBS AQ using (∣_∣)

  private
    bnd-pt : (x : ∣_∣) → Bnd (proj₁ x)
    bnd-pt x = proj₁ Is-1 , ≤-trans (proj₂ x) (proj₂ Is-1)

  emb : ∣_∣ → Sg
  emb x = ι (bnd-pt x)

  emb-cong : ∀ x y → proj₁ x ≈ proj₁ y → emb x ≃ emb y
  emb-cong x y e = mk≃ 0# Is-0 (+-cong (+-cong e refl) refl)

  private
    ι-reflects : ∀ {a b} (ba : Bnd a) (bb : Bnd b) → ι ba ≤S ι bb → a ≤ b
    ι-reflects {a} {b} ba bb le = ≤-trans (≤-reflexive (symᴬ (+-identityʳ a)))
      (≤-trans (≤S-cancel le) (≤-reflexive (+-identityʳ b)))

    ι-mono : ∀ {a b} (ba : Bnd a) (bb : Bnd b) → a ≤ b → ι ba ≤S ι bb
    ι-mono ba bb le = ≤S-intro (+-mono le ≤-refl)

  emb-inj : ∀ x y → emb x ≃ emb y → proj₁ x ≈ proj₁ y
  emb-inj x y e = ≤-antisym (ι-reflects (bnd-pt x) (bnd-pt y) (≃⇒≤S e))
    (ι-reflects (bnd-pt y) (bnd-pt x) (≃⇒≤S (≃-sym {emb x} {emb y} e)))

  emb-nonneg : ∀ x → 0S ≤S emb x
  emb-nonneg x = ι-mono Is-0 (bnd-pt x) 0-least

  emb≤1 : ∀ x → emb x ≤S 1S
  emb≤1 x = ι-mono (bnd-pt x) Is-1 (proj₂ x)

  private
    cut01 : Sg → Sg
    cut01 s = minS (maxS s 0S) 1S

    0≤1S : 0S ≤S 1S
    0≤1S = [ (λ le → le) , (λ 1≤0 → ⊥-elim (0<1S 1≤0)) ]′ (≤S-total 0S 1S)

    cut01-nonneg : ∀ s → 0S ≤S cut01 s
    cut01-nonneg s = minS-glb (≤S-stable (y≤maxS s 0S)) 0≤1S

    cut01≤1 : ∀ s → cut01 s ≤S 1S
    cut01≤1 s = ≤S-stable (minS≤y (maxS s 0S) 1S)

    -- a signed value in [0, 1] is left alone
    cut01-id : ∀ s → 0S ≤S s → s ≤S 1S → cut01 s ≃ s
    cut01-id s lo hi = ≤S-antisym {cut01 s} {s}
      (≤S-trans {cut01 s} {maxS s 0S} {s} (≤S-stable (minS≤x (maxS s 0S) 1S)) (maxS-lub (≤S-refl {s}) lo))
      (minS-glb (≤S-stable (x≤maxS s 0S)) hi)

    rep : ∀ s → Σ[ d ∈ _ ] Σ[ bd ∈ Bnd d ] cut01 s ≃ ι bd
    rep s = nonneg-rep (cut01-nonneg s)

    rep≤1 : ∀ s → proj₁ (rep s) ≤ 1#
    rep≤1 s = let (d , bd , e) = rep s in
      ι-reflects bd Is-1 (≤S-resp {cut01 s} {ι bd} {1S} {1S} e (≃-refl {1S}) (cut01≤1 s))

  -- the point min (max s 0) 1
  clamp : Sg → ∣_∣
  clamp s = proj₁ (rep s) , rep≤1 s

  private
    emb-clamp-cut : ∀ s → emb (clamp s) ≃ cut01 s
    emb-clamp-cut s = let (d , bd , e) = rep s in
      ≃-trans {emb (clamp s)} {ι bd} {cut01 s} (mk≃ 0# Is-0 refl) (≃-sym {cut01 s} {ι bd} e)

  emb-clamp : ∀ s → 0S ≤S s → s ≤S 1S → emb (clamp s) ≃ s
  emb-clamp s lo hi = ≃-trans {emb (clamp s)} {cut01 s} {s} (emb-clamp-cut s) (cut01-id s lo hi)

  clamp-emb : ∀ x → proj₁ (clamp (emb x)) ≈ proj₁ x
  clamp-emb x = emb-inj (clamp (emb x)) x (emb-clamp (emb x) (emb-nonneg x) (emb≤1 x))
