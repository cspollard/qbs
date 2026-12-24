{-# OPTIONS --safe --without-K #-}

-- Translations of the real line `RQ` by a signed value (helper for `Continuous/ExpFamilyGauss`).  Points of `RQ` may be
-- infinite, so the value of x (`val`, the signed value of `idT`) is taken at finite points (`Fin`) only.  A translation
-- `Tr η` is a pair of morphisms S, T with val (S y) ≃ val y + η and val (T y) ≃ val y − η at finite y, both preserving
-- and reflecting finiteness, with |S y| ≤ |y| + a for a finite a, and ∫ h(S y) dy ≈ ∫ h(y) dy (`RealShift.∫-shiftR`,
-- `∫-shiftNegR`).  `translation η` exists for every signed η, by comparing its two parts (`MonusAlg.cut-total`).
module QBS.Continuous.ExpFamilyGaussTr where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.RealLine using (module RealLine)
open import QBS.Continuous.RealScale using (module RealScale)
open import QBS.Continuous.RealShift using (module RealShift)
open import QBS.Continuous.RealShiftNull using (module RealShiftNull)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.Intervals using (module Intervals)

module ExpFamilyGaussTr (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _+_; 0#; refl; sym; trans; +-cong; +-comm; +-identityʳ; +-identityˡ; ≤-trans;
    ≤-reflexive; ≤-+ʳ; commutativeSemiring) renaming (Carrier to ∣A∣)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open Bounded A using (Sg; _≃_; ≃-sym; ≃-trans; mk≃; _+S_; -S_; Bnd; finite; ι)
  open Sg
  open SubSemiring finite using (Is-+; Is-0)
  open Bounded A using (+S-cong; ≃-refl)
  open SFinite lem using (∫ᴹ)
  open SignedTest lem₁ using (at⁺; at⁻; idT)
  open RealLine lem₁ using (RQ; lebR)
  open RealScale lem₁ using (reflRH)
  open RealShift lem₁ using (shiftRH; shiftNegRH; shift-inl; shift-inr-le; shift-inr-gt; ∫-shiftR; ∫-shiftNegR)
  open RealShiftNull lem₁ using (toGe; toLe)
  open Monus lem₁ using (monus; monus-add)
  open MonusAlg lem₁ using (cut-total)
  open LebesgueShiftAlg lem using (total)
  open Intervals lem using (Ge)
  open QBS
  open Hom

  -- the positive and negative parts of x
  p n : ∣ RQ ∣ → ∣A∣
  p y = at⁺ idT y
  n y = at⁻ idT y

  Fin : ∣ RQ ∣ → Set₁
  Fin y = Bnd (p y) × Bnd (n y)

  val : ∀ y → Fin y → Sg
  val y (bp , bn) = record { pos = p y ; neg = n y ; pos-fin = bp ; neg-fin = bn }

  bnd-le : ∀ {a b : ∣A∣} → a ≤ b → Bnd b → Bnd a
  bnd-le le (m , b≤) = m , ≤-trans le b≤

  private
    ≤+ˡ : ∀ a b → a ≤ b + a
    ≤+ˡ a b = ≤-trans ≤-+ʳ (≤-reflexive (+-comm a b))

    -- |S y| ≤ |y| + t gives finiteness
    fin-by : ∀ {y z t} → Bnd t → p z + n z ≤ (p y + n y) + t → Fin y → Fin z
    fin-by bt le (bp , bn) = bnd-le (≤-trans ≤-+ʳ le) all , bnd-le (≤-trans (≤+ˡ _ _) le) all
      where all = Is-+ (Is-+ bp bn) bt

  record Tr (η : Sg) : Set₁ where
    field
      Sᵗ Tᵗ : Hom S RQ RQ
      S-fin : ∀ y → Fin y → Fin (map Sᵗ ⟨$⟩ y)
      S-fin⁻ : ∀ y → Fin (map Sᵗ ⟨$⟩ y) → Fin y
      T-fin : ∀ y → Fin y → Fin (map Tᵗ ⟨$⟩ y)
      T-fin⁻ : ∀ y → Fin (map Tᵗ ⟨$⟩ y) → Fin y
      S-val : ∀ y (f : Fin y) (g : Fin (map Sᵗ ⟨$⟩ y)) → val (map Sᵗ ⟨$⟩ y) g ≃ val y f +S η
      T-val : ∀ y (f : Fin y) (g : Fin (map Tᵗ ⟨$⟩ y)) → val (map Tᵗ ⟨$⟩ y) g ≃ val y f +S (-S η)
      S-bound : Σ ∣A∣ (λ a → Bnd a × (∀ y → p (map Sᵗ ⟨$⟩ y) + n (map Sᵗ ⟨$⟩ y) ≤ (p y + n y) + a))
      S-int : ∀ h → ∫ᴹ {RQ} lebR (_∘H_ S h Sᵗ) ≈ ∫ᴹ {RQ} lebR h

  Tr-resp : ∀ {η η′} → η ≃ η′ → Tr η → Tr η′
  Tr-resp {η} {η′} e tr = record
    { Sᵗ = Sᵗ ; Tᵗ = Tᵗ ; S-fin = S-fin ; S-fin⁻ = S-fin⁻ ; T-fin = T-fin ; T-fin⁻ = T-fin⁻ ; S-bound = S-bound
    ; S-int = S-int
    ; S-val = λ y f g → ≃-trans {val (map Sᵗ ⟨$⟩ y) g} {val y f +S η} {val y f +S η′} (S-val y f g)
        (+S-cong {val y f} {val y f} {η} {η′} (≃-refl {val y f}) e)
    ; T-val = λ y f g → ≃-trans {val (map Tᵗ ⟨$⟩ y) g} {val y f +S (-S η)} {val y f +S (-S η′)} (T-val y f g)
        (+S-cong {val y f} {val y f} { -S η} { -S η′} (≃-refl {val y f}) (Bounded.-S-cong A {η} {η′} e))
    }
    where open Tr tr

  ----------------------------------------------------------------------------
  -- translation by a finite t ≥ 0, to the right and to the left

  module Shift (t : ∣A∣) (bt : Bnd t) where

    R L : Hom S RQ RQ
    R = shiftRH t bt
    L = shiftNegRH t bt

    -- what is known of x + t at y
    record At (y z : ∣ RQ ∣) : Set₁ where
      field
        rel : p z + n y ≈ (p y + t) + n z
        up : p z + n z ≤ (p y + n y) + t
        down : p y + n y ≤ (p z + n z) + t

    private
      at-inl : ∀ x z → p z ≈ x + t → n z ≈ 0# → At (inj₁ x) z
      at-inl x z ep en = record
        { rel = trans (+-identityʳ _) (trans ep (sym (trans (+-cong refl en) (+-identityʳ _))))
        ; up = ≤-reflexive (trans (+-cong ep en)
            (solve 2 (λ x t → (x :+ t) :+ con 0 := (x :+ con 0) :+ t) refl x t))
        ; down = ≤-trans (≤-reflexive (+-identityʳ x)) (≤-trans ≤-+ʳ (≤-trans ≤-+ʳ (≤-trans ≤-+ʳ
            (≤-reflexive (sym (+-cong (+-cong ep en) (refl {t}))))))) }

      at-le : ∀ x z → x ≤ t → p z ≈ monus t x → n z ≈ 0# → At (inj₂ x) z
      at-le x z xt ep en = record
        { rel = trans (+-cong ep refl) (trans (+-comm _ _) (trans split
            (sym (trans (+-cong (+-identityˡ t) en) (+-identityʳ t)))))
        ; up = ≤-trans (≤-reflexive (trans (+-cong ep en) (+-identityʳ _)))
            (≤-trans (≤-trans (≤+ˡ _ x) (≤-reflexive split)) (≤+ˡ t _))
        ; down = ≤-trans (≤-reflexive (+-identityˡ x)) (≤-trans xt (≤+ˡ t _)) }
        where
          split : x + monus t x ≈ t
          split = monus-add t x (bnd-le xt bt) xt

      at-gt : ∀ x z → t ≤ x → p z ≈ 0# → n z ≈ monus x t → At (inj₂ x) z
      at-gt x z tx ep en = record
        { rel = trans (+-cong ep refl) (trans (+-identityˡ x)
            (trans (sym split) (sym (+-cong (+-identityˡ t) en))))
        ; up = ≤-trans (≤-reflexive (trans (+-cong ep en) (+-identityˡ _)))
            (≤-trans (≤-trans (≤+ˡ _ t) (≤-reflexive (trans split (sym (+-identityˡ x))))) ≤-+ʳ)
        ; down = ≤-reflexive (trans (+-identityˡ x) (trans (sym split) (trans (+-comm t _)
            (sym (+-cong (trans (+-cong ep en) (+-identityˡ _)) (refl {t})))))) }
        where
          split : t + monus x t ≈ x
          split = monus-add x t bt tx

    at : ∀ y → At y (map R ⟨$⟩ y)
    at (inj₁ x) = at-inl x (map R ⟨$⟩ inj₁ x) (Func.cong (map (proj₁ idT)) (shift-inl t bt x))
      (Func.cong (map (proj₂ idT)) (shift-inl t bt x))
    at (inj₂ x) = [ below , above ]′ (lem (Ge x t))
      where
        below : Ge x t → At (inj₂ x) (map R ⟨$⟩ inj₂ x)
        below g = at-le x (map R ⟨$⟩ inj₂ x) (toLe g) (Func.cong (map (proj₁ idT)) (shift-inr-le t bt x (toLe g)))
          (Func.cong (map (proj₂ idT)) (shift-inr-le t bt x (toLe g)))
        above : (Ge x t → ⊥) → At (inj₂ x) (map R ⟨$⟩ inj₂ x)
        above no = at-gt x (map R ⟨$⟩ inj₂ x) ([ (λ xt → ⊥-elim (no (toGe xt))) , (λ h → h) ]′ (total x t))
          (Func.cong (map (proj₁ idT)) e) (Func.cong (map (proj₂ idT)) e)
          where e = shift-inr-gt t bt x (λ xt → no (toGe xt))

    -- reflection swaps the parts
    p-refl : ∀ y → p (map reflRH ⟨$⟩ y) ≈ n y
    p-refl (inj₁ x) = refl
    p-refl (inj₂ x) = refl

    n-refl : ∀ y → n (map reflRH ⟨$⟩ y) ≈ p y
    n-refl (inj₁ x) = refl
    n-refl (inj₂ x) = refl

    private
      swap : ∀ y → p (map reflRH ⟨$⟩ y) + n (map reflRH ⟨$⟩ y) ≈ p y + n y
      swap y = trans (+-cong (p-refl y) (n-refl y)) (+-comm _ _)

      L-swap : ∀ y → p (map L ⟨$⟩ y) + n (map L ⟨$⟩ y) ≈
        p (map R ⟨$⟩ (map reflRH ⟨$⟩ y)) + n (map R ⟨$⟩ (map reflRH ⟨$⟩ y))
      L-swap y = swap (map R ⟨$⟩ (map reflRH ⟨$⟩ y))

    L-up : ∀ y → p (map L ⟨$⟩ y) + n (map L ⟨$⟩ y) ≤ (p y + n y) + t
    L-up y = ≤-trans (≤-reflexive (L-swap y))
      (≤-trans (At.up (at (map reflRH ⟨$⟩ y))) (≤-reflexive (+-cong (swap y) refl)))

    L-down : ∀ y → p y + n y ≤ (p (map L ⟨$⟩ y) + n (map L ⟨$⟩ y)) + t
    L-down y = ≤-trans (≤-reflexive (sym (swap y)))
      (≤-trans (At.down (at (map reflRH ⟨$⟩ y))) (≤-reflexive (+-cong (sym (L-swap y)) refl)))

    L-rel : ∀ y → p (map L ⟨$⟩ y) + (n y + t) ≈ p y + n (map L ⟨$⟩ y)
    L-rel y = trans (+-cong (p-refl w) refl)
      (trans (solve 3 (λ a b t → a :+ (b :+ t) := (b :+ t) :+ a) refl (n w) (n y) t)
      (trans (+-cong (+-cong (sym (p-refl y)) refl) refl) (trans (sym (At.rel (at (map reflRH ⟨$⟩ y))))
      (trans (+-cong refl (n-refl y)) (trans (+-comm _ _) (+-cong refl (sym (n-refl w))))))))
      where w = map R ⟨$⟩ (map reflRH ⟨$⟩ y)

    R-val : ∀ y f g → val (map R ⟨$⟩ y) g ≃ val y f +S ι bt
    R-val y f g = mk≃ 0# Is-0 (+-cong (trans (+-cong refl (+-identityʳ (n y))) (At.rel (at y))) refl)

    L-val : ∀ y f g → val (map L ⟨$⟩ y) g ≃ val y f +S (-S ι bt)
    L-val y f g = mk≃ 0# Is-0 (+-cong (trans (L-rel y) (+-cong (sym (+-identityʳ (p y))) refl)) refl)

    right : Tr (ι bt)
    right = record
      { Sᵗ = R ; Tᵗ = L
      ; S-fin = λ y → fin-by bt (At.up (at y)) ; S-fin⁻ = λ y → fin-by bt (At.down (at y))
      ; T-fin = λ y → fin-by bt (L-up y) ; T-fin⁻ = λ y → fin-by bt (L-down y)
      ; S-val = R-val ; T-val = L-val
      ; S-bound = t , bt , λ y → At.up (at y)
      ; S-int = ∫-shiftR t bt }

    left : Tr (-S ι bt)
    left = record
      { Sᵗ = L ; Tᵗ = R
      ; S-fin = λ y → fin-by bt (L-up y) ; S-fin⁻ = λ y → fin-by bt (L-down y)
      ; T-fin = λ y → fin-by bt (At.up (at y)) ; T-fin⁻ = λ y → fin-by bt (At.down (at y))
      ; S-val = L-val
      ; T-val = λ y f g → ≃-trans {val (map R ⟨$⟩ y) g} {val y f +S ι bt} {val y f +S (-S (-S ι bt))} (R-val y f g)
          (mk≃ 0# Is-0 refl)
      ; S-bound = t , bt , L-up
      ; S-int = ∫-shiftNegR t bt }

  ----------------------------------------------------------------------------
  -- every signed value

  private
    nonneg : ∀ η → neg η ≤ pos η → Tr η
    nonneg η le = Tr-resp {ι bt} {η} (≃-sym {η} {ι bt} e) (Shift.right t bt)
      where
        t = monus (pos η) (neg η)
        split : neg η + t ≈ pos η
        split = monus-add (pos η) (neg η) (neg-fin η) le
        bt : Bnd t
        bt = bnd-le (≤-trans (≤+ˡ t (neg η)) (≤-reflexive split)) (pos-fin η)
        e : η ≃ ι bt
        e = mk≃ 0# Is-0 (+-cong (trans (+-identityʳ _) (trans (sym split) (+-comm _ _))) refl)

    nonpos : ∀ η → pos η ≤ neg η → Tr η
    nonpos η le = Tr-resp { -S ι bt} {η} (≃-sym {η} { -S ι bt} e) (Shift.left t bt)
      where
        t = monus (neg η) (pos η)
        split : pos η + t ≈ neg η
        split = monus-add (neg η) (pos η) (pos-fin η) le
        bt : Bnd t
        bt = bnd-le (≤-trans (≤+ˡ t (pos η)) (≤-reflexive split)) (neg-fin η)
        e : η ≃ -S ι bt
        e = mk≃ 0# Is-0 (+-cong (trans split (sym (+-identityˡ _))) refl)

  translation : ∀ η → Tr η
  translation η = [ nonneg η , nonpos η ]′ (cut-total (neg η) (pos η))
