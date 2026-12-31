{-# OPTIONS --safe --without-K #-}

-- A test with a finite integral is finite almost everywhere (helper for `Continuous/TotalVar` and `RadonNikodym`).
-- For a ∈ [0, ∞] and tests on X against any s-finite p:
--   * `finW : WQ ⇒ WQ`, 1 on the finite values and 0 at ∞ (`finW-le`, `finW-fin`, `finW-inf`);
--   * `∫-ae-zero`: if ∫ z = 0 then tests that agree wherever z = 0 have the same integral;
--   * `∫-ae-fin`: if ∫ u < ∞ then tests that agree wherever u is finite have the same integral.
-- Route: `finW` is `MonoTest.antiH` and the indicator `infW` of a = ∞ is `monoH`.  N = supₙ n z is 0 where z is, and ∞
-- elsewhere, and ∫ N = 0 by monotone convergence, so f ≤ g + N gives `∫-ae-zero`.  For `∫-ae-fin`, n · infW(u) ≤ u for
-- every n, so infW∘u integrates to 0 (a non-zero c has nat k · c ≥ 1 for some k, by `Reciprocal`).
module QBS.Continuous.AlmostFinite where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; suc) renaming (_*_ to _*ℕ_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Rational.Unnormalised.Base using (0ℚᵘ) renaming (_≤_ to _≤ℚ_)
open import Data.Rational.Unnormalised.Properties using (<-irrefl; ≃-refl; positive⁻¹)
open import Algebra.Bundles using (CommutativeSemiring)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (module Cut; _⊑_; mk⊑)
open import QBS.Analysis.RationalLemmas using (nat-bound; nat-suc; ≤-<-trans; ≃-<ʳ; ≃-sym; lt-add; 0<1)
  renaming (nat to natℚ)
open import QBS.Analysis.ExpLower using (natE≋)
open import QBS.Continuous.LebesgueDyadicAlg using (module LebesgueDyadicAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.MonoTest using (module MonoTest)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.Reciprocal using (module Reciprocal)

open Cut using (mem)
open _⊑_ using (ap)

module AlmostFinite (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-assoc; *-comm; *-identityˡ;
    *-identityʳ; zeroˡ; zeroʳ; +-identityʳ; +-comm; *-mono; ≤-refl; ≤-trans; ≤-reflexive; ≤-antisym; ≤-+ʳ; 0-least;
    ⨆; ⨆-ub; ⨆-lub; commutativeSemiring)
    renaming (Carrier to ∣A∣)
  open import Algebra.Properties.Semiring.Mult (CommutativeSemiring.semiring commutativeSemiring) using (×1-homo-*)
  open Bounded A using (Bnd; nat)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open MonoTest lem₁ using (monoH; antiH)
  open MonusAlg lem₁ using (cut-total)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open SupTest (lemOf lem₁) using (supH; ∫ᴹ-sup; ∫ᴹ-monoX)
  open Product (lemOf lem₁) using (cmul)
  open SignedLimitsAlg lem₁ using (cancel-le)
  open Reciprocal lem₁ using (recip-mul; recip-bnd)
  open LebesgueDyadicAlg (lemOf lem₁) using (natE≈nat)
  open Hom

  nat-mono : ∀ n → nat n ≤ nat (suc n)
  nat-mono n = ≤-trans (≤-+ʳ {nat n} {1#}) (≤-reflexive (+-comm (nat n) 1#))

  -- a value that is not bounded is above every natural number
  nat≤∞ : ∀ a → (Bnd a → ⊥) → ∀ n → nat n ≤ a
  nat≤∞ a nb n with cut-total (nat n) a
  ... | inj₁ le = le
  ... | inj₂ le = ⊥-elim (nb (n , le))

  nat1 : nat 1 ≈ 1#
  nat1 = +-identityʳ 1#

  -- every rational is below some natural number
  nat-mem : ∀ k q → q ≤ℚ natℚ k → mem (nat (suc k)) q
  nat-mem k q le = ap (≤-reflexive (natE≈nat (suc k))) q (ap (proj₂ (natE≋ (lemOf lem₁) k)) q
    (≤-<-trans le (≃-<ʳ (≃-sym (nat-suc k)) (lt-add 0<1))))

  -- and above every value
  ≤∞ : ∀ a → (Bnd a → ⊥) → ∀ b → b ≤ a
  ≤∞ a na b = mk⊑ (λ q _ → let k , q≤k = nat-bound q in ap (nat≤∞ a na (suc k)) q (nat-mem k q q≤k))

  private
    one-le-fin : ∀ c → (c ≈ 0# → ⊥) → Bnd c → Σ ℕ (λ k → 1# ≤ nat k * c)
    one-le-fin c nz bc = proj₁ (recip-bnd c nz) , ≤-trans (≤-reflexive (sym (recip-mul c nz bc)))
      (≤-trans (*-mono c (proj₂ (recip-bnd c nz))) (≤-reflexive (*-comm c _)))

    one-le-∞ : ∀ c → (Bnd c → ⊥) → Σ ℕ (λ k → 1# ≤ nat k * c)
    one-le-∞ c nb = 1 , ≤-trans (≤-reflexive (sym nat1))
      (≤-trans (nat≤∞ c nb 1) (≤-reflexive (sym (trans (*-cong nat1 refl) (*-identityˡ c)))))

  -- a value other than 0 has a natural multiple above 1
  one-le : ∀ c → (c ≈ 0# → ⊥) → Σ ℕ (λ k → 1# ≤ nat k * c)
  one-le c nz with lem₁ (Bnd c)
  ... | inj₁ bc = one-le-fin c nz bc
  ... | inj₂ nb = one-le-∞ c nb

  1≰0 : 1# ≤ 0# → ⊥
  1≰0 le = <-irrefl ≃-refl (ap le 0ℚᵘ (positive⁻¹ _))

  nat-suc≰ : ∀ M → nat (suc M) ≤ nat M → ⊥
  nat-suc≰ M le = 1≰0 (cancel-le {nat M} (M , ≤-refl)
    (≤-trans (≤-reflexive (+-comm (nat M) 1#)) (≤-trans le (≤-reflexive (sym (+-identityʳ _))))))

  -- the multiples of a non-zero value are unbounded
  le-multiples : ∀ c → (c ≈ 0# → ⊥) → ∀ m → Σ ℕ (λ n → nat m ≤ nat n * c)
  le-multiples c nz m = m *ℕ k , ≤-trans (≤-reflexive (sym (*-identityʳ (nat m))))
    (≤-trans (*-mono (nat m) (proj₂ (one-le c nz)))
      (≤-reflexive (trans (sym (*-assoc (nat m) (nat k) c)) (*-cong (sym (×1-homo-* m k)) refl))))
    where k = proj₁ (one-le c nz)

  private
    finF infF : ∀ a → Bnd a ⊎ (Bnd a → ⊥) → ∣A∣
    finF a (inj₁ _) = 1#
    finF a (inj₂ _) = 0#
    infF a (inj₁ _) = 0#
    infF a (inj₂ _) = 1#

    Bnd-≤ : ∀ {a b} → a ≤ b → Bnd b → Bnd a
    Bnd-≤ le (n , h) = n , ≤-trans le h

    finF-anti : ∀ {a b} (d : Bnd a ⊎ (Bnd a → ⊥)) (e : Bnd b ⊎ (Bnd b → ⊥)) → a ≤ b → finF b e ≤ finF a d
    finF-anti (inj₁ _) (inj₁ _) le = ≤-refl
    finF-anti (inj₂ na) (inj₁ fb) le = ⊥-elim (na (Bnd-≤ le fb))
    finF-anti _ (inj₂ _) le = 0-least

    infF-mono : ∀ {a b} (d : Bnd a ⊎ (Bnd a → ⊥)) (e : Bnd b ⊎ (Bnd b → ⊥)) → a ≤ b → infF a d ≤ infF b e
    infF-mono (inj₁ _) _ le = 0-least
    infF-mono (inj₂ na) (inj₁ fb) le = ⊥-elim (na (Bnd-≤ le fb))
    infF-mono (inj₂ _) (inj₂ _) le = ≤-refl

    finG infG : ∣A∣ → ∣A∣
    finG a = finF a (lem₁ (Bnd a))
    infG a = infF a (lem₁ (Bnd a))

    finG-anti : ∀ {a b} → a ≤ b → finG b ≤ finG a
    finG-anti {a} {b} = finF-anti (lem₁ (Bnd a)) (lem₁ (Bnd b))

    infG-mono : ∀ {a b} → a ≤ b → infG a ≤ infG b
    infG-mono {a} {b} = infF-mono (lem₁ (Bnd a)) (lem₁ (Bnd b))

  -- 1 on the finite values, 0 at ∞
  finW : Hom S WQ WQ
  finW = antiH finG (λ e → ≤-antisym (finG-anti (≤-reflexive (sym e))) (finG-anti (≤-reflexive e))) finG-anti

  -- 1 at ∞, 0 on the finite values
  infW : Hom S WQ WQ
  infW = monoH infG (λ e → ≤-antisym (infG-mono (≤-reflexive e)) (infG-mono (≤-reflexive (sym e)))) infG-mono

  finW-le : ∀ a → map finW ⟨$⟩ a ≤ 1#
  finW-le a = go (lem₁ (Bnd a))
    where
      go : (d : Bnd a ⊎ (Bnd a → ⊥)) → finF a d ≤ 1#
      go (inj₁ _) = ≤-refl
      go (inj₂ _) = 0-least

  finW-fin : ∀ a → Bnd a → map finW ⟨$⟩ a ≈ 1#
  finW-fin a fa = go (lem₁ (Bnd a))
    where
      go : (d : Bnd a ⊎ (Bnd a → ⊥)) → finF a d ≈ 1#
      go (inj₁ _) = refl
      go (inj₂ na) = ⊥-elim (na fa)

  finW-inf : ∀ a → (Bnd a → ⊥) → map finW ⟨$⟩ a ≈ 0#
  finW-inf a na = go (lem₁ (Bnd a))
    where
      go : (d : Bnd a ⊎ (Bnd a → ⊥)) → finF a d ≈ 0#
      go (inj₁ fa) = ⊥-elim (na fa)
      go (inj₂ _) = refl

  private
    infW-fin : ∀ a → infG a ≈ 0# → Bnd a
    infW-fin a = go (lem₁ (Bnd a))
      where
        go : (d : Bnd a ⊎ (Bnd a → ⊥)) → infF a d ≈ 0# → Bnd a
        go (inj₁ fa) _ = fa
        go (inj₂ _) e = ⊥-elim (1≰0 (≤-reflexive e))

    nat-infW : ∀ n a → nat n * infG a ≤ a
    nat-infW n a = go (lem₁ (Bnd a))
      where
        go : (d : Bnd a ⊎ (Bnd a → ⊥)) → nat n * infF a d ≤ a
        go (inj₁ _) = ≤-trans (≤-reflexive (zeroʳ _)) 0-least
        go (inj₂ na) = ≤-trans (≤-reflexive (*-identityʳ _)) (nat≤∞ a na n)

  module _ {X : QBS S} (p : C.Pre (XW X)) where

    private
      mults : Hom S X WQ → ℕ → Hom S X WQ
      mults z n = mulH {X} (constW {X} (nat n)) z

      mults-inc : ∀ z n x → map (mults z n) ⟨$⟩ x ≤ map (mults z (suc n)) ⟨$⟩ x
      mults-inc z n x = ≤-trans (≤-reflexive (*-comm _ _))
        (≤-trans (*-mono (map z ⟨$⟩ x) (nat-mono n)) (≤-reflexive (*-comm _ _)))

      ∫-mults : ∀ z → ∫ᴹ {X} p z ≈ 0# → ∫ᴹ {X} p (supH (mults z)) ≈ 0#
      ∫-mults z e = trans (∫ᴹ-sup p (mults z) (mults-inc z))
        (≤-antisym (⨆-lub (λ n → ∫ᴹ {X} p (mults z n)) (λ n → ∫ᴹ-monoX p {mults z n} {mults z (suc n)} (mults-inc z n))
          (λ n → ≤-reflexive (trans (cmul p (nat n) z) (trans (*-cong refl e) (zeroʳ _))))) 0-least)

      -- where z is not 0, supₙ n z is above everything
      below-mults : ∀ z x → (map z ⟨$⟩ x ≈ 0# → ⊥) → ∀ a → a ≤ map (supH (mults z)) ⟨$⟩ x
      below-mults z x nz a = mk⊑ (λ q _ → let k , q≤k = nat-bound q
                                              n , h = le-multiples (map z ⟨$⟩ x) nz (suc k)
                                          in n , ap h q (nat-mem k q q≤k))

      ae-le : ∀ (z f g : Hom S X WQ) → ∫ᴹ {X} p z ≈ 0# → (∀ x → map z ⟨$⟩ x ≈ 0# → map f ⟨$⟩ x ≤ map g ⟨$⟩ x) →
        ∫ᴹ {X} p f ≤ ∫ᴹ {X} p g
      ae-le z f g e h = ≤-trans (∫ᴹ-monoX p {f} {addX g (supH (mults z))} pt)
        (≤-reflexive (trans (∫ᴹ-addX {X} p g (supH (mults z))) (trans (+-cong refl (∫-mults z e)) (+-identityʳ _))))
        where
          pt : ∀ x → map f ⟨$⟩ x ≤ (map g ⟨$⟩ x) + (map (supH (mults z)) ⟨$⟩ x)
          pt x with lem₁ (map z ⟨$⟩ x ≈ 0#)
          ... | inj₁ zz = ≤-trans (h x zz) ≤-+ʳ
          ... | inj₂ nz = ≤-trans (below-mults z x nz (map f ⟨$⟩ x))
            (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _)))

    -- tests that agree where a test vanishes have the same integral when it vanishes almost everywhere
    ∫-ae-zero : ∀ (z f g : Hom S X WQ) → ∫ᴹ {X} p z ≈ 0# → (∀ x → map z ⟨$⟩ x ≈ 0# → map f ⟨$⟩ x ≈ map g ⟨$⟩ x) →
      ∫ᴹ {X} p f ≈ ∫ᴹ {X} p g
    ∫-ae-zero z f g e h = ≤-antisym (ae-le z f g e (λ x zz → ≤-reflexive (h x zz)))
      (ae-le z g f e (λ x zz → ≤-reflexive (sym (h x zz))))

    private
      ∫-infW : ∀ (u : Hom S X WQ) → Bnd (∫ᴹ {X} p u) → ∫ᴹ {X} p (_∘H_ S infW u) ≈ 0#
      ∫-infW u (M , bu) with lem₁ (∫ᴹ {X} p (_∘H_ S infW u) ≈ 0#)
      ... | inj₁ e = e
      ... | inj₂ nz = ⊥-elim (nat-suc≰ M (≤-trans (proj₂ big) (≤-trans (≤-reflexive (sym (cmul p (nat (proj₁ big)) z)))
              (≤-trans (∫ᴹ-monoX p {mults z (proj₁ big)} {u} (λ x → nat-infW (proj₁ big) (map u ⟨$⟩ x))) bu))))
        where
          z = _∘H_ S infW u
          big = le-multiples (∫ᴹ {X} p z) nz (suc M)

    ∫-ae-fin : ∀ (u f g : Hom S X WQ) → Bnd (∫ᴹ {X} p u) → (∀ x → Bnd (map u ⟨$⟩ x) → map f ⟨$⟩ x ≈ map g ⟨$⟩ x) →
      ∫ᴹ {X} p f ≈ ∫ᴹ {X} p g
    ∫-ae-fin u f g bu h = ∫-ae-zero (_∘H_ S infW u) f g (∫-infW u bu) (λ x e → h x (infW-fin (map u ⟨$⟩ x) e))
