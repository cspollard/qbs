{-# OPTIONS --safe --without-K #-}

-- Cylinder tests and step functions on Cantor space (`plans/09-bh-weight.md`, item M1).
--   * `cylH u`, the indicator of the sequences that start with the word u;
--   * `pre n c`, the word of the first n bits of c;
--   * `stepH n g`, the step function x ↦ g (first n bits of x) (`stepH-pt`);
--   * `∫-stepH`: ∫ (stepH n g) h dp = Σ_{|u| = n} g u ∫ (cylH u) h dp;
--   * `cyl-split`: cylH u = cylH (u ∷ʳ true) + cylH (u ∷ʳ false).
-- Route: a sum over the words of length n of a function times the indicator has one non-zero term
-- (`UniquenessCantor.sumW-unique`).
module QBS.Continuous.CantorCyl where

open import Level using (lower)
open import Function.Bundles using (_⟨$⟩_)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using ([]; _∷_; _∷ʳ_; length)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (tt)
import Relation.Binary.PropositionalEquality.Core as ≡

open import QBS.Core
import QBS.Probes as Probes
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Borel.Core using (Cantor)
open import QBS.Borel.Cells using (Word; Match; dropC; cylMatch; true≢false)
open import QBS.Borel.Merge using (Cyl-borel)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Indicators using (module Indicators)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.UniquenessCantor using (module UniquenessCantor)

-- the first n bits
pre : ℕ → Cantor → Word
pre zero c = []
pre (suc n) c = c zero ∷ pre n (dropC 1 c)

length-pre : ∀ n c → length (pre n c) ≡.≡ n
length-pre zero c = ≡.refl
length-pre (suc n) c = ≡.cong suc (length-pre n (dropC 1 c))

match-pre : ∀ n c → Match (pre n c) c
match-pre zero c = tt
match-pre (suc n) c = ≡.refl , match-pre n (dropC 1 c)

match-unique : ∀ n u c → length u ≡.≡ n → Match u c → u ≡.≡ pre n c
match-unique zero [] c l m = ≡.refl
match-unique (suc n) (b ∷ u) c l (e , m) = ≡.cong₂ _∷_ (≡.sym e) (match-unique n u (dropC 1 c) (≡.cong predℕ l) m)
  where
    predℕ : ℕ → ℕ
    predℕ zero = zero
    predℕ (suc k) = k

-- extending a word at the end
match-snoc : ∀ u b c → Match (u ∷ʳ b) c → Match u c × (c (length u) ≡.≡ b)
match-snoc [] b c (e , _) = tt , e
match-snoc (a ∷ u) b c (e , m) = let m′ , e′ = match-snoc u b (dropC 1 c) m in (e , m′) , e′

snoc-match : ∀ u b c → Match u c → c (length u) ≡.≡ b → Match (u ∷ʳ b) c
snoc-match [] b c m e = e , tt
snoc-match (a ∷ u) b c (e′ , m) e = e′ , snoc-match u b (dropC 1 c) m e

module CantorCyl (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; ≤-trans; ≤-reflexive; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong;
    *-assoc; *-identityʳ; *-comm; zeroʳ; +-identityˡ; +-identityʳ) renaming (Carrier to ∣A∣)
  open Indicators A (lemOf lem₁) using (χ; χ-in; χ-out; χ-≤1)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open Product (lemOf lem₁) using (cmul)
  open UniquenessCantor (lemOf lem₁) using (χR; sumW; sumW-cong; sumW-unique)
  open QBS
  open Hom

  private
    ℛ = Probes.ℛQ S
    ∣ℛ∣ = ∣ ℛ ∣

  cylH : Word → Hom S ℛ WQ
  cylH u = χR (Cyl-borel (cylMatch 0 u))

  cyl-in : ∀ u x → Match u (lower x) → map (cylH u) ⟨$⟩ x ≈ 1#
  cyl-in u x m = χ-in (Match u) x m

  cyl-out : ∀ u x → (Match u (lower x) → ⊥) → map (cylH u) ⟨$⟩ x ≈ 0#
  cyl-out u x n = χ-out (Match u) x n

  -- every cylinder lies in the empty word's, which is everything
  cyl-le : ∀ u x → map (cylH u) ⟨$⟩ x ≤ map (cylH []) ⟨$⟩ x
  cyl-le u x = ≤-trans (χ-≤1 (Match u) x) (≤-reflexive (sym (cyl-in [] x tt)))

  -- only the word of the first n bits has a non-zero term
  pick : ∀ n (g : Word → ∣A∣) x → sumW n (λ u → g u * (map (cylH u) ⟨$⟩ x)) ≈ g (pre n (lower x))
  pick n g x = sumW-unique n (lower x) (g (pre n (lower x)))
    (λ u l m → trans (*-cong (val u l m) (cyl-in u x m)) (*-identityʳ _))
    (λ u l nm → trans (*-cong refl (cyl-out u x nm)) (zeroʳ _))
    where
      val : ∀ u → length u ≡.≡ n → Match u (lower x) → g u ≈ g (pre n (lower x))
      val u l m = ≡.subst (λ v → g u ≈ g v) (match-unique n u (lower x) l m) refl

  sumWH : ℕ → (Word → Hom S ℛ WQ) → Hom S ℛ WQ
  sumWH zero F = F []
  sumWH (suc n) F = addX (sumWH n (λ u → F (true ∷ u))) (sumWH n (λ u → F (false ∷ u)))

  sumWH-pt : ∀ n F x → map (sumWH n F) ⟨$⟩ x ≈ sumW n (λ u → map (F u) ⟨$⟩ x)
  sumWH-pt zero F x = refl
  sumWH-pt (suc n) F x = +-cong (sumWH-pt n (λ u → F (true ∷ u)) x) (sumWH-pt n (λ u → F (false ∷ u)) x)

  ∫-sumWH : ∀ (p : C.Pre (XW ℛ)) n F → ∫ᴹ {ℛ} p (sumWH n F) ≈ sumW n (λ u → ∫ᴹ {ℛ} p (F u))
  ∫-sumWH p zero F = refl
  ∫-sumWH p (suc n) F = trans (∫ᴹ-addX {ℛ} p (sumWH n (λ u → F (true ∷ u))) (sumWH n (λ u → F (false ∷ u))))
    (+-cong (∫-sumWH p n (λ u → F (true ∷ u))) (∫-sumWH p n (λ u → F (false ∷ u))))

  stepH : ℕ → (Word → ∣A∣) → Hom S ℛ WQ
  stepH n g = sumWH n (λ u → mulH {ℛ} (constW {ℛ} (g u)) (cylH u))

  stepH-pt : ∀ n g x → map (stepH n g) ⟨$⟩ x ≈ g (pre n (lower x))
  stepH-pt n g x = trans (sumWH-pt n (λ u → mulH {ℛ} (constW {ℛ} (g u)) (cylH u)) x) (pick n g x)

  ∫-stepH : ∀ (p : C.Pre (XW ℛ)) n g (h : Hom S ℛ WQ) →
    ∫ᴹ {ℛ} p (mulH {ℛ} (stepH n g) h) ≈ sumW n (λ u → g u * ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) h))
  ∫-stepH p n g h = trans (∫ᴹ-cong {ℛ} p {mulH {ℛ} (stepH n g) h} {sumWH n terms} pt)
    (trans (∫-sumWH p n terms) (sumW-cong n (λ u _ → cmul p (g u) (mulH {ℛ} (cylH u) h))))
    where
      terms : Word → Hom S ℛ WQ
      terms u = mulH {ℛ} (constW {ℛ} (g u)) (mulH {ℛ} (cylH u) h)
      pt : ∀ x → map (mulH {ℛ} (stepH n g) h) ⟨$⟩ x ≈ map (sumWH n terms) ⟨$⟩ x
      pt x = trans (*-cong (stepH-pt n g x) refl) (sym (trans (sumWH-pt n terms x)
        (trans (sumW-cong n (λ u _ → trans (*-cong refl (*-comm _ _)) (sym (*-assoc _ _ _))))
          (pick n (λ u → g u * (map h ⟨$⟩ x)) x))))

  private
    split-on : ∀ u x → Match u (lower x) → ∀ b → lower x (length u) ≡.≡ b →
      map (cylH u) ⟨$⟩ x ≈ (map (cylH (u ∷ʳ true)) ⟨$⟩ x) + (map (cylH (u ∷ʳ false)) ⟨$⟩ x)
    split-on u x m true e = trans (cyl-in u x m) (sym (trans (+-cong
      (cyl-in (u ∷ʳ true) x (snoc-match u true (lower x) m e))
      (cyl-out (u ∷ʳ false) x (λ m′ → true≢false (≡.trans (≡.sym e) (proj₂ (match-snoc u false (lower x) m′))))))
      (+-identityʳ 1#)))
    split-on u x m false e = trans (cyl-in u x m) (sym (trans (+-cong
      (cyl-out (u ∷ʳ true) x (λ m′ → true≢false (≡.trans (≡.sym (proj₂ (match-snoc u true (lower x) m′))) e)))
      (cyl-in (u ∷ʳ false) x (snoc-match u false (lower x) m e)))
      (+-identityˡ 1#)))

    split-off : ∀ u x → (Match u (lower x) → ⊥) →
      map (cylH u) ⟨$⟩ x ≈ (map (cylH (u ∷ʳ true)) ⟨$⟩ x) + (map (cylH (u ∷ʳ false)) ⟨$⟩ x)
    split-off u x nm = trans (cyl-out u x nm) (sym (trans (+-cong
      (cyl-out (u ∷ʳ true) x (λ m → nm (proj₁ (match-snoc u true (lower x) m))))
      (cyl-out (u ∷ʳ false) x (λ m → nm (proj₁ (match-snoc u false (lower x) m))))) (+-identityˡ 0#)))

  cyl-split : ∀ u x → map (cylH u) ⟨$⟩ x ≈ (map (cylH (u ∷ʳ true)) ⟨$⟩ x) + (map (cylH (u ∷ʳ false)) ⟨$⟩ x)
  cyl-split u x = go (lemOf lem₁ (Match u (lower x)))
    where
      go : Match u (lower x) ⊎ (Match u (lower x) → ⊥) →
        map (cylH u) ⟨$⟩ x ≈ (map (cylH (u ∷ʳ true)) ⟨$⟩ x) + (map (cylH (u ∷ʳ false)) ⟨$⟩ x)
      go (inj₁ m) = split-on u x m (lower x (length u)) ≡.refl
      go (inj₂ nm) = split-off u x nm
