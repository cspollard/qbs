{-# OPTIONS --safe --without-K #-}

-- Radon–Nikodym on Cantor space (`plans/09-bh-weight.md`, item M1).
-- For s-finite p and q on Cantor space with p of finite mass and q ≤ p (on every test):
--   * `radon-nikodym`: there is a test g with ∫ h dq = ∫ g h dp for every test h.
-- Route: g = g k₀ + Σ d⁺ − Σ d⁻ along the subsequence of `RadonNikodymLim`, with the negative series cut to 0 where it
-- is infinite (`lim`); it is finite almost everywhere, and there g + tail⁻ J = g kⱼ + tail⁺ J (`lim-id`).  So
-- ∫ (cylH u) g is q of the cylinder up to 2 · 2⁻ᴶ C for every J ≥ |u| (`RadonNikodymStep.g-cyl`), hence equal to
-- it (`Arch.arch`), and `CantorUnique.uniq-cyl` concludes.
module QBS.Continuous.RadonNikodym where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc) renaming (_+_ to _+ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties using (+-identityʳ; +-suc; m≤m+n; m≤n⇒m≤1+n) renaming (≤-trans to ℕ≤-trans)
import Data.Nat.Base as ℕ
open import Data.List.Base using ([]; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
import Relation.Binary.PropositionalEquality as ≡

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Series using (module Series)
open import QBS.Borel.Cells using (Word)
import QBS.Probes as Probes
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.AlmostFinite using (module AlmostFinite)
open import QBS.Continuous.TestSeries using (module TestSeries)
open import QBS.Continuous.CantorCyl using (module CantorCyl)
open import QBS.Continuous.CantorUnique using (module CantorUnique)
open import QBS.Continuous.RadonNikodymStep using (module RadonNikodymStep)
open import QBS.Continuous.RadonNikodymLim using (module RadonNikodymLim)

module RadonNikodym (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc; +-comm; +-assoc;
    *-identityˡ; *-identityʳ; zeroˡ; distribˡ; +-mono; *-mono; ≤-refl; ≤-trans; ≤-antisym; ≤-+ʳ; 0-least)
    renaming (+-identityʳ to +-idʳ; ≤-reflexive to ≤ᴬ; Carrier to ∣A∣)
  open Arch (lowerRealsArch (lemOf lem₁)) using (arch; hp; hp-double; hp-≤)
  open Bounded A using (Bnd; nat; finite)
  open import QBS.Analysis.Signed using (SubSemiring)
  open SubSemiring finite using (Is-0; Is-1; Is-+)
  open Series A using (psum; ∑ᶠ; ∑ᶠ-cong; ∑ᶠ-shift; ∑ᶠ-lub; psum≤∑ᶠ)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX; monusH)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open Monus lem₁ using (monus; monus-add)
  open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
  open AlmostFinite lem₁ using (finW; finW-fin; finW-inf; ∫-ae-fin)
  open TestSeries lem₁ using (serH-pt)
  open CantorCyl lem₁ using (cylH; cyl-le; cyl-in)
  open CantorUnique lem₁ using (uniq-cyl)
  open RadonNikodymLim lem₁ using (module Lim; cancel; bnd≤; tw; tw-hp)
  open QBS
  open Hom

  private
    ℛ = Probes.ℛQ S

    -- a series splits into a partial sum and a tail
    ∑-split : ∀ (a : ℕ → ∣A∣) J → ∑ᶠ a ≈ psum a J + ∑ᶠ (λ i → a (i +ℕ J))
    ∑-split a zero = trans (∑ᶠ-cong (λ i → ≡.subst (λ m → a i ≈ a m) (≡.sym (+-identityʳ i)) refl))
      (sym (trans (+-comm _ _) (+-idʳ _)))
    ∑-split a (suc J) = trans (∑-split a J) (trans (+-cong refl (trans (∑ᶠ-shift (λ i → a (i +ℕ J)))
      (+-cong refl (∑ᶠ-cong (λ i → ≡.subst (λ m → a (suc (i +ℕ J)) ≈ a m) (≡.sym (+-suc i J)) refl)))))
      (sym (+-assoc _ _ _)))

    tw≥ : ∀ (tw : ℕ → ∣A∣) → tw zero ≈ 1# → (∀ n → tw (suc n) ≈ tw n + tw n) → ∀ m → nat m ≤ tw m
    tw≥ tw t0 ts zero = 0-least
    tw≥ tw t0 ts (suc m) = ≤-trans (+-mono (one m) (tw≥ tw t0 ts m)) (≤ᴬ (sym (ts m)))
      where
        one : ∀ n → 1# ≤ tw n
        one zero = ≤ᴬ (sym t0)
        one (suc n) = ≤-trans (one n) (≤-trans ≤-+ʳ (≤ᴬ (sym (ts n))))

    hp-anti : ∀ m n → hp (m +ℕ n) ≤ hp n
    hp-anti zero n = ≤-refl
    hp-anti (suc m) n = ≤-trans (hp-≤ (m +ℕ n)) (hp-anti m n)

  module Limit (p q : C.Pre (XW ℛ)) (fin : Bnd (∫ᴹ {ℛ} p (constW {ℛ} 1#))) (q≤p : ∀ h → ∫ᴹ {ℛ} q h ≤ ∫ᴹ {ℛ} p h) where
    open RadonNikodymStep.Density lem₁ p q fin q≤p using (qm; g; g-le; g-cyl)
    open Lim p q fin q≤p using (k; j≤k; d⁺; d⁻; D-pt; tail⁺; tail⁻; tail⁺-int; tail⁻-int; C₁; C-fin)

    private
      T⁺ T⁻ g₀ : Hom S ℛ WQ
      T⁺ = tail⁺ 0
      T⁻ = tail⁻ 0
      g₀ = g (k 0)

      a⁺ a⁻ : ∣ ℛ ∣ → ℕ → ∣A∣
      a⁺ x i = map (d⁺ i) ⟨$⟩ x
      a⁻ x i = map (d⁻ i) ⟨$⟩ x

      val : ∀ (e : ℕ → Hom S ℛ WQ) x J → map (TestSeries.serH lem₁ (λ i → e (i +ℕ J))) ⟨$⟩ x
        ≈ ∑ᶠ (λ i → map (e (i +ℕ J)) ⟨$⟩ x)
      val e x J = serH-pt (λ i → e (i +ℕ J)) x

      split⁺ : ∀ x J → map T⁺ ⟨$⟩ x ≈ psum (a⁺ x) J + (map (tail⁺ J) ⟨$⟩ x)
      split⁺ x J = trans (val d⁺ x 0) (trans (∑ᶠ-cong (λ i → ≡.subst (λ m → a⁺ x m ≈ a⁺ x i) (≡.sym (+-identityʳ i)) refl))
        (trans (∑-split (a⁺ x) J) (+-cong refl (sym (val d⁺ x J)))))

      split⁻ : ∀ x J → map T⁻ ⟨$⟩ x ≈ psum (a⁻ x) J + (map (tail⁻ J) ⟨$⟩ x)
      split⁻ x J = trans (val d⁻ x 0) (trans (∑ᶠ-cong (λ i → ≡.subst (λ m → a⁻ x m ≈ a⁻ x i) (≡.sym (+-identityʳ i)) refl))
        (trans (∑-split (a⁻ x) J) (+-cong refl (sym (val d⁻ x J)))))

      -- the differences telescope
      tele : ∀ x J → (map (g (k J)) ⟨$⟩ x) + psum (a⁻ x) J ≈ (map g₀ ⟨$⟩ x) + psum (a⁺ x) J
      tele x zero = refl
      tele x (suc J) = trans (shuffle _ _ _) (trans (+-cong (D-pt (k J) (k (suc J)) x) refl)
        (trans (swap _ _ _) (trans (+-cong (tele x J) refl) (+-assoc _ _ _))))
        where
          shuffle : ∀ a b c → a + (b + c) ≈ (a + c) + b
          shuffle a b c = trans (+-cong refl (+-comm b c)) (sym (+-assoc a c b))
          swap : ∀ a b c → (a + b) + c ≈ (a + c) + b
          swap a b c = trans (+-assoc a b c) (shuffle a b c)

      T⁻-le : ∀ x → map T⁻ ⟨$⟩ x ≤ (map g₀ ⟨$⟩ x) + (map T⁺ ⟨$⟩ x)
      T⁻-le x = ≤-trans (≤ᴬ (trans (val d⁻ x 0)
        (∑ᶠ-cong (λ i → ≡.subst (λ m → a⁻ x m ≈ a⁻ x i) (≡.sym (+-identityʳ i)) refl))))
        (∑ᶠ-lub (λ N → ≤-trans (≤-trans ≤-+ʳ (≤ᴬ (+-comm _ _))) (≤-trans (≤ᴬ (tele x N))
          (+-mono ≤-refl (≤-trans (≤-+ʳ {b = map (tail⁺ N) ⟨$⟩ x}) (≤ᴬ (sym (split⁺ x N))))))))

      cutT : Hom S ℛ WQ
      cutT = mulH {ℛ} (_∘H_ S finW T⁻) T⁻

      cut-fin : ∀ x → Bnd (map T⁻ ⟨$⟩ x) → map cutT ⟨$⟩ x ≈ map T⁻ ⟨$⟩ x
      cut-fin x b = trans (*-cong (finW-fin (map T⁻ ⟨$⟩ x) b) refl) (*-identityˡ _)

      cut-bnd-by : ∀ x → Bnd (map T⁻ ⟨$⟩ x) ⊎ (Bnd (map T⁻ ⟨$⟩ x) → ⊥) → Bnd (map cutT ⟨$⟩ x)
      cut-bnd-by x (inj₁ b) = bnd≤ (≤ᴬ (cut-fin x b)) b
      cut-bnd-by x (inj₂ nb) = bnd≤ (≤ᴬ (trans (*-cong (finW-inf (map T⁻ ⟨$⟩ x) nb) refl) (zeroˡ _))) Is-0

    lim : Hom S ℛ WQ
    lim = monusH (addX g₀ T⁺) cutT (λ x → bnd-rat _ (cut-bnd-by x (lem₁ _)))

    private
      sum-id : ∀ x → Bnd (map T⁻ ⟨$⟩ x) → (map T⁻ ⟨$⟩ x) + (map lim ⟨$⟩ x) ≈ (map g₀ ⟨$⟩ x) + (map T⁺ ⟨$⟩ x)
      sum-id x b = trans (+-cong (sym (cut-fin x b)) refl)
        (monus-add _ _ (bnd≤ (≤ᴬ (cut-fin x b)) b) (≤-trans (≤ᴬ (cut-fin x b)) (T⁻-le x)))

    lim-id : ∀ x → Bnd (map T⁻ ⟨$⟩ x) → ∀ J →
      (map lim ⟨$⟩ x) + (map (tail⁻ J) ⟨$⟩ x) ≈ (map (g (k J)) ⟨$⟩ x) + (map (tail⁺ J) ⟨$⟩ x)
    lim-id x b J = cancel (psum (a⁻ x) J) Sfin (trans (move _ _ _) (trans (+-cong (sym (split⁻ x J)) refl)
      (trans (sum-id x b) (trans (+-cong refl (split⁺ x J)) (trans (sym (+-assoc _ _ _))
        (trans (+-cong (sym (tele x J)) refl) (move′ _ _ _)))))))
      where
        Sfin : Bnd (psum (a⁻ x) J)
        Sfin = bnd≤ (≤-trans ≤-+ʳ (≤ᴬ (sym (split⁻ x J)))) b
        move : ∀ s l t → s + (l + t) ≈ (s + t) + l
        move s l t = trans (+-cong refl (+-comm l t)) (sym (+-assoc s t l))
        move′ : ∀ v s t → (v + s) + t ≈ s + (v + t)
        move′ v s t = trans (+-cong (+-comm v s) refl) (+-assoc s v t)

    private
      ε : ℕ → ∣A∣
      ε J = C₁ * (hp J + hp J)

      T⁻-int : Bnd (∫ᴹ {ℛ} p T⁻)
      T⁻-int = bnd≤ (tail⁻-int 0) (SubSemiring.Is-* finite {C₁} {hp 0 + hp 0} C-fin (Is-+ {hp 0} {hp 0} Is-1 Is-1))

      cyl-drop : ∀ u (h : Hom S ℛ WQ) → ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) h) ≤ ∫ᴹ {ℛ} p h
      cyl-drop u h = ∫ᴹ-monoX p {mulH {ℛ} (cylH u) h} {h} (λ x → ≤-trans (≤ᴬ (*-comm _ _))
        (≤-trans (*-mono (map h ⟨$⟩ x) (≤-trans (cyl-le u x) (≤ᴬ (cyl-in [] x _)))) (≤ᴬ (*-identityʳ _))))

      cyl-id : ∀ u J → length u ≤ℕ J → ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) lim) + ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) (tail⁻ J))
        ≈ qm u + ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) (tail⁺ J))
      cyl-id u J le = trans (sym (∫ᴹ-addX {ℛ} p l⁻ l⁺)) (trans (∫-ae-fin p T⁻ (addX l⁻ l⁺) (addX r⁻ r⁺) T⁻-int pt)
        (trans (∫ᴹ-addX {ℛ} p r⁻ r⁺) (+-cong (g-cyl (k J) u (ℕ≤-trans le (j≤k J))) refl)))
        where
          l⁻ = mulH {ℛ} (cylH u) lim
          l⁺ = mulH {ℛ} (cylH u) (tail⁻ J)
          r⁻ = mulH {ℛ} (cylH u) (g (k J))
          r⁺ = mulH {ℛ} (cylH u) (tail⁺ J)
          pt : ∀ x → Bnd (map T⁻ ⟨$⟩ x) → map (addX l⁻ l⁺) ⟨$⟩ x ≈ map (addX r⁻ r⁺) ⟨$⟩ x
          pt x b = trans (sym (distribˡ _ _ _)) (trans (*-cong refl (lim-id x b J)) (distribˡ _ _ _))

      -- the error is eventually below 2⁻ⁿ
      small : ∀ (u : ℕ) n → Σ ℕ (λ J → u ≤ℕ J × Σ ℕ (λ _ → ε J ≤ hp n))
      small u n = suc (u +ℕ (a +ℕ n)) , m≤n⇒m≤1+n (m≤m+n u _) , 0 ,
        ≤-trans (*-mono C₁ (≤-trans (≤ᴬ (hp-double (u +ℕ (a +ℕ n)))) (hp-anti u (a +ℕ n))))
          (≤-trans (≤ᴬ (*-comm _ _)) (≤-trans (*-mono (hp (a +ℕ n)) C≤) (≤ᴬ (trans (*-comm _ _) (cut a)))))
        where
          a = proj₁ C-fin
          C≤ : C₁ ≤ tw a
          C≤ = ≤-trans (proj₂ C-fin) (tw≥ tw refl (λ _ → refl) a)
          cut : ∀ m → tw m * hp (m +ℕ n) ≈ hp n
          cut m = trans (*-cong refl (hp-+ m)) (trans (sym (*-assoc _ _ _)) (trans (*-cong (tw-hp m) refl) (*-identityˡ _)))
            where
              hp-+ : ∀ b → hp (b +ℕ n) ≈ hp b * hp n
              hp-+ zero = sym (trans (*-cong (Arch.hp-zero (lowerRealsArch (lemOf lem₁))) refl) (*-identityˡ _))
              hp-+ (suc b) = trans (*-cong refl (hp-+ b)) (sym (*-assoc _ _ _))

      I : Word → ∣A∣
      I u = ∫ᴹ {ℛ} p (mulH {ℛ} (cylH u) lim)

      I≤ : ∀ u → I u ≤ qm u
      I≤ u = arch (λ n → let J , le , _ , small-J = small (length u) n in
        ≤-trans ≤-+ʳ (≤-trans (≤ᴬ (cyl-id u J le))
          (+-mono ≤-refl (≤-trans (cyl-drop u (tail⁺ J)) (≤-trans (tail⁺-int J) small-J)))))

      ≤I : ∀ u → qm u ≤ I u
      ≤I u = arch (λ n → let J , le , _ , small-J = small (length u) n in
        ≤-trans ≤-+ʳ (≤-trans (≤ᴬ (sym (cyl-id u J le)))
          (+-mono ≤-refl (≤-trans (cyl-drop u (tail⁻ J)) (≤-trans (tail⁻-int J) small-J)))))

    density : ∀ h → ∫ᴹ {ℛ} q h ≈ ∫ᴹ {ℛ} p (mulH {ℛ} lim h)
    density h = trans (uniq-cyl q (reweightPre {ℛ} lim p) agree qfin h) (∫ᴹ-reweight {ℛ} lim p h)
      where
        agree : ∀ u → ∫ᴹ {ℛ} q (cylH u) ≈ ∫ᴹ {ℛ} (reweightPre {ℛ} lim p) (cylH u)
        agree u = trans (≤-antisym (≤I u) (I≤ u)) (trans (∫ᴹ-cong {ℛ} p {mulH {ℛ} (cylH u) lim} {mulH {ℛ} lim (cylH u)}
          (λ x → *-comm _ _)) (sym (∫ᴹ-reweight {ℛ} lim p (cylH u))))
        qfin : Bnd (∫ᴹ {ℛ} q (cylH []))
        qfin = bnd≤ (≤-trans (q≤p (cylH [])) (∫ᴹ-monoX p {cylH []} {constW {ℛ} 1#} (λ x → ≤ᴬ (cyl-in [] x _)))) fin

  -- p of finite mass and q ≤ p: q has a density with respect to p
  radon-nikodym : (p q : C.Pre (XW ℛ)) → Bnd (∫ᴹ {ℛ} p (constW {ℛ} 1#)) → (∀ h → ∫ᴹ {ℛ} q h ≤ ∫ᴹ {ℛ} p h) →
    Σ (Hom S ℛ WQ) (λ g → ∀ h → ∫ᴹ {ℛ} q h ≈ ∫ᴹ {ℛ} p (mulH {ℛ} g h))
  radon-nikodym p q fin q≤p = Limit.lim p q fin q≤p , Limit.density p q fin q≤p
