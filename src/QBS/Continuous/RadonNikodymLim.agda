{-# OPTIONS --safe --without-K #-}

-- A limit of the cylinder densities `RadonNikodymStep.g` (`plans/09-bh-weight.md`, item M1).
--   * `E n = ∫ (g n)² dp` increases, and ∫ (g n − g m)² = E n − E m (`diff-sq`);
--   * a subsequence `k` with ∫ (g k₍ⱼ₊₁₎ − g kⱼ)² ≤ 4⁻ʲ (`k-sq`), so the positive and negative differences `d⁺ j`,
--     `d⁻ j` have ∫ (d⁺ j + d⁻ j) ≤ 2⁻ʲ C (`d-int`), where C is the mass of p plus 1;
--   * the tails `tail⁺ J`, `tail⁻ J` of the two series, with ∫ tail ≤ 2 · 2⁻ᴶ C (`tail⁺-int`, `tail⁻-int`).
-- Route: E is bounded by the mass of p, so it comes within 4⁻ʲ of its supremum (excluded middle and continuity of +);
-- then |d| ≤ 2⁻ʲ + 2ʲ d², and `TestSeries.∫-serH` with the geometric series.
module QBS.Continuous.RadonNikodymLim where

open import Level using (suc; zero)
open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; _⊔_) renaming (zero to zeroℕ; suc to sucℕ; _+_ to _+ℕ_; _≤_ to _≤ℕ_)
open import Data.Nat.Properties using (m≤m⊔n; m≤n⊔m; n≤1+n) renaming (≤-trans to ℕ≤-trans; ≤-refl to ℕ≤-refl)
import Data.Nat.Base as ℕ
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Rational.Unnormalised.Base using (0ℚᵘ)
open import Data.Rational.Unnormalised.Properties using (<-irrefl; ≃-refl; positive⁻¹)

open import QBS.Core
import QBS.Probes as Probes
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Series using (module Series)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.TestSeries using (module TestSeries)
open import QBS.Continuous.RadonNikodymStep using (module RadonNikodymStep)

open _⊑_ using (ap)

module RadonNikodymLim (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc; +-comm; +-assoc;
    *-identityˡ; *-identityʳ; +-identityʳ; zeroʳ; distribˡ; distribʳ; +-mono; *-mono; ≤-refl; ≤-trans; ≤-antisym; ≤-+ʳ;
    0-least; ≤-resp; ⨆; ⨆-ub; ⨆-lub; +-⨆; +-inc; commutativeSemiring)
    renaming (≤-reflexive to ≤ᴬ; Carrier to ∣A∣)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:=_; _:+_; _:*_)
  open Arch (lowerRealsArch (lemOf lem₁)) using (half; half+half; hp; hp-zero; hp-double; geo-sum)
  open Bounded A using (Bnd; finite)
  open import QBS.Analysis.Signed using (SubSemiring)
  open SubSemiring finite using (Is-+; Is-1)
  open Series A using (psum; ∑ᶠ; ∑ᶠ-mono; ∑ᶠ-scale; ∑ᶠ-shift)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX; monusH)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open Product (lemOf lem₁) using (cmul)
  open Monus lem₁ using (monus; monus-add; monus-zero; monus-cong)
  open MonusAlg lem₁ using (cut-total)
  open LebesgueShiftAlg (lemOf lem₁) using (bnd-rat)
  open SignedLimitsAlg lem₁ using (cancel-le)
  open TestSeries lem₁ using (serH; serH-pt; ∫-serH)
  open QBS
  open Hom

  private
    ℛ = Probes.ℛQ S

  -- cancelling a finite summand
  cancel : ∀ k {a b} → Bnd k → k + a ≈ k + b → a ≈ b
  cancel k bk e = ≤-antisym (cancel-le {k} bk (≤ᴬ e)) (cancel-le {k} bk (≤ᴬ (sym e)))

  bnd≤ : ∀ {a b} → a ≤ b → Bnd b → Bnd a
  bnd≤ le (n , h) = n , ≤-trans le h

  bnd1 : ∀ {a} → a ≤ 1# → Bnd a
  bnd1 le = bnd≤ le Is-1

  1≰0 : 1# ≤ 0# → ⊥
  1≰0 le = <-irrefl ≃-refl (ap le 0ℚᵘ (positive⁻¹ _))

  hp≰0 : ∀ n → hp n ≤ 0# → ⊥
  hp≰0 zeroℕ le = 1≰0 (≤-trans (≤ᴬ (sym hp-zero)) le)
  hp≰0 (sucℕ n) le = hp≰0 n (≤-trans (≤ᴬ (sym (hp-double n))) (≤-trans (+-mono le le) (≤ᴬ (+-identityʳ 0#))))

  -- the powers of 2, inverse to the powers of ½
  tw : ℕ → ∣A∣
  tw zeroℕ = 1#
  tw (sucℕ n) = tw n + tw n

  tw-hp : ∀ n → tw n * hp n ≈ 1#
  tw-hp zeroℕ = trans (*-cong refl hp-zero) (*-identityʳ 1#)
  tw-hp (sucℕ n) = trans (distribʳ _ _ _) (trans (sym (distribˡ _ _ _))
    (trans (*-cong refl (hp-double n)) (tw-hp n)))

  -- |d| ≤ ε + d² / ε
  young : ∀ n d → d ≤ hp n + tw n * (d * d)
  young n d = go (cut-total d (hp n))
    where
      go : (d ≤ hp n) ⊎ (hp n ≤ d) → d ≤ hp n + tw n * (d * d)
      go (inj₁ le) = ≤-trans le ≤-+ʳ
      go (inj₂ le) = ≤-trans (≤ᴬ (sym (trans (*-cong (tw-hp n) refl) (*-identityˡ d))))
        (≤-trans (≤ᴬ (trans (*-assoc _ _ _) refl)) (≤-trans (*-mono (tw n) (≤-trans (≤ᴬ (*-comm _ _)) (*-mono d le)))
          (≤-trans ≤-+ʳ (≤ᴬ (+-comm _ _)))))

  -- the differences of two bounded values
  private
    diff-le : ∀ a b → Bnd a → a ≤ b → (b + monus a b ≈ a + monus b a) ×
      ((monus b a + monus a b) * (monus b a + monus a b) + (a * b + a * b) ≈ a * a + b * b)
    diff-le a b fa le = trans (+-cong refl z) (trans (+-identityʳ b) (sym e)) ,
      trans (+-cong (*-cong dz dz) (+-cong (*-cong refl (sym e)) (*-cong refl (sym e))))
        (trans (ring a (monus b a)) (+-cong refl (*-cong e e)))
      where
        z : monus a b ≈ 0#
        z = monus-zero a b le
        e : a + monus b a ≈ b
        e = monus-add b a fa le
        dz : monus b a + monus a b ≈ monus b a
        dz = trans (+-cong refl z) (+-identityʳ _)
        ring : ∀ x d → d * d + (x * (x + d) + x * (x + d)) ≈ x * x + (x + d) * (x + d)
        ring = solve 2 (λ x d → d :* d :+ (x :* (x :+ d) :+ x :* (x :+ d)) := x :* x :+ (x :+ d) :* (x :+ d)) refl

  diff : ∀ a b → Bnd a → Bnd b → (b + monus a b ≈ a + monus b a) ×
    ((monus b a + monus a b) * (monus b a + monus a b) + (a * b + a * b) ≈ a * a + b * b)
  diff a b fa fb = go (cut-total a b)
    where
      go : (a ≤ b) ⊎ (b ≤ a) → _
      go (inj₁ le) = diff-le a b fa le
      go (inj₂ le) = let l , s = diff-le b a fb le in sym l ,
        trans (+-cong (*-cong (+-comm _ _) (+-comm _ _)) (+-cong (*-comm a b) (*-comm a b)))
          (trans s (+-comm _ _))

  module Lim (p q : C.Pre (XW ℛ)) (fin : Bnd (∫ᴹ {ℛ} p (constW {ℛ} 1#))) (q≤p : ∀ h → ∫ᴹ {ℛ} q h ≤ ∫ᴹ {ℛ} p h) where
    open RadonNikodymStep.Density lem₁ p q fin q≤p using (qm; g; g-le; cross; mass)

    E : ℕ → ∣A∣
    E n = ∫ᴹ {ℛ} p (mulH {ℛ} (g n) (g n))

    E-le : ∀ n → E n ≤ mass
    E-le n = ∫ᴹ-monoX p {mulH {ℛ} (g n) (g n)} {constW {ℛ} 1#} (λ x → ≤-trans (*-mono _ (g-le n x))
      (≤-trans (≤ᴬ (*-identityʳ _)) (g-le n x)))

    E-fin : ∀ n → Bnd (E n)
    E-fin n = bnd≤ (E-le n) fin

    gbnd : ∀ n x → Bnd (map (g n) ⟨$⟩ x)
    gbnd n x = bnd1 (g-le n x)

    D⁺ D⁻ : ℕ → ℕ → Hom S ℛ WQ
    D⁺ m n = monusH (g n) (g m) (λ x → bnd-rat _ (gbnd m x))
    D⁻ m n = monusH (g m) (g n) (λ x → bnd-rat _ (gbnd n x))

    D : ℕ → ℕ → Hom S ℛ WQ
    D m n = addX (D⁺ m n) (D⁻ m n)

    D-pt : ∀ m n x → (map (g n) ⟨$⟩ x) + (map (D⁻ m n) ⟨$⟩ x) ≈ (map (g m) ⟨$⟩ x) + (map (D⁺ m n) ⟨$⟩ x)
    D-pt m n x = proj₁ (diff _ _ (gbnd m x) (gbnd n x))

    diff-sq : ∀ m n → m ≤ℕ n → ∫ᴹ {ℛ} p (mulH {ℛ} (D m n) (D m n)) + E m ≈ E n
    diff-sq m n le = cancel (E m) (E-fin m) (trans (+-comm _ _) (trans (+-assoc _ _ _)
      (trans (sym integrals) (trans (∫ᴹ-cong {ℛ} p {addX d² (addX ab ab)} {addX (mulH {ℛ} (g m) (g m)) (mulH {ℛ} (g n) (g n))}
        (λ x → proj₂ (diff _ _ (gbnd m x) (gbnd n x))))
        (∫ᴹ-addX {ℛ} p (mulH {ℛ} (g m) (g m)) (mulH {ℛ} (g n) (g n)))))))
      where
        d² = mulH {ℛ} (D m n) (D m n)
        ab = mulH {ℛ} (g m) (g n)
        integrals : ∫ᴹ {ℛ} p (addX d² (addX ab ab)) ≈ ∫ᴹ {ℛ} p d² + (E m + E m)
        integrals = trans (∫ᴹ-addX {ℛ} p d² (addX ab ab))
          (+-cong refl (trans (∫ᴹ-addX {ℛ} p ab ab) (+-cong (cross m n le) (cross m n le))))

    E-mono : ∀ {m n} → m ≤ℕ n → E m ≤ E n
    E-mono {m} {n} le = ≤-trans ≤-+ʳ (≤-trans (≤ᴬ (+-comm _ _)) (≤ᴬ (diff-sq m n le)))

    E-inc : ∀ n → E n ≤ E (sucℕ n)
    E-inc n = E-mono (n≤1+n n)

    L : ∣A∣
    L = ⨆ E E-inc

    L-fin : Bnd L
    L-fin = bnd≤ (⨆-lub E E-inc E-le) fin

    private
      above : ∀ j → (Σ ℕ (λ n → L ≤ E n + hp j) → ⊥) → ∀ n → E n + hp j ≤ L
      above j no n = go (cut-total (E n + hp j) L)
        where
          go : (E n + hp j ≤ L) ⊎ (L ≤ E n + hp j) → E n + hp j ≤ L
          go (inj₁ le) = le
          go (inj₂ le) = ⊥-elim (no (n , le))

      near-by : ∀ j → Σ ℕ (λ n → L ≤ E n + hp j) ⊎ (Σ ℕ (λ n → L ≤ E n + hp j) → ⊥) → Σ ℕ (λ n → L ≤ E n + hp j)
      near-by j (inj₁ w) = w
      near-by j (inj₂ no) = ⊥-elim (hp≰0 j (cancel-le {L} L-fin (≤-trans
        (≤-trans (≤ᴬ (trans (+-comm _ _) (+-⨆ (hp j) E E-inc (+-inc (hp j) E-inc))))
          (⨆-lub _ (+-inc (hp j) E-inc) (λ n → ≤-trans (≤ᴬ (+-comm _ _)) (above j no n))))
        (≤ᴬ (sym (+-identityʳ L))))))

    near : ∀ j → Σ ℕ (λ n → L ≤ E n + hp j)
    near j = near-by j (lem₁ _)

    N : ℕ → ℕ
    N j = proj₁ (near (j +ℕ j))

    k : ℕ → ℕ
    k zeroℕ = N zeroℕ
    k (sucℕ j) = sucℕ (k j) ⊔ N (sucℕ j)

    k-step : ∀ j → sucℕ (k j) ≤ℕ k (sucℕ j)
    k-step j = m≤m⊔n _ _

    N≤k : ∀ j → N j ≤ℕ k j
    N≤k zeroℕ = ℕ≤-refl
    N≤k (sucℕ j) = m≤n⊔m (sucℕ (k j)) _

    j≤k : ∀ j → j ≤ℕ k j
    j≤k zeroℕ = ℕ.z≤n
    j≤k (sucℕ j) = ℕ≤-trans (ℕ.s≤s (j≤k j)) (k-step j)

    d⁺ d⁻ d : ℕ → Hom S ℛ WQ
    d⁺ j = D⁺ (k j) (k (sucℕ j))
    d⁻ j = D⁻ (k j) (k (sucℕ j))
    d j = D (k j) (k (sucℕ j))

    k-sq : ∀ j → ∫ᴹ {ℛ} p (mulH {ℛ} (d j) (d j)) ≤ hp (j +ℕ j)
    k-sq j = cancel-le {E (k j)} (E-fin (k j)) (≤-trans (≤ᴬ (trans (+-comm _ _)
      (diff-sq (k j) (k (sucℕ j)) (ℕ≤-trans (n≤1+n _) (k-step j)))))
      (≤-trans (⨆-ub E E-inc _) (≤-trans (proj₂ (near (j +ℕ j))) (+-mono (E-mono (N≤k j)) ≤-refl))))

    C₁ : ∣A∣
    C₁ = mass + 1#

    C-fin : Bnd C₁
    C-fin = Is-+ {mass} {1#} fin Is-1

    private
      hp-sq : ∀ j → hp (j +ℕ j) ≈ hp j * hp j
      hp-sq j = hp-+ j j
        where
          hp-+ : ∀ a b → hp (a +ℕ b) ≈ hp a * hp b
          hp-+ zeroℕ b = sym (trans (*-cong hp-zero refl) (*-identityˡ _))
          hp-+ (sucℕ a) b = trans (*-cong refl (hp-+ a b)) (sym (*-assoc _ _ _))

      tw-sq : ∀ j → tw j * hp (j +ℕ j) ≈ hp j
      tw-sq j = trans (*-cong refl (hp-sq j)) (trans (sym (*-assoc _ _ _)) (trans (*-cong (tw-hp j) refl) (*-identityˡ _)))

    d-int : ∀ j → ∫ᴹ {ℛ} p (d j) ≤ hp j * C₁
    d-int j = ≤-trans (∫ᴹ-monoX p {d j} {addX c t} (λ x → young j (map (d j) ⟨$⟩ x)))
      (≤-trans (≤ᴬ (trans (∫ᴹ-addX {ℛ} p c t) (+-cong (∫const (hp j)) (cmul p (tw j) d²))))
        (≤-trans (+-mono ≤-refl (≤-trans (*-mono (tw j) (k-sq j)) (≤ᴬ (tw-sq j))))
          (≤ᴬ (sym (trans (distribˡ _ _ _) (+-cong refl (*-identityʳ _)))))))
      where
        d² = mulH {ℛ} (d j) (d j)
        c = constW {ℛ} (hp j)
        t = mulH {ℛ} (constW {ℛ} (tw j)) d²
        ∫const : ∀ a → ∫ᴹ {ℛ} p (constW {ℛ} a) ≈ a * mass
        ∫const a = trans (∫ᴹ-cong {ℛ} p {constW {ℛ} a} {mulH {ℛ} (constW {ℛ} a) (constW {ℛ} 1#)} (λ _ → sym (*-identityʳ _)))
          (cmul p a (constW {ℛ} 1#))

    tail⁺ tail⁻ : ℕ → Hom S ℛ WQ
    tail⁺ J = serH (λ i → d⁺ (i +ℕ J))
    tail⁻ J = serH (λ i → d⁻ (i +ℕ J))

    private
      geo : ∀ J → ∑ᶠ (λ i → hp (i +ℕ J)) ≤ hp J + hp J
      geo J = ≤-trans (≤ᴬ (∑ᶠ-shift (λ i → hp (i +ℕ J)))) (+-mono ≤-refl (geo-sum J))

      tail-int : ∀ (e : ℕ → Hom S ℛ WQ) → (∀ j x → map (e j) ⟨$⟩ x ≤ map (d j) ⟨$⟩ x) → ∀ J →
        ∫ᴹ {ℛ} p (serH (λ i → e (i +ℕ J))) ≤ C₁ * (hp J + hp J)
      tail-int e le J = ≤-trans (≤ᴬ (∫-serH (λ i → e (i +ℕ J)) p))
        (≤-trans (∑ᶠ-mono (λ i → ≤-trans (∫ᴹ-monoX p {e (i +ℕ J)} {d (i +ℕ J)} (le (i +ℕ J)))
          (≤-trans (d-int (i +ℕ J)) (≤ᴬ (*-comm _ _)))))
          (≤-trans (≤ᴬ (sym (∑ᶠ-scale C₁ (λ i → hp (i +ℕ J))))) (*-mono C₁ (geo J))))

    tail⁺-int : ∀ J → ∫ᴹ {ℛ} p (tail⁺ J) ≤ C₁ * (hp J + hp J)
    tail⁺-int = tail-int d⁺ (λ j x → ≤-+ʳ)

    tail⁻-int : ∀ J → ∫ᴹ {ℛ} p (tail⁻ J) ≤ C₁ * (hp J + hp J)
    tail⁻-int = tail-int d⁻ (λ j x → ≤-trans ≤-+ʳ (≤ᴬ (+-comm _ _)))
