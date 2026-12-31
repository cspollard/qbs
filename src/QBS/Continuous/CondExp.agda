{-# OPTIONS --safe --without-K #-}

-- Conditional expectation along a map into a retract of Cantor space (`plans/09-bh-weight.md`, item M1).
-- For a retract Y of Cantor space (`BorelRetract`: e.g. WQ, WQⁿ), an s-finite P on X of finite mass, a map T : X ⇒ Y
-- and a weight w : X ⇒ WQ with ∫ w dP < ∞:
--   * `cond-exp`: there is g : Y ⇒ WQ, E[w | T] = g(T), with ∫ w · f(T) dP = ∫ g(T) · f(T) dP for every test f;
--   * `cond-expⁿ`: the case Y = WQⁿ (e.g. a finite family of statistics).
-- Route: with λ the image of (1 + w) · P on Cantor space, the images of P and of w · P are below λ, so they have
-- densities a and b (`RadonNikodym`); g = b / a ∘ code.  a is finite almost everywhere (`AlmostFinite`), and b = 0
-- where a = 0, since P-almost every x has a(T x) ≠ 0.
module QBS.Continuous.CondExp where

open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.Bundles using (Setoid)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
import QBS.Probes as Probes
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.MonoTest using (module MonoTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.Reciprocal using (module Reciprocal)
open import QBS.Continuous.AlmostFinite using (module AlmostFinite)
open import QBS.Continuous.BorelRetract using (module BorelRetract)
open import QBS.Continuous.RadonNikodym using (module RadonNikodym)

module CondExp (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-assoc; *-comm; *-identityˡ;
    *-identityʳ; zeroˡ; zeroʳ; *-mono; ≤-refl; ≤-trans; ≤-antisym; ≤-+ʳ; 0-least; +-comm)
    renaming (≤-reflexive to ≤ᴬ; Carrier to ∣A∣)
  open Bounded A using (Bnd; finite)
  open import QBS.Analysis.Signed using (SubSemiring)
  open SubSemiring finite using (Is-+)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-map; mapM; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH; reweightPre; ∫ᴹ-reweight)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open MonoTest lem₁ using (antiH)
  open Product (lemOf lem₁) using (cmul)
  open Reciprocal lem₁ using (recipH; recip-mul)
  open AlmostFinite lem₁ using (finW; finW-fin; finW-inf; ∫-ae-zero; ∫-ae-fin)
  open FinProd lem₁ using (ΠQ)
  open BorelRetract lem₁ using (Retract; retract-WQ; retract-Π)
  open RadonNikodym lem₁ using (radon-nikodym)
  open QBS
  open Hom

  private
    ℛ = Probes.ℛQ S

    -- the indicator of 0, a decreasing function
    zeroF : ∀ (a : ∣A∣) → (a ≈ 0#) ⊎ (a ≈ 0# → ⊥) → ∣A∣
    zeroF a (inj₁ _) = 1#
    zeroF a (inj₂ _) = 0#

    zeroG : ∣A∣ → ∣A∣
    zeroG a = zeroF a (lem₁ (a ≈ 0#))

    zeroF-anti : ∀ {a b} (d : (a ≈ 0#) ⊎ (a ≈ 0# → ⊥)) (e : (b ≈ 0#) ⊎ (b ≈ 0# → ⊥)) → a ≤ b → zeroF b e ≤ zeroF a d
    zeroF-anti (inj₁ _) (inj₁ _) le = ≤-refl
    zeroF-anti (inj₂ na) (inj₁ zb) le = ⊥-elim (na (≤-antisym (≤-trans le (≤ᴬ zb)) 0-least))
    zeroF-anti _ (inj₂ _) le = 0-least

    zeroG-anti : ∀ {a b} → a ≤ b → zeroG b ≤ zeroG a
    zeroG-anti {a} {b} = zeroF-anti (lem₁ (a ≈ 0#)) (lem₁ (b ≈ 0#))

    zeroW : Hom S WQ WQ
    zeroW = antiH zeroG (λ e → ≤-antisym (zeroG-anti (≤ᴬ (sym e))) (zeroG-anti (≤ᴬ e))) zeroG-anti

    mul-zeroG : ∀ a → a * zeroG a ≈ 0#
    mul-zeroG a = go (lem₁ (a ≈ 0#))
      where
        go : (d : (a ≈ 0#) ⊎ (a ≈ 0# → ⊥)) → a * zeroF a d ≈ 0#
        go (inj₁ z) = trans (*-cong z refl) (zeroˡ _)
        go (inj₂ _) = zeroʳ _

    zeroG-0 : ∀ a → a ≈ 0# → zeroG a ≈ 1#
    zeroG-0 a z = go (lem₁ (a ≈ 0#))
      where
        go : (d : (a ≈ 0#) ⊎ (a ≈ 0# → ⊥)) → zeroF a d ≈ 1#
        go (inj₁ _) = refl
        go (inj₂ nz) = ⊥-elim (nz z)

    -- the pointwise identity b F = a ((b / a) F), where a is finite and b = 0 if a = 0
    quot : ∀ a b F → Bnd a → b * zeroG a ≈ 0# → b * F ≈ a * ((b * recC a) * F)
    quot a b F fa bz = go (lem₁ (a ≈ 0#))
      where
        go : (a ≈ 0#) ⊎ (a ≈ 0# → ⊥) → b * F ≈ a * ((b * recC a) * F)
        go (inj₁ z) = trans (*-cong b0 refl) (trans (zeroˡ _) (sym (trans (*-cong z refl) (zeroˡ _))))
          where b0 = trans (sym (*-identityʳ b)) (trans (*-cong refl (sym (zeroG-0 a z))) bz)
        go (inj₂ nz) = sym (trans (*-cong refl (trans (*-cong (*-comm _ _) refl) (*-assoc _ _ _)))
          (trans (sym (*-assoc _ _ _)) (trans (*-cong (recip-mul a nz fa) refl) (*-identityˡ _))))

    fin-quot : ∀ a b F → b * zeroG a ≈ 0# → (map finW ⟨$⟩ a) * (b * F) ≈ (map finW ⟨$⟩ a) * (a * ((b * recC a) * F))
    fin-quot a b F bz = go (lem₁ (Bnd a))
      where
        go : Bnd a ⊎ (Bnd a → ⊥) → (map finW ⟨$⟩ a) * (b * F) ≈ (map finW ⟨$⟩ a) * (a * ((b * recC a) * F))
        go (inj₁ fa) = *-cong refl (quot a b F fa bz)
        go (inj₂ na) = trans (trans (*-cong (finW-inf a na) refl) (zeroˡ _))
          (sym (trans (*-cong (finW-inf a na) refl) (zeroˡ _)))

  module _ {X Y : QBS S} (rY : Retract Y) (P : C.Pre (XW X)) (fin : Bnd (∫ᴹ {X} P (constW {X} 1#)))
    (T : Hom S X Y) (w : Hom S X WQ) (wfin : Bnd (∫ᴹ {X} P w)) where

    private
      code = proj₁ rY
      decode = proj₁ (proj₂ rY)
      h₀ : Hom S X ℛ
      h₀ = _∘H_ S code T
      one : Hom S X WQ
      one = constW {X} 1#
      w₁ : Hom S X WQ
      w₁ = addX one w

      lam μ ν : C.Pre (XW ℛ)
      lam = mapM {X} {ℛ} h₀ (reweightPre {X} w₁ P)
      μ = mapM {X} {ℛ} h₀ P
      ν = mapM {X} {ℛ} h₀ (reweightPre {X} w P)

      ∫μ : ∀ F → ∫ᴹ {ℛ} μ F ≈ ∫ᴹ {X} P (_∘H_ S F h₀)
      ∫μ F = ∫ᴹ-map {X} {ℛ} h₀ P F

      ∫ν : ∀ F → ∫ᴹ {ℛ} ν F ≈ ∫ᴹ {X} P (mulH {X} w (_∘H_ S F h₀))
      ∫ν F = trans (∫ᴹ-map {X} {ℛ} h₀ (reweightPre {X} w P) F) (∫ᴹ-reweight {X} w P (_∘H_ S F h₀))

      ∫lam : ∀ F → ∫ᴹ {ℛ} lam F ≈ ∫ᴹ {X} P (mulH {X} w₁ (_∘H_ S F h₀))
      ∫lam F = trans (∫ᴹ-map {X} {ℛ} h₀ (reweightPre {X} w₁ P) F) (∫ᴹ-reweight {X} w₁ P (_∘H_ S F h₀))

      -- multiplying by a factor below 1 + w
      below : ∀ (v : Hom S X WQ) (F : Hom S ℛ WQ) → (∀ x → map v ⟨$⟩ x ≤ map w₁ ⟨$⟩ x) →
        ∫ᴹ {X} P (mulH {X} v (_∘H_ S F h₀)) ≤ ∫ᴹ {ℛ} lam F
      below v F le = ≤-trans (∫ᴹ-monoX P {mulH {X} v (_∘H_ S F h₀)} {mulH {X} w₁ (_∘H_ S F h₀)}
        (λ x → ≤-trans (≤ᴬ (*-comm _ _)) (≤-trans (*-mono _ (le x)) (≤ᴬ (*-comm _ _))))) (≤ᴬ (sym (∫lam F)))

      μ≤ : ∀ F → ∫ᴹ {ℛ} μ F ≤ ∫ᴹ {ℛ} lam F
      μ≤ F = ≤-trans (≤ᴬ (trans (∫μ F) (∫ᴹ-cong {X} P {_∘H_ S F h₀} {mulH {X} one (_∘H_ S F h₀)}
        (λ x → sym (*-identityˡ _))))) (below one F (λ x → ≤-+ʳ))

      ν≤ : ∀ F → ∫ᴹ {ℛ} ν F ≤ ∫ᴹ {ℛ} lam F
      ν≤ F = ≤-trans (≤ᴬ (∫ν F)) (below w F (λ x → ≤-trans ≤-+ʳ (≤ᴬ (+-comm _ _))))

      lam-fin : Bnd (∫ᴹ {ℛ} lam (constW {ℛ} 1#))
      lam-fin = bnd≈ (trans (∫lam (constW {ℛ} 1#)) (trans (∫ᴹ-cong {X} P {mulH {X} w₁ one} {w₁} (λ x → *-identityʳ _))
        (∫ᴹ-addX {X} P one w))) (Is-+ {_} {_} fin wfin)
        where
          bnd≈ : ∀ {a b} → a ≈ b → Bnd b → Bnd a
          bnd≈ e (n , h) = n , ≤-trans (≤ᴬ e) h

      da = radon-nikodym lam μ lam-fin μ≤
      db = radon-nikodym lam ν lam-fin ν≤
      a b : Hom S ℛ WQ
      a = proj₁ da
      b = proj₁ db

      q : Hom S ℛ WQ
      q = mulH {ℛ} b (_∘H_ S recipH a)

      a-fin : Bnd (∫ᴹ {ℛ} lam a)
      a-fin = proj₁ fin , ≤-trans (≤ᴬ (trans (∫ᴹ-cong {ℛ} lam {a} {mulH {ℛ} a (constW {ℛ} 1#)} (λ y → sym (*-identityʳ _)))
        (trans (sym (proj₂ da (constW {ℛ} 1#))) (∫μ (constW {ℛ} 1#))))) (proj₂ fin)

      -- b vanishes where a does
      N : Hom S ℛ WQ
      N = _∘H_ S zeroW a

      0X : Hom S X WQ
      0X = constW {X} 0#

      μN : ∫ᴹ {X} P (_∘H_ S N h₀) ≈ 0#
      μN = trans (sym (∫μ N)) (trans (proj₂ da N) (trans (∫ᴹ-cong {ℛ} lam {mulH {ℛ} a N} {mulH {ℛ} (constW {ℛ} 0#) a}
        (λ y → trans (mul-zeroG _) (sym (zeroˡ _)))) (trans (cmul lam 0# a) (zeroˡ _))))

      νN : ∫ᴹ {ℛ} lam (mulH {ℛ} b N) ≈ 0#
      νN = trans (sym (proj₂ db N)) (trans (∫ν N) (trans (∫-ae-zero P (_∘H_ S N h₀) (mulH {X} w (_∘H_ S N h₀))
        (mulH {X} 0X w) μN (λ x z → trans (*-cong refl z) (trans (zeroʳ _) (sym (zeroˡ _)))))
        (trans (cmul P 0# w) (zeroˡ _))))

      swap-density : ∀ F → ∫ᴹ {ℛ} lam (mulH {ℛ} b F) ≈ ∫ᴹ {ℛ} lam (mulH {ℛ} a (mulH {ℛ} q F))
      swap-density F = trans (cut l) (trans (∫-ae-zero lam (mulH {ℛ} b N) (mulH {ℛ} fa l) (mulH {ℛ} fa r) νN
        (λ y z → fin-quot (map a ⟨$⟩ y) (map b ⟨$⟩ y) (map F ⟨$⟩ y) z)) (sym (cut r)))
        where
          l = mulH {ℛ} b F
          r = mulH {ℛ} a (mulH {ℛ} q F)
          fa = _∘H_ S finW a
          cut : ∀ h → ∫ᴹ {ℛ} lam h ≈ ∫ᴹ {ℛ} lam (mulH {ℛ} fa h)
          cut h = ∫-ae-fin lam a h (mulH {ℛ} fa h) a-fin
            (λ y f → sym (trans (*-cong (finW-fin (map a ⟨$⟩ y) f) refl) (*-identityˡ _)))

    g : Hom S Y WQ
    g = _∘H_ S q code

    cond-exp-eq : ∀ (f : Hom S Y WQ) →
      ∫ᴹ {X} P (mulH {X} w (_∘H_ S f T)) ≈ ∫ᴹ {X} P (mulH {X} (_∘H_ S g T) (_∘H_ S f T))
    cond-exp-eq f = trans (∫ᴹ-cong {X} P {mulH {X} w (_∘H_ S f T)} {mulH {X} w (_∘H_ S F h₀)} (λ x → *-cong refl (fac x)))
      (trans (sym (∫ν F)) (trans (proj₂ db F) (trans (swap-density F) (trans (sym (proj₂ da (mulH {ℛ} q F)))
        (trans (∫μ (mulH {ℛ} q F)) (∫ᴹ-cong {X} P {_∘H_ S (mulH {ℛ} q F) h₀} {mulH {X} (_∘H_ S g T) (_∘H_ S f T)}
          (λ x → *-cong refl (sym (fac x)))))))))
      where
        F : Hom S ℛ WQ
        F = _∘H_ S f decode
        fac : ∀ x → map f ⟨$⟩ (map T ⟨$⟩ x) ≈ map F ⟨$⟩ (map h₀ ⟨$⟩ x)
        fac x = Func.cong (map f) (Setoid.sym (Carrier Y) (proj₂ (proj₂ rY) (map T ⟨$⟩ x)))

  -- E[w | T] = g(T):  E[w · f(T)] = E[g(T) · f(T)] for every test f
  cond-exp : ∀ {X Y : QBS S} → Retract Y → (P : C.Pre (XW X)) → Bnd (∫ᴹ {X} P (constW {X} 1#)) →
    (T : Hom S X Y) (w : Hom S X WQ) → Bnd (∫ᴹ {X} P w) →
    Σ (Hom S Y WQ) (λ g → ∀ (f : Hom S Y WQ) →
      ∫ᴹ {X} P (mulH {X} w (_∘H_ S f T)) ≈ ∫ᴹ {X} P (mulH {X} (_∘H_ S g T) (_∘H_ S f T)))
  cond-exp rY P fin T w wfin = g rY P fin T w wfin , cond-exp-eq rY P fin T w wfin

  cond-expⁿ : ∀ {X : QBS S} n (P : C.Pre (XW X)) → Bnd (∫ᴹ {X} P (constW {X} 1#)) →
    (T : Hom S X (ΠQ n (λ _ → WQ))) (w : Hom S X WQ) → Bnd (∫ᴹ {X} P w) →
    Σ (Hom S (ΠQ n (λ _ → WQ)) WQ) (λ g → ∀ (f : Hom S (ΠQ n (λ _ → WQ)) WQ) →
      ∫ᴹ {X} P (mulH {X} w (_∘H_ S f T)) ≈ ∫ᴹ {X} P (mulH {X} (_∘H_ S g T) (_∘H_ S f T)))
  cond-expⁿ n = cond-exp (retract-Π n (λ _ → WQ) (λ _ → retract-WQ))
