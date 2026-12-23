{-# OPTIONS --safe --without-K #-}

-- Sums of a test over a finite sequence, and their first two moments: Campbell's formulas for [0,∞]-valued tests (plan
-- 08, item 76).  With m = μ(X):
--   * `sumL f = (x₁ … xₙ) ↦ ∑ᵢ f(xᵢ)`, with its values (`sumL-nil`, `sumL-cons`, `sumL-++`, `sumL-mapL`) and `sumL-cong`;
--   * `ExpM-sum₁`, `ExpM-sum₂`, for any s-finite μ (also at m = ∞):
--     ∫ Σf d(ExpM μ) ≈ eᵐ · ∫ f dμ   and   ∫ Σf Σg d(ExpM μ) ≈ eᵐ · (∫ f g dμ + ∫ f dμ · ∫ g dμ);
--   * `PPP-sum₁`, `PPP-sum₂`, for μ of bounded mass: the same without eᵐ, against `PPP μ`.
-- Route: `ExpFirst.layer-cons` gives the recurrence in n of the integrals over `layer μ n`, which `ExpMoments.First` and
-- `Second` solve and sum (`SFiniteSum.∫ᴹ-sum`); the integrals of constants over a layer are `ExpMeasure.layer-rect` at
-- the test 1.  For `PPP`, `NegExp.negExp-expC-nat` cancels eᵐ.
module QBS.Continuous.PoissonSum where

open import Level using (lift; lower)
open import Function.Bundles using (Func; _⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Complete using (copairΣ)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.Exp using (module Exp)
import QBS.Analysis.ExpLower as EL
open import QBS.Analysis.ExpMoments using (module ExpMoments)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.ExpFirst using (module ExpFirst)

module PoissonSum (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-assoc; +-identityˡ; *-cong; *-assoc; *-comm; *-identityˡ;
           *-identityʳ; zeroˡ; distribˡ; distribʳ; setoid; commutativeSemiring)
    renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:*_; _:=_)
  open Series A using (∑ᶠ; ∑ᶠ-cong)
  open Exp A using (natE)
  open EL using (expC)
  open ExpMoments A (EL.qinvC (lemOf lem₁)) (EL.inv-ok (lemOf lem₁)) using (module First; module Second)
  open NegExp (lemOf lem₁) using (negExp; negExp-expC-nat)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteSum (lemOf lem₁) using (∫ᴹ-sum)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open SFiniteStrong (lemOf lem₁) using (fixH)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open FinProd lem₁ using (prodⁿ)
  open Product (lemOf lem₁) using (cmul)
  open ListQ lem₁ using (Pow; ListQ; inj; consH; _++_; nilH; mapL; prodL; prodL-1)
  open ExpMeasure lem₁ using (ExpM; layer; fact⁻¹; layer-∫; layer-rect)
  open PoissonProcess lem₁ using (PPP; PPP-∫)
  open ExpFirst lem₁ using (consInt; consInt-pt; layer-cons)
  open QBS
  open Hom

  sumⁿ : ∀ {X} → Hom S X WQ → ∀ n → Hom S (Pow X n) WQ
  sumⁿ f zero = constW 0#
  sumⁿ f (suc n) = addX (_∘H_ S f (fstQ S)) (_∘H_ S (sumⁿ f n) (sndQ S))

  sumL : ∀ {X} → Hom S X WQ → Hom S (ListQ X) WQ
  sumL {X} f = copairΣ S (λ n → Pow X (lower n)) (λ n → sumⁿ f (lower n))

  ----------------------------------------------------------------------------
  -- the sum of a test over a sequence

  sumL-nil : ∀ {X} (f : Hom S X WQ) u → map (sumL f) ⟨$⟩ (map (nilH {X}) ⟨$⟩ u) ≈ 0#
  sumL-nil f u = refl

  sumL-cons : ∀ {X} (f : Hom S X WQ) x xs →
    map (sumL f) ⟨$⟩ (map consH ⟨$⟩ (x , xs)) ≈ (map f ⟨$⟩ x) + (map (sumL f) ⟨$⟩ xs)
  sumL-cons f x xs = refl

  module _ {X : QBS S} (f : Hom S X WQ) where

    private
      sumL-app : ∀ n (p : ∣ Pow X n ∣) ys →
        map (sumL f) ⟨$⟩ (map _++_ ⟨$⟩ ((lift n , p) , ys)) ≈ (map (sumL f) ⟨$⟩ (lift n , p)) + (map (sumL f) ⟨$⟩ ys)
      sumL-app zero p ys = sym (+-identityˡ _)
      sumL-app (suc n) (x , p) ys = begin
        (map f ⟨$⟩ x) + (map (sumL f) ⟨$⟩ (map _++_ ⟨$⟩ ((lift n , p) , ys)))  ≈⟨ +-cong refl (sumL-app n p ys) ⟩
        (map f ⟨$⟩ x) + ((map (sumL f) ⟨$⟩ (lift n , p)) + (map (sumL f) ⟨$⟩ ys))  ≈⟨ sym (+-assoc _ _ _) ⟩
        ((map f ⟨$⟩ x) + (map (sumL f) ⟨$⟩ (lift n , p))) + (map (sumL f) ⟨$⟩ ys) ∎

    sumL-++ : ∀ xs ys → map (sumL f) ⟨$⟩ (map _++_ ⟨$⟩ (xs , ys)) ≈ (map (sumL f) ⟨$⟩ xs) + (map (sumL f) ⟨$⟩ ys)
    sumL-++ (n , p) ys = sumL-app (lower n) p ys

  sumL-mapL : ∀ {X Y} (h : Hom S X Y) (f : Hom S Y WQ) xs →
    map (sumL f) ⟨$⟩ (map (mapL h) ⟨$⟩ xs) ≈ map (sumL (_∘H_ S f h)) ⟨$⟩ xs
  sumL-mapL {X} {Y} h f (n , p) = go (lower n) p
    where
      go : ∀ n (p : ∣ Pow X n ∣) →
        map (sumL f) ⟨$⟩ (map (mapL h) ⟨$⟩ (lift n , p)) ≈ map (sumL (_∘H_ S f h)) ⟨$⟩ (lift n , p)
      go zero p = refl
      go (suc n) (x , p) = +-cong refl (go n p)

  sumL-cong : ∀ {X} (f g : Hom S X WQ) → (∀ x → map f ⟨$⟩ x ≈ map g ⟨$⟩ x) → ∀ xs → map (sumL f) ⟨$⟩ xs ≈ map (sumL g) ⟨$⟩ xs
  sumL-cong {X} f g e (n , p) = go (lower n) p
    where
      go : ∀ n (p : ∣ Pow X n ∣) → map (sumⁿ f n) ⟨$⟩ p ≈ map (sumⁿ g n) ⟨$⟩ p
      go zero p = refl
      go (suc n) (x , p) = +-cong (e x) (go n p)

  ----------------------------------------------------------------------------
  -- integrals of constants

  private
    ∫-const : ∀ {Z : QBS S} (s : C.Pre (XW Z)) c → ∫ᴹ {Z} s (constW {Z} c) ≈ c * massP {Z} s
    ∫-const {Z} s c = trans
      (∫ᴹ-cong {Z} s {constW {Z} c} {mulH {Z} (constW {Z} c) (constW {Z} 1#)} (λ _ → sym (*-identityʳ c)))
      (cmul s c (constW {Z} 1#))

    ∫-add₄ : ∀ {Z : QBS S} (s : C.Pre (XW Z)) (u v w z : Hom S Z WQ) →
      ∫ᴹ {Z} s (addX u (addX v (addX w z))) ≈ ∫ᴹ {Z} s u + (∫ᴹ {Z} s v + (∫ᴹ {Z} s w + ∫ᴹ {Z} s z))
    ∫-add₄ {Z} s u v w z = begin
      ∫ᴹ {Z} s (addX u (addX v (addX w z)))                    ≈⟨ ∫ᴹ-addX {Z} s _ _ ⟩
      ∫ᴹ {Z} s u + ∫ᴹ {Z} s (addX v (addX w z))                ≈⟨ +-cong refl (∫ᴹ-addX {Z} s _ _) ⟩
      ∫ᴹ {Z} s u + (∫ᴹ {Z} s v + ∫ᴹ {Z} s (addX w z))          ≈⟨ +-cong refl (+-cong refl (∫ᴹ-addX {Z} s _ _)) ⟩
      ∫ᴹ {Z} s u + (∫ᴹ {Z} s v + (∫ᴹ {Z} s w + ∫ᴹ {Z} s z)) ∎

    mass-layer : ∀ {X}(μ : C.Pre (XW X)) n → massP {ListQ X} (layer μ n) ≈ fact⁻¹ n * Exp.pw A (massP {X} μ) n
    mass-layer {X} μ n = trans
      (∫ᴹ-cong {ListQ X} (layer μ n) {constW {ListQ X} 1#} {prodL (constW {X} 1#)} (λ xs → sym (prodL-1 {X} xs)))
      (layer-rect μ (constW {X} 1#) n)

    ∫-layer-zero : ∀ {X} (μ : C.Pre (XW X)) (F : Hom S (ListQ X) WQ) →
      (∀ p → map F ⟨$⟩ (map (inj {X} zero) ⟨$⟩ p) ≈ 0#) → ∫ᴹ {ListQ X} (layer μ zero) F ≈ 0#
    ∫-layer-zero {X} μ F z = begin
      ∫ᴹ {ListQ X} (layer μ zero) F                      ≈⟨ layer-∫ μ zero F ⟩
      fact⁻¹ zero * ∫ᴹ {Pow X zero} s (_∘H_ S F (inj zero))
        ≈⟨ *-cong refl (∫ᴹ-cong {Pow X zero} s {_∘H_ S F (inj zero)} {constW 0#} z) ⟩
      fact⁻¹ zero * ∫ᴹ {Pow X zero} s (constW 0#)        ≈⟨ *-cong refl (trans (∫-const s 0#) (zeroˡ _)) ⟩
      fact⁻¹ zero * 0#                                   ≈⟨ OmegaSemiring.zeroʳ A _ ⟩
      0# ∎
      where s = prodⁿ zero (λ _ → X) (λ _ → μ)

  ----------------------------------------------------------------------------
  -- the first moment: A n = ∫ Σf over the n-th layer

  module _ {X : QBS S} (μ : C.Pre (XW X)) where

    private
      m = massP {X} μ
      t : ℕ → ∣A∣
      t n = fact⁻¹ n * Exp.pw A m n
      ∫X = ∫ᴹ {X} μ
      A₁ : Hom S X WQ → ℕ → ∣A∣
      A₁ f n = ∫ᴹ {ListQ X} (layer μ n) (sumL f)

      A-zero : ∀ f → A₁ f 0 ≈ 0#
      A-zero f = ∫-layer-zero μ (sumL f) (λ _ → refl)

      -- after the first point x, the sum is f x + Σf
      after-sum : ∀ f n x → map (consInt (layer μ n) (sumL f)) ⟨$⟩ x ≈ (map f ⟨$⟩ x) * t n + A₁ f n
      after-sum f n x = begin
        map (consInt (layer μ n) (sumL f)) ⟨$⟩ x       ≈⟨ consInt-pt (layer μ n) (sumL f) x ⟩
        ∫ᴹ {ListQ X} s Fx
          ≈⟨ ∫ᴹ-cong {ListQ X} s {Fx} {addX (constW a) (sumL f)} (λ _ → refl) ⟩
        ∫ᴹ {ListQ X} s (addX (constW a) (sumL f))      ≈⟨ ∫ᴹ-addX {ListQ X} s (constW a) (sumL f) ⟩
        ∫ᴹ {ListQ X} s (constW a) + A₁ f n
          ≈⟨ +-cong (trans (∫-const s a) (*-cong refl (mass-layer μ n))) refl ⟩
        a * t n + A₁ f n ∎
        where
          s = layer μ n
          a = map f ⟨$⟩ x
          Fx = fixH {X} {ListQ X} x (_∘H_ S (sumL f) consH)

      rec₁ : ∀ f n → natE (suc n) * A₁ f (suc n) ≈ ∫X f * t n + m * A₁ f n
      rec₁ f n = begin
        natE (suc n) * A₁ f (suc n)                     ≈⟨ layer-cons μ n (sumL f) ⟩
        ∫X (consInt (layer μ n) (sumL f))
          ≈⟨ ∫ᴹ-cong {X} μ {consInt (layer μ n) (sumL f)} {addX (mulH (constW (t n)) f) (constW (A₁ f n))}
               (λ x → trans (after-sum f n x) (+-cong (*-comm _ _) refl)) ⟩
        ∫X (addX (mulH (constW (t n)) f) (constW (A₁ f n)))   ≈⟨ ∫ᴹ-addX {X} μ _ _ ⟩
        ∫X (mulH (constW (t n)) f) + ∫X (constW (A₁ f n))    ≈⟨ +-cong (cmul μ (t n) f) (∫-const μ (A₁ f n)) ⟩
        t n * ∫X f + A₁ f n * m                         ≈⟨ +-cong (*-comm _ _) (*-comm _ _) ⟩
        ∫X f * t n + m * A₁ f n ∎

      module M₁ (f : Hom S X WQ) = First m (∫X f) (A₁ f) (A-zero f) (rec₁ f)

    ExpM-sum₁ : ∀ f → ∫ᴹ {ListQ X} (ExpM μ) (sumL f) ≈ expC (lemOf lem₁) (massP {X} μ) * ∫ᴹ {X} μ f
    ExpM-sum₁ f = trans (∫ᴹ-sum {ListQ X} (layer μ) (sumL f)) (M₁.a-sum f)

    --------------------------------------------------------------------------
    -- the second moment: B n = ∫ Σf Σg over the n-th layer

    private module Snd (f g : Hom S X WQ) where
      SS : Hom S (ListQ X) WQ
      SS = mulH {ListQ X} (sumL f) (sumL g)

      B : ℕ → ∣A∣
      B n = ∫ᴹ {ListQ X} (layer μ n) SS

      B-zero : B 0 ≈ 0#
      B-zero = ∫-layer-zero μ SS (λ _ → zeroˡ _)

      -- the four terms of the expanded product, over the n-th layer
      four : ∀ c a b n → ∫ᴹ {ListQ X} (layer μ n)
          (addX (constW c) (addX (mulH (constW a) (sumL g)) (addX (mulH (constW b) (sumL f)) SS)))
        ≈ c * t n + (a * A₁ g n + (b * A₁ f n + B n))
      four c a b n = trans (∫-add₄ s (constW c) (mulH (constW a) (sumL g)) (mulH (constW b) (sumL f)) SS)
        (+-cong (trans (∫-const s c) (*-cong refl (mass-layer μ n)))
          (+-cong (cmul s a (sumL g)) (+-cong (cmul s b (sumL f)) refl)))
        where s = layer μ n

      -- ∫ (a + Σf) (b + Σg) over the n-th layer
      expand : ∀ a b n →
        ∫ᴹ {ListQ X} (layer μ n) (mulH (addX (constW a) (sumL f)) (addX (constW b) (sumL g)))
          ≈ (a * b) * t n + (a * A₁ g n + (b * A₁ f n + B n))
      expand a b n = begin
        ∫ᴹ {ListQ X} s (mulH (addX (constW a) (sumL f)) (addX (constW b) (sumL g)))
          ≈⟨ ∫ᴹ-cong {ListQ X} s {mulH (addX (constW a) (sumL f)) (addX (constW b) (sumL g))} {T}
               (λ xs → solve 4 (λ a u b v → (a :+ u) :* (b :+ v) := a :* b :+ (a :* v :+ (b :* u :+ u :* v))) refl
                  a (map (sumL f) ⟨$⟩ xs) b (map (sumL g) ⟨$⟩ xs)) ⟩
        ∫ᴹ {ListQ X} s T                                                ≈⟨ four (a * b) a b n ⟩
        (a * b) * t n + (a * A₁ g n + (b * A₁ f n + B n)) ∎
        where
          s = layer μ n
          T = addX (constW (a * b)) (addX (mulH (constW a) (sumL g)) (addX (mulH (constW b) (sumL f)) SS))

      after : ∀ n x → map (consInt (layer μ n) SS) ⟨$⟩ x
        ≈ t n * ((map f ⟨$⟩ x) * (map g ⟨$⟩ x)) + (A₁ g n * (map f ⟨$⟩ x) + (A₁ f n * (map g ⟨$⟩ x) + B n))
      after n x = begin
        map (consInt (layer μ n) SS) ⟨$⟩ x              ≈⟨ consInt-pt (layer μ n) SS x ⟩
        ∫ᴹ {ListQ X} (layer μ n) Fx
          ≈⟨ ∫ᴹ-cong {ListQ X} (layer μ n) {Fx} {mulH (addX (constW a) (sumL f)) (addX (constW b) (sumL g))} (λ _ → refl) ⟩
        ∫ᴹ {ListQ X} (layer μ n) (mulH (addX (constW a) (sumL f)) (addX (constW b) (sumL g)))
          ≈⟨ expand a b n ⟩
        (a * b) * t n + (a * A₁ g n + (b * A₁ f n + B n))
          ≈⟨ +-cong (*-comm _ _) (+-cong (*-comm _ _) (+-cong (*-comm _ _) refl)) ⟩
        t n * (a * b) + (A₁ g n * a + (A₁ f n * b + B n)) ∎
        where
          a = map f ⟨$⟩ x
          b = map g ⟨$⟩ x
          Fx = fixH {X} {ListQ X} x (_∘H_ S SS consH)

      integrate : ∀ c d e k →
        ∫X (addX (mulH (constW c) (mulH f g)) (addX (mulH (constW d) f) (addX (mulH (constW e) g) (constW k))))
          ≈ c * ∫X (mulH f g) + (d * ∫X f + (e * ∫X g + k * m))
      integrate c d e k = trans (∫-add₄ μ (mulH (constW c) (mulH f g)) (mulH (constW d) f) (mulH (constW e) g) (constW k))
        (+-cong (cmul μ c (mulH f g)) (+-cong (cmul μ d f) (+-cong (cmul μ e g) (∫-const μ k))))

      rec₂ : ∀ n → natE (suc n) * B (suc n)
        ≈ (∫X (mulH f g) * t n + (∫X g * A₁ f n + ∫X f * A₁ g n)) + m * B n
      rec₂ n = begin
        natE (suc n) * B (suc n)                        ≈⟨ layer-cons μ n SS ⟩
        ∫X (consInt (layer μ n) SS)                     ≈⟨ ∫ᴹ-cong {X} μ {consInt (layer μ n) SS} {T} (after n) ⟩
        ∫X T                                            ≈⟨ integrate (t n) (A₁ g n) (A₁ f n) (B n) ⟩
        t n * H + (A₁ g n * F + (A₁ f n * G + B n * m))
          ≈⟨ solve 8 (λ t H c F a G b m → t :* H :+ (c :* F :+ (a :* G :+ b :* m)) := (H :* t :+ (G :* a :+ F :* c)) :+ m :* b)
               refl (t n) H (A₁ g n) F (A₁ f n) G (B n) m ⟩
        (H * t n + (G * A₁ f n + F * A₁ g n)) + m * B n ∎
        where
          F = ∫X f
          G = ∫X g
          H = ∫X (mulH f g)
          T = addX (mulH (constW (t n)) (mulH f g))
                (addX (mulH (constW (A₁ g n)) f) (addX (mulH (constW (A₁ f n)) g) (constW (B n))))

      open Second m (∫X f) (∫X g) (∫X (mulH f g)) (A₁ f) (A₁ g) B (A-zero f) (A-zero g) B-zero (M₁.a-suc f) (M₁.a-suc g) rec₂
        public using (b-sum)

    ExpM-sum₂ : ∀ f g → ∫ᴹ {ListQ X} (ExpM μ) (mulH (sumL f) (sumL g))
      ≈ expC (lemOf lem₁) (massP {X} μ) * (∫ᴹ {X} μ (mulH f g) + ∫ᴹ {X} μ f * ∫ᴹ {X} μ g)
    ExpM-sum₂ f g = trans (∫ᴹ-sum {ListQ X} (layer μ) (Snd.SS f g)) (Snd.b-sum f g)

  ----------------------------------------------------------------------------
  -- against the Poisson process

  private
    PPP-norm : ∀ {X} (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → (F : Hom S (ListQ X) WQ) (z : ∣A∣) →
      ∫ᴹ {ListQ X} (ExpM μ) F ≈ expC (lemOf lem₁) (massP {X} μ) * z → ∫ᴹ {ListQ X} (PPP μ) F ≈ z
    PPP-norm {X} μ N b F z e = begin
      ∫ᴹ {ListQ X} (PPP μ) F                       ≈⟨ PPP-∫ μ F ⟩
      negExp c * ∫ᴹ {ListQ X} (ExpM μ) F           ≈⟨ *-cong refl e ⟩
      negExp c * (expC (lemOf lem₁) c * z)         ≈⟨ sym (*-assoc _ _ _) ⟩
      (negExp c * expC (lemOf lem₁) c) * z         ≈⟨ *-cong (negExp-expC-nat c N b) refl ⟩
      1# * z                                       ≈⟨ *-identityˡ z ⟩
      z ∎
      where c = massP {X} μ

  PPP-sum₁ : ∀ {X} (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → (f : Hom S X WQ) →
    ∫ᴹ {ListQ X} (PPP μ) (sumL f) ≈ ∫ᴹ {X} μ f
  PPP-sum₁ μ N b f = PPP-norm μ N b (sumL f) _ (ExpM-sum₁ μ f)

  PPP-sum₂ : ∀ {X} (μ : C.Pre (XW X)) N → massP {X} μ ⊑ natE N → (f g : Hom S X WQ) →
    ∫ᴹ {ListQ X} (PPP μ) (mulH (sumL f) (sumL g)) ≈ ∫ᴹ {X} μ (mulH f g) + ∫ᴹ {X} μ f * ∫ᴹ {X} μ g
  PPP-sum₂ μ N b f g = PPP-norm μ N b (mulH (sumL f) (sumL g)) _ (ExpM-sum₂ μ f g)
