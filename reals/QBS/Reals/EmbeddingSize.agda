{-# OPTIONS --safe --without-K #-}

-- cosh²(e) ≤ e^{e²} for a signed value e (plan 07, item 86), and the bounds of items 83–85 with it:
--   * `expS`, `isNaturalExp`: e^{s}, as a signed value, is a natural exponential of `agda-reals` on `Sg`;
--   * `cosh-square : CoshSquare`;
--   * `quadratic-KL-sq`: |f − g| ≤ e gives KL ≤ e² for the two posteriors;
--   * `separated-posterior-sq`: the head of a separated approximation is within KL ≤ (Nε)²;
--   * `cover-sufficient-sq`: equal pools of a cover give posteriors within KL ≤ (2Nε)².
-- The constants are twice those of Hoeffding's lemma.
-- Route: the natural exponential is built by `mkIsNaturalExp` from `expW-cong`, `expW-+` and `1+≤expW`; then
-- `Data.Real.Abstract.Exp.Cosh.cosh-square` at `SignedInstance`, read back in [0, ∞].
-- This module is outside `src/`, so that `qbs` itself does not need `agda-reals`.
module QBS.Reals.EmbeddingSize where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedLimitsAlg using (module SignedLimitsAlg)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpWeightLower using (module ExpWeightLower)
open import QBS.Continuous.ExpSieveQuad using (module ExpSieveQuad)
open import QBS.Inference.EmbeddingSize using (module EmbeddingSize)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)
open import QBS.Reals.SignedInstance using (module SignedInstance)

open import Data.Real.Abstract.Exp.Natural using (IsNaturalExp; mkIsNaturalExp)
import Data.Real.Abstract.Exp.Cosh as Cosh

module EmbeddingSizeReals (lem₁ : LEM₁) where
  private
    A = Lebesgue.A (lemOf lem₁)
  open EmbeddingSizeStatements lem₁
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-identityʳ; ≤-reflexive;
    ≤-trans; commutativeSemiring)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open Bounded A using (Sg; _≃_; _+S_; _*S_; -S_; 1S; finite; mk≃)
  open Sg
  open SubSemiring finite using (Is-0)
  open SignedOrder A using (_≤S_; mk≤S)
  open SignedOrderTotal lem₁ using (≤S-stable)
  open SignedLimitsAlg lem₁ using (cancel-le)
  open ExpWeight lem₁ using (expW; expW-+; expW-cong; expW-fin)
  open ExpWeightLower lem₁ using (posS; 1+≤expW)
  open SignedInstance lem₁ using (isOrderedHeytingField; isArchimedean)

  ----------------------------------------------------------------------------
  -- the exponential on signed values

  expS : Sg → Sg
  expS s = posS (expW s) (expW-fin s)

  private
    expS-cong : ∀ {s t} → s ≃ t → expS s ≃ expS t
    expS-cong {s} {t} e = mk≃ 0# Is-0 (+-cong (+-cong (expW-cong {s} {t} e) refl) refl)

    expS-+ : ∀ s t → expS (s +S t) ≃ expS s *S expS t
    expS-+ s t = mk≃ 0# Is-0 (trans (+-cong (+-cong (expW-+ s t) refl) refl)
      (solve 2 (λ a b → a :* b :+ (a :* con 0 :+ con 0 :* b) :+ con 0 := a :* b :+ con 0 :* con 0 :+ con 0 :+ con 0)
        refl (expW s) (expW t)))

  isNaturalExp : IsNaturalExp isOrderedHeytingField expS
  isNaturalExp = mkIsNaturalExp (λ {s} {t} → expS-cong {s} {t}) expS-+ (λ x lt → lt (1+≤expW x))

  ----------------------------------------------------------------------------
  -- back to [0, ∞]

  private
    -- the signed value s is a
    Is : Sg → Cut → Set₁
    Is s a = (pos s ≈ a) × (neg s ≈ 0#)

    is-+ : ∀ {s t a b} → Is s a → Is t b → Is (s +S t) (a + b)
    is-+ (p , n) (q , m) = +-cong p q , trans (+-cong n m) (+-identityʳ 0#)

    is-* : ∀ {s t a b} → Is s a → Is t b → Is (s *S t) (a * b)
    is-* {s} {t} {a} {b} (p , n) (q , m) =
      trans (+-cong (*-cong p q) (*-cong n m)) (solve 2 (λ a b → a :* b :+ con 0 :* con 0 := a :* b) refl a b) ,
      trans (+-cong (*-cong p m) (*-cong n q)) (solve 2 (λ a b → a :* con 0 :+ con 0 :* b := con 0) refl a b)

    is-≤ : ∀ {s t a b} → Is s a → Is t b → s ≤S t → a ≤ b
    is-≤ {s} {t} {a} {b} (p , n) (q , m) (mk≤S k bk le) = cancel-le {k} {a} {b} bk
      (≤-trans (≤-reflexive (sym (trans (+-cong (trans (+-cong p m) (+-identityʳ a)) refl)
        (OmegaSemiring.+-comm A a k))))
      (≤-trans le (≤-reflexive (trans (+-cong (trans (+-cong q n) (+-identityʳ b)) refl)
        (OmegaSemiring.+-comm A b k)))))

    is-1 : Is 1S 1#
    is-1 = refl , refl

    is-exp : ∀ s → Is (expS s) (expW s)
    is-exp s = refl , refl

  cosh-square : CoshSquare
  cosh-square e = is-≤ {cosh *S cosh} {(two *S two) *S expS (e *S e)} {m * m} {((1# + 1#) * (1# + 1#)) * expW (e *S e)}
    (is-* {cosh} {cosh} {m} {m} sum sum)
    (is-* {two *S two} {expS (e *S e)} {(1# + 1#) * (1# + 1#)} {expW (e *S e)}
      (is-* {two} {two} {1# + 1#} {1# + 1#} is-two is-two) (is-exp (e *S e)))
    (≤S-stable (Cosh.cosh-square isNaturalExp isArchimedean e))
    where
      cosh two : Sg
      cosh = expS e +S expS (-S e)
      two = 1S +S 1S
      m : Cut
      m = expW e + expW (-S e)
      sum : Is cosh m
      sum = is-+ {expS e} {expS (-S e)} {expW e} {expW (-S e)} (is-exp e) (is-exp (-S e))
      is-two : Is two (1# + 1#)
      is-two = is-+ {1S} {1S} {1#} {1#} is-1 is-1

  ----------------------------------------------------------------------------
  -- the bounds of items 83–85

  open SFinite (lemOf lem₁) using (module C; XW)
  open C using (Pre)
  open SignedTest lem₁ using (SgT; FinT; FinTs)
  open SignedLog lem₁ using (PosQ)
  open SgLinAlg (Bounded.signedRing A) using (_≈V_)
  open ExpFamAlg (Bounded.signedRing A) using (sumV; scaleA)
  open ExpSieveQuad lem₁ using (quadratic-KL)
  open EmbeddingSize lem₁ using (separated-posterior; cover-sufficient)
  open QBS

  quadratic-KL-sq : ∀ {X : QBS S} (h : Pre (XW X)) (f g : SgT X) (ff : FinT f) (fg : FinT g) e →
    Within f g ff fg e → PosQ (mass h f) → BndQ (mass h f) → KLWithin h f g (e *S e)
  quadratic-KL-sq h f g ff fg e = quadratic-KL h f g ff fg e (e *S e) (cosh-square e)

  module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

    module _ {k : ℕ} (w : Fin k → SgT Θ) (a : SgT Θ) (fw : FinTs w) (fa : FinT a) where

      separated-posterior-sq : ∀ T b ε → Separated s fin w a fw fa T b ε → ∀ {N} (xs : Fin N → D) g fg →
        IsHead s fin w a fw fa N (sumV (λ i → T (xs i))) g fg → ∀ (μ : Pre (XW Θ)) →
        PosQ (mass μ (loglik s fin xs)) → BndQ (mass μ (loglik s fin xs)) →
        KLWithin μ (loglik s fin xs) g (scaleA N ε *S scaleA N ε)
      separated-posterior-sq T b ε sep {N} =
        separated-posterior s fin w a fw fa T b ε sep {N} (scaleA N ε *S scaleA N ε) (cosh-square (scaleA N ε))

    module _ {k : ℕ} (pt : Fin k → ∣ Θ ∣) (ε : Sg) where

      cover-sufficient-sq : Covers s fin pt ε → ∀ {N} (xs ys : Fin N → D) →
        sumV (λ i → atPoints s fin pt ε (xs i)) ≈V sumV (λ i → atPoints s fin pt ε (ys i)) →
        ∀ (μ : Pre (XW Θ)) → PosQ (mass μ (loglik s fin xs)) → BndQ (mass μ (loglik s fin xs)) →
        let e = scaleA N ε +S scaleA N ε in KLWithin μ (loglik s fin xs) (loglik s fin ys) (e *S e)
      cover-sufficient-sq cov {N} =
        let e = scaleA N ε +S scaleA N ε in cover-sufficient s fin pt ε cov {N} (e *S e) (cosh-square e)
