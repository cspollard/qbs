{-# OPTIONS --safe --without-K #-}

-- Campbell's formulas for a Poisson process: the mean and covariance of Σᵢ f(xᵢ) for signed tests (plan 08, item 77).
-- For an s-finite μ on X of bounded mass (`massP μ ⊑ natE N`), under `PPPᵖ μ N b`:
--   * `sumT f`, the signed sum over a sequence; `sumT-Int` (integrable if f is), `Int-of-sq` (bounded mass: f is
--     integrable if f² is) and `sumT-Int₂` (square-integrable if f is);
--   * `campbell₁`: E Σf ≃ ∫ f dμ;  `campbell₂`: Cov (Σf) (Σg) ≃ ∫ f g dμ;  `campbell-var`: Var (Σf) ≃ ∫ f² dμ;
--   * compound Poisson, X = RQ × Y and points (w , y) with w of either sign: for `wT h (w , y) = w · h(y)` and
--     `sqW h k (w , y) = w² · h(y) k(y)`, `compound-mean` (E Σ wh ≃ ∫ wh dμ) and `compound-cov`
--     (Cov (Σ wh) (Σ wk) ≃ ∫ w² h k dμ), when w² h² and w² k² are integrable.
-- Route: by parts from `PoissonSum.PPP-sum₁`/`PPP-sum₂`; `Int-of-sq` dominates f⁺ and f⁻ by (f²)⁺ + 1
-- (`RandomVectorAlg.sq-le`); the signed bookkeeping is `CampbellAlg.cov-sg`, and w h · w k = w² · h k is
-- `CampbellAlg.wt-pos`/`wt-neg`.
module QBS.Continuous.Campbell where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (_,_; proj₁; proj₂)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Category
open import QBS.Limits using (_×Q_; fstQ; sndQ)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.LowerReals using (_⊑_)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.RealLine using (module RealLine)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedVar using (module SignedVar)
open import QBS.Continuous.SignedCov using (module SignedCov)
open import QBS.Continuous.RandomVectorAlg using (module RandomVectorAlg)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.PoissonSum using (module PoissonSum)
open import QBS.Continuous.CampbellAlg using (module CampbellAlg)

module Campbell (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open OmegaSemiring A
    using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-comm; +-identityˡ; ≤-trans; ≤-reflexive; ≤-+ʳ;
           *-cong; setoid; commutativeSemiring)
    renaming (Carrier to ∣A∣)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:=_)
  open Exp A using (natE)
  open Bounded A using (Bnd; nat; Sgˢ; _≃_; mk≃; ≃-trans; ≃-sym; finite)
  open SubSemiring finite using (Is-+; Is-*; Is-0)
  open Weights (lemOf lem₁) using (WQ; constW)
  open SFinite (lemOf lem₁) using (XW; ∫ᴹ; ∫ᴹ-cong; module C)
  open SFiniteReweight (lemOf lem₁) using (mulH)
  open SFiniteIncl (lemOf lem₁) using (ιPre)
  open SFiniteNorm (lemOf lem₁) using (massP)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open SupTest (lemOf lem₁) using (∫ᴹ-monoX)
  open RealLine lem₁ using (RQ)
  open SignedTest lem₁ using (SgT; posT; negT; at⁺; at⁻; _≐_; _*T_; _∘T_; idT; sqT)
  open SignedExpect lem₁ using (Int; Ex; Ex-irr; bnd≈; bnd≤)
  open SignedVar lem₁ using (Int₂; Var)
  open SignedCov lem₁ using (Cov; Cov-Var; Int-fg)
  open ListQ lem₁ using (ListQ)
  open PoissonProcess lem₁ using (PPP; PPPᵖ; ∫-PPPᵖ)
  open PoissonSum lem₁ using (sumL; PPP-sum₁; PPP-sum₂)
  open CampbellAlg A using (le-sq+1; cov-sg; wt-pos; wt-neg)
  open QBS
  open Hom

  sumT : ∀ {X : QBS S} → SgT X → SgT (ListQ X)
  sumT f = sumL (posT f) , sumL (negT f)

  private
    natE≈nat : ∀ n → natE n ≈ nat n
    natE≈nat zero = refl
    natE≈nat (suc n) = trans (+-cong (natE≈nat n) refl) (+-comm _ _)

  module _ {X : QBS S} (μ : C.Pre (XW X)) (N : ℕ) (b : massP {X} μ ⊑ natE N) where

    P : C.Pre (ListQ X)
    P = PPPᵖ μ N b

    private
      E = ιPre {ListQ X} P
      ∫E = ∫ᴹ {ListQ X} E
      ∫X = ∫ᴹ {X} μ

      mass-fin : Bnd (∫X (constW 1#))
      mass-fin = N , ≤-trans b (≤-reflexive (natE≈nat N))

    ∫-sum : ∀ u → ∫E (sumL u) ≈ ∫X u
    ∫-sum u = trans (∫-PPPᵖ μ N b (sumL u)) (PPP-sum₁ μ N b u)

    ∫-sum² : ∀ u v → ∫E (mulH (sumL u) (sumL v)) ≈ ∫X (mulH u v) + ∫X u * ∫X v
    ∫-sum² u v = trans (∫-PPPᵖ μ N b (mulH (sumL u) (sumL v))) (PPP-sum₂ μ N b u v)

    ----------------------------------------------------------------------------
    -- integrability

    sumT-Int : ∀ f → Int μ f → Int E (sumT f)
    sumT-Int f (i⁺ , i⁻) = bnd≈ {ListQ X} (∫-sum (posT f)) i⁺ , bnd≈ {ListQ X} (∫-sum (negT f)) i⁻

    private
      -- u ≤ u² + 1 bounds ∫ u when u² ≤ (f²)⁺
      sq-fin : ∀ (f : SgT X) u → (∀ x → (map u ⟨$⟩ x) * (map u ⟨$⟩ x) ≤ at⁺ (f *T f) x) →
        Int μ (f *T f) → Bnd (∫X u)
      sq-fin f u le (i , _) = bnd≤ {X} (∫ᴹ-monoX μ {u} {D} dom)
        (bnd≈ {X} (∫ᴹ-addX {X} μ (posT (f *T f)) (constW 1#)) (Is-+ i mass-fin))
        where
          D = addX (posT (f *T f)) (constW 1#)
          dom : ∀ x → map u ⟨$⟩ x ≤ map D ⟨$⟩ x
          dom x = le-sq+1 (RandomVectorAlg.sq-le lem₁ (map u ⟨$⟩ x) 1#) (le x)

    Int-of-sq : ∀ f → Int μ (f *T f) → Int μ f
    Int-of-sq f j =
      sq-fin f (posT f) (λ x → ≤-+ʳ) j ,
      sq-fin f (negT f) (λ x → ≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _))) j

    private
      regroup : ∀ a b c d → (a + b) + (c + d) ≈ (a + c) + (b + d)
      regroup = solve 4 (λ a b c d → (a :+ b) :+ (c :+ d) := (a :+ c) :+ (b :+ d)) refl

      -- the two parts of E[ΣfΣg]
      prod-parts : ∀ (u v u′ v′ : Hom S X WQ) →
        ∫E (addX (mulH (sumL u) (sumL v)) (mulH (sumL u′) (sumL v′)))
          ≈ ∫X (addX (mulH u v) (mulH u′ v′)) + (∫X u * ∫X v + ∫X u′ * ∫X v′)
      prod-parts u v u′ v′ = begin
        ∫E (addX (mulH (sumL u) (sumL v)) (mulH (sumL u′) (sumL v′)))   ≈⟨ ∫ᴹ-addX {ListQ X} E _ _ ⟩
        ∫E (mulH (sumL u) (sumL v)) + ∫E (mulH (sumL u′) (sumL v′))     ≈⟨ +-cong (∫-sum² u v) (∫-sum² u′ v′) ⟩
        (∫X (mulH u v) + ∫X u * ∫X v) + (∫X (mulH u′ v′) + ∫X u′ * ∫X v′)  ≈⟨ regroup _ _ _ _ ⟩
        (∫X (mulH u v) + ∫X (mulH u′ v′)) + (∫X u * ∫X v + ∫X u′ * ∫X v′)
          ≈⟨ +-cong (sym (∫ᴹ-addX {X} μ _ _)) refl ⟩
        ∫X (addX (mulH u v) (mulH u′ v′)) + (∫X u * ∫X v + ∫X u′ * ∫X v′) ∎
        where open SetoidReasoning setoid

    Int-prod : ∀ f g → Int μ f → Int μ g → Int μ (f *T g) → Int E (sumT f *T sumT g)
    Int-prod f g (i⁺ , i⁻) (j⁺ , j⁻) (k⁺ , k⁻) =
      bnd≈ {ListQ X} (prod-parts (posT f) (posT g) (negT f) (negT g)) (Is-+ k⁺ (Is-+ (Is-* i⁺ j⁺) (Is-* i⁻ j⁻))) ,
      bnd≈ {ListQ X} (prod-parts (posT f) (negT g) (negT f) (posT g)) (Is-+ k⁻ (Is-+ (Is-* i⁺ j⁻) (Is-* i⁻ j⁺)))

    sumT-Int₂ : ∀ f → Int μ (f *T f) → Int₂ P (sumT f)
    sumT-Int₂ f j = sumT-Int f (Int-of-sq f j) , Int-prod f f (Int-of-sq f j) (Int-of-sq f j) j

    ----------------------------------------------------------------------------
    -- Campbell's formulas

    campbell₁ : ∀ f (i : Int μ f) → Ex E (sumT f) (sumT-Int f i) ≃ Ex μ f i
    campbell₁ f i = mk≃ 0# Is-0 (+-cong (+-cong (∫-sum (posT f)) (sym (∫-sum (negT f)))) refl)

    Int-μfg : ∀ f g → Int μ (f *T f) → Int μ (g *T g) → Int μ (f *T g)
    Int-μfg f g = RandomVectorAlg.Int-mul lem₁ {X} μ f g

    campbell₂ : ∀ f g (j : Int μ (f *T f)) (k : Int μ (g *T g)) →
      Cov P (sumT f) (sumT g) (sumT-Int₂ f j) (sumT-Int₂ g k) ≃ Ex μ (f *T g) (Int-μfg f g j k)
    campbell₂ f g j k = cov-sg
      (Ex E (sumT f *T sumT g) (Int-fg P (sumT f) (sumT g) (sumT-Int₂ f j) (sumT-Int₂ g k)))
      (Ex E (sumT f) (sumT-Int f i)) (Ex E (sumT g) (sumT-Int g i′)) (Ex μ (f *T g) l)
      (prod-parts (posT f) (posT g) (negT f) (negT g)) (prod-parts (posT f) (negT g) (negT f) (posT g))
      (+-cong (*-cong (∫-sum (posT f)) (∫-sum (negT g))) (*-cong (∫-sum (negT f)) (∫-sum (posT g))))
      (+-cong (*-cong (∫-sum (posT f)) (∫-sum (posT g))) (*-cong (∫-sum (negT f)) (∫-sum (negT g))))
      where
        i = Int-of-sq f j
        i′ = Int-of-sq g k
        l = Int-μfg f g j k

    campbell-var : ∀ f (j : Int μ (f *T f)) → Var P (sumT f) (sumT-Int₂ f j) ≃ Ex μ (f *T f) j
    campbell-var f j = begin
      Var P (sumT f) i                        ≈⟨ ≃-sym (Cov-Var P (sumT f) i i i) ⟩
      Cov P (sumT f) (sumT f) i i             ≈⟨ campbell₂ f f j j ⟩
      Ex μ (f *T f) (Int-μfg f f j j)         ≈⟨ Ex-irr μ (f *T f) (Int-μfg f f j j) j ⟩
      Ex μ (f *T f) j ∎
      where
        i = sumT-Int₂ f j
        open SetoidReasoning Sgˢ

  ----------------------------------------------------------------------------
  -- compound Poisson: points (w , y), the statistic w · h(y)

  module _ {Y : QBS S} where

    private
      W = _×Q_ S RQ Y

    wT : SgT Y → SgT W
    wT h = (idT ∘T fstQ S) *T (h ∘T sndQ S)

    sqW : SgT Y → SgT Y → SgT W
    sqW h k = (sqT ∘T fstQ S) *T ((h *T k) ∘T sndQ S)

    wT-pos : ∀ (h k : SgT Y) p → at⁺ (wT h *T wT k) p ≈ at⁺ (sqW h k) p
    wT-pos h k (w , y) = wt-pos (at⁺ idT w) (at⁻ idT w) (at⁺ h y) (at⁻ h y) (at⁺ k y) (at⁻ k y)

    wT-neg : ∀ (h k : SgT Y) p → at⁻ (wT h *T wT k) p ≈ at⁻ (sqW h k) p
    wT-neg h k (w , y) = wt-neg (at⁺ idT w) (at⁻ idT w) (at⁺ h y) (at⁻ h y) (at⁺ k y) (at⁻ k y)

    module _ (μ : C.Pre (XW W)) (N : ℕ) (b : massP {W} μ ⊑ natE N) where

      private
        ∫-pos : ∀ (h k : SgT Y) → ∫ᴹ {W} μ (posT (wT h *T wT k)) ≈ ∫ᴹ {W} μ (posT (sqW h k))
        ∫-pos h k = ∫ᴹ-cong {W} μ {posT (wT h *T wT k)} {posT (sqW h k)} (wT-pos h k)

        ∫-neg : ∀ (h k : SgT Y) → ∫ᴹ {W} μ (negT (wT h *T wT k)) ≈ ∫ᴹ {W} μ (negT (sqW h k))
        ∫-neg h k = ∫ᴹ-cong {W} μ {negT (wT h *T wT k)} {negT (sqW h k)} (wT-neg h k)

      wT-Int : ∀ h → Int μ (sqW h h) → Int μ (wT h *T wT h)
      wT-Int h (i⁺ , i⁻) = bnd≈ {W} (∫-pos h h) i⁺ , bnd≈ {W} (∫-neg h h) i⁻

      sqW-Int : ∀ h k → Int μ (sqW h h) → Int μ (sqW k k) → Int μ (sqW h k)
      sqW-Int h k i j =
        let l⁺ , l⁻ = Int-μfg μ N b (wT h) (wT k) (wT-Int h i) (wT-Int k j)
        in bnd≈ {W} (sym (∫-pos h k)) l⁺ , bnd≈ {W} (sym (∫-neg h k)) l⁻

      compound-mean : ∀ h (i : Int μ (wT h)) → Ex (ιPre (P μ N b)) (sumT (wT h)) (sumT-Int μ N b (wT h) i) ≃ Ex μ (wT h) i
      compound-mean h = campbell₁ μ N b (wT h)

      compound-cov : ∀ h k (i : Int μ (sqW h h)) (j : Int μ (sqW k k)) →
        Cov (P μ N b) (sumT (wT h)) (sumT (wT k))
          (sumT-Int₂ μ N b (wT h) (wT-Int h i)) (sumT-Int₂ μ N b (wT k) (wT-Int k j))
          ≃ Ex μ (sqW h k) (sqW-Int h k i j)
      compound-cov h k i j = ≃-trans (campbell₂ μ N b (wT h) (wT k) (wT-Int h i) (wT-Int k j))
        (mk≃ 0# Is-0 (+-cong (+-cong (∫-pos h k) (sym (∫-neg h k))) refl))
