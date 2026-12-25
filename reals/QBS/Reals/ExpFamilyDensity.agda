{-# OPTIONS --safe --without-K #-}

-- Polynomial exponential families are dense in KL among the laws on [0, 1] with a uniformly continuous log-density
-- (plan 07, item 66 (b), density, part 2).  f is a finite signed test on the unit interval, uniformly continuous
-- (`UniformTest.UniformlyContinuous`), and e^{f} has mass 1 under the uniform law `uniformH`.
--   * `poly-approx`: f has uniform polynomial approximations at every tolerance ½ᵐ (`ExpFamilyDense.PolyApprox`);
--   * `kl-dense`: for every m there are a degree k and a parameter η with KL(e^{f}·uniformH ‖ member η) ≤ ½ᵐ;
--   * `kl-dense-moments`: for every m there is a degree k such that any η* with the first k moments of e^{f}·uniformH
--     has KL(e^{f}·uniformH ‖ member η*) ≤ ½ᵐ.  Existence of such η* is not claimed;
--   * `zero-mass`, `kl-dense-zero`: an example, f = 0, so the hypotheses can be met.
-- Here `member η` is exp(η₁x + … + η_k x^k − A(η))·uniformH, and D k η in `ExpFamilyDense.Density` is that divergence.
-- Route: `Weierstrass.weierstrass` (Bernstein) for F s = f(clamp s), which is uniformly continuous on [0, 1] by
-- `UnitPoint.emb-clamp`; F (emb x) is f x by `clamp-emb`.  The constant term of the polynomial is a₀ and the others are
-- η (`poly-value`, from `ExpFamilyPostAux.atSg-dot` and `UniformTest.monomial-value`).  Then `ExpFamilyDense.KL-limit`
-- and `KL-limit-moments`.  Outside `src/`, so that `qbs` itself does not need `agda-reals`.
module QBS.Reals.ExpFamilyDensity where

open import Data.Fin.Base using (toℕ)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Function.Bundles using (Func)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.Sample using (module UnitInterval)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpFamilyPoly using (module ExpFamilyPoly)
open import QBS.Continuous.ExpFamilyDense using (module ExpFamilyDense)
open import QBS.Continuous.UnitPoint using (module UnitPoint)
open import QBS.Continuous.UniformTest using (module UniformTest)
open import QBS.Reals.Weierstrass using (module Weierstrass)

module ExpFamilyDensity (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; 0#; 1#; refl; sym; trans; +-cong)
  open Bounded A using (finite; Sg; _≃_; mk≃; ≃-refl; ≃-sym; ≃-trans; _+S_; _*S_; 0S; 1S; signedRing)
  open SubSemiring finite using (Is-0)
  open CommutativeRing signedRing using () renaming (+-cong to +S-cong; *-cong to *S-cong)
  open Weights lem using (constW)
  open UnitInterval A using (AQ)
  open SignedTest lem₁ using (SgT; FinT; posT; negT; constT; FinT-constT)
  open SignedInf lem₁ using (_≤∞_; ι∞)
  open SignedOrderTotal lem₁ using (_≤S_; ≤S-resp)
  open SFinite lem using (∫ᴹ; ∫ᴹ-cong)
  open ExpWeight lem₁ using (expWT; atSg; expW-0)
  open ExpFamilyPostAux lem₁ using (atSg-dot)
  open ExpFamilyPoly lem₁ using (uniformH; uniform-mass)
  open ExpFamilyDense lem₁ using (tol; module Density)
  open UnitPoint lem₁ using (emb; clamp; emb-nonneg; emb≤1; emb-clamp; clamp-emb)
  open UniformTest lem₁ using (Close; UniformlyContinuous; uc-const; monomial-value)
  open Weierstrass lem₁ using (poly; weierstrass)
  open SgLinAlg signedRing using (Vec; Σ-cong)
  open QBS AQ using (∣_∣)
  open Hom

  private
    close-resp : ∀ {ε a a′ b b′} → a ≃ a′ → b ≃ b′ → Close ε a b → Close ε a′ b′
    close-resp {ε} {a} {a′} {b} {b′} ea eb (p , q) =
      ≤S-resp {a} {a′} {b +S ε} {b′ +S ε} ea (+S-cong {b} {b′} {ε} {ε} eb (≃-refl {ε})) p ,
      ≤S-resp {b} {b′} {a +S ε} {a′ +S ε} eb (+S-cong {a} {a′} {ε} {ε} ea (≃-refl {ε})) q

    -- f respects equality of points
    atSg-point : (f : SgT AQ) (ff : FinT f) (x y : ∣_∣) → proj₁ x ≈ proj₁ y → atSg f ff x ≃ atSg f ff y
    atSg-point f ff x y e = mk≃ 0# Is-0
      (+-cong (+-cong (Func.cong (map (posT f)) {x} {y} e) (sym (Func.cong (map (negT f)) {x} {y} e))) refl)

  module Density′ (f : SgT AQ) (ff : FinT f) (uc : UniformlyContinuous f ff)
    (q-mass : ∫ᴹ {AQ} uniformH (expWT f) ≈ 1#) where

    open Density f ff q-mass public

    private
      F : Sg → Sg
      F s = atSg f ff (clamp s)

      F-uc : ∀ n s t → 0S ≤S s → s ≤S 1S → 0S ≤S t → t ≤S 1S →
        Close (tol (proj₁ uc n)) s t → Close (tol n) (F s) (F t)
      F-uc n s t sl sh tl th close = proj₂ uc n (clamp s) (clamp t)
        (close-resp {tol (proj₁ uc n)} {s} {emb (clamp s)} {t} {emb (clamp t)}
          (≃-sym {emb (clamp s)} {s} (emb-clamp s sl sh)) (≃-sym {emb (clamp t)} {t} (emb-clamp t tl th)) close)

      F-emb : ∀ x → F (emb x) ≃ atSg f ff x
      F-emb x = atSg-point f ff (clamp (emb x)) x (clamp-emb x)

      -- the polynomial with coefficients c is c 0 + ⟨(c 1, …, c d), powers d⟩
      coeffs : (d : ℕ) → (ℕ → Sg) → Vec d
      coeffs d c j = c (suc (toℕ j))

      poly-value : ∀ d c x → atSg (At.poly d (c 0) (coeffs d c)) (At.poly-fin d (c 0) (coeffs d c)) x
        ≃ poly d c (emb x)
      poly-value d c x = ≃-trans (mk≃ 0# Is-0 refl) (+S-cong (≃-refl {c 0})
        (≃-trans (atSg-dot d (coeffs d c) (B.bdd-fin d) x)
          (Σ-cong d (λ j → *S-cong (≃-refl {coeffs d c j}) (monomial-value d j (B.bdd-fin d j) x)))))

      within : ∀ m d c x → Close (tol m) (F (emb x)) (poly d c (emb x)) →
        Close (tol m) (atSg f ff x) (atSg (At.poly d (c 0) (coeffs d c)) (At.poly-fin d (c 0) (coeffs d c)) x)
      within m d c x = close-resp {tol m} {F (emb x)} {atSg f ff x} {poly d c (emb x)}
        {atSg (At.poly d (c 0) (coeffs d c)) (At.poly-fin d (c 0) (coeffs d c)) x} (F-emb x)
        (≃-sym {atSg (At.poly d (c 0) (coeffs d c)) (At.poly-fin d (c 0) (coeffs d c)) x} {poly d c (emb x)}
          (poly-value d c x))

    poly-approx : PolyApprox
    poly-approx m =
      let (d , c , close) = weierstrass F (proj₁ uc) F-uc m
          w = λ x → within m d c x (close (emb x) (emb-nonneg x) (emb≤1 x))
      in d , c 0 , coeffs d c , (λ x → proj₁ (w x)) , (λ x → proj₂ (w x))

    kl-dense : ∀ m → Σ[ k ∈ ℕ ] Σ[ η ∈ Vec k ] D k η ≤∞ ι∞ (tol m)
    kl-dense = KL-limit poly-approx

    kl-dense-moments : ∀ m → Σ[ k ∈ ℕ ] ((η* : Vec k) → Matches k η* → D k η* ≤∞ ι∞ (tol m))
    kl-dense-moments = KL-limit-moments poly-approx

  ----------------------------------------------------------------------------
  -- an example: the log-density 0 (the uniform law itself)

  zero-mass : ∫ᴹ {AQ} uniformH (expWT (constT 0S)) ≈ 1#
  zero-mass = trans
    (∫ᴹ-cong {AQ} uniformH {expWT (constT 0S)} {constW {AQ} 1#} (λ x → expW-0))
    uniform-mass

  module Zero = Density′ (constT 0S) (FinT-constT 0S) (uc-const 0S) zero-mass

  kl-dense-zero : ∀ m → Σ[ k ∈ ℕ ] Σ[ η ∈ Vec k ] Zero.D k η ≤∞ ι∞ (tol m)
  kl-dense-zero = Zero.kl-dense
