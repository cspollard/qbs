{-# OPTIONS --safe --without-K #-}

-- Polynomial exponential families approximate densities on [0,1] in KL (plan 07, item 66 (b), density, part 1).
-- THE DENSITY THEOREM HERE IS CONDITIONAL: that the log-density has uniform polynomial approximations (`PolyApprox`) is
-- a HYPOTHESIS.  Bernstein's theorem, which would give it for uniformly continuous f, is not proved here.
-- q = e^{f} (`expWT f`, f a finite signed test) is a density of mass 1 against the uniform law `uniformH`, and
-- p = a₀ + ⟨η, powers k⟩ (`poly`) is a polynomial with a constant term.
--   * `Constant`: a constant in the exponent does not change the normalised measure (any base h and finite f):
--     Z(a₀ + f) = e^{a₀} Z(f) (`partition-const`, `normalise-const`);
--   * `Approx`: over any base of mass 1 and bounded statistics (`ExpFamilyBdd.Bdd`): the normalised e^{p} · h is
--     `member η` (`poly-member`; `poly-norm` is a normaliser), and if f − p ≤ ε and p − f ≤ ε at every point then
--     KL(q·h ‖ member η) ≤ ε + ε (`KL-bound`), with `ratio η` the density of `ExpFamilyProj.Against`;
--   * `Density`: with tolerances ½ᵐ (`tol`), `PolyApprox f` gives for every m a degree k and a parameter η with
--     KL(q·uniformH ‖ member η) ≤ ½ᵐ (`KL-limit`), and then a member with the first k moments of q · uniformH, IF one
--     exists, is that close too (`KL-limit-moments`).  Existence is not claimed.
-- Tolerances are dyadic because ½ᵐ⁺¹ + ½ᵐ⁺¹ = ½ᵐ absorbs the factor 2 without division.
-- Route: q e^{−⟨η,T⟩ + A(η)} = e^{f − ⟨η,T⟩ + A}.  p ≤ f + ε gives e^{a₀} Z(η) ≤ e^{ε}
-- (`ExpSieve.Nearby.partition-le`), so A(η) ≤ ε − a₀, the exponent is at most ε + ε, and
-- `ExpSieve.KL-le-exponent` applies.
module QBS.Continuous.ExpFamilyDense where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.Sample using (S; module UnitInterval)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedInf using (module SignedInf)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.Entropy using (module Entropy)
open import QBS.Continuous.KLDiv using (module KLDiv)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpSieve using (module ExpSieve)
open import QBS.Continuous.ExpFamilyProj using (module ExpFamilyProj)
open import QBS.Continuous.ExpFamilyBdd using (module ExpFamilyBdd)
open import QBS.Continuous.ExpFamilyPoly using (module ExpFamilyPoly)
import QBS.Continuous.ExpFamilyDenseAlg as DenseAlg

module ExpFamilyDense (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
    module EP = ExpFamilyProj lem₁
  open OmegaSemiring A using (_≈_; _≤_; _*_; _+_; 0#; 1#; refl; sym; trans; +-cong; *-cong; *-comm; *-assoc;
    *-identityˡ; *-identityʳ; +-identityʳ; distribʳ;
    *-mono; ≤-trans; ≤-reflexive)
  open Arch (lowerRealsArch lem) using (half; hp; hp-≤) renaming (half+half to halves)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-sym; ≃-trans; mk≃; _+S_; -S_; 0S; Bnd; finite; signedRing)
  open Sg
  open SubSemiring finite using (Is-0; Is-1)
  open import Algebra.Bundles using (CommutativeRing)
  open CommutativeRing signedRing using () renaming (-‿inverseʳ to -S-inverseʳ; +-cong to +S-cong)
  open Weights lem using (WQ; constW)
  open UnitInterval A using (AQ)
  open SignedTest lem₁ using (SgT; at⁺; at⁻; FinT; _+T_; constT; FinT-+T; FinT-constT)
  open SignedInf lem₁ using (Sg∞; ι∞; _≤∞_; ≤∞-refl; ≤∞-trans; ι∞-cong)
  open SignedExpect lem₁ using (Ex)
  open SFinite lem using (module C; XW; ∫ᴹ; ∫ᴹ-cong; _≈ᴹ_)
  open C using (Pre)
  open SFiniteReweight lem using (reweightPre; ∫ᴹ-reweight; mulH)
  open SFiniteSum lem using (scalePre; ∫ᴹ-scale)
  open Product lem using (cmul)
  open Entropy lem₁ using (densPre; ∫-dens)
  open KLDiv lem₁ using (KLInt; KL; KLInt-fin; KL-cong)
  open ExpWeight lem₁ using (expW; expWT; atSg; expW-+; expW-0; expW-cong; expW-pos; expW-bnd; log-expW)
  open ExpFamily lem₁ using (dotT; partition)
  open ExpFamilyPostAux lem₁ using (atSg-+; atSg-const)
  open ExpSieve lem₁ using (KL-le-exponent; logS-mono; module Nearby)
  open ExpFamilyBdd lem₁ using (module Bdd)
  open ExpFamilyPoly lem₁ using (uniformH; uniform-mass; powers; powers-bounded)
  open SgLinAlg signedRing using (Vec)
  open SignedOrder A using (_≤S_; ≤S-refl; ≤S-resp; +S-mono-≤)
  open DenseAlg signedRing using (dense-bound)
  open QBS
  open Hom

  private
    expW-inverse : ∀ a → expW (-S a) * expW a ≈ 1#
    expW-inverse a = trans (*-comm (expW (-S a)) (expW a))
      (trans (sym (expW-+ a (-S a))) (trans (expW-cong {a +S (-S a)} {0S} (-S-inverseʳ a)) expW-0))

    -- e^{−a} (e^{a} z) ≈ z
    cancel-expW : ∀ a z → expW (-S a) * (expW a * z) ≈ z
    cancel-expW a z = trans (sym (*-assoc (expW (-S a)) (expW a) z))
      (trans (*-cong (expW-inverse a) refl) (*-identityˡ z))

  private
    cong-times : ∀ u v z → u ≈ v → u * z ≈ v * z
    cong-times u v z e = *-cong e refl

    times : ∀ w c v z → w ≈ c * v → w * z ≈ c * (v * z)
    times w c v z e = trans (*-cong e refl) (*-assoc c v z)

  ----------------------------------------------------------------------------
  -- a constant in the exponent does not change the normalised measure

  module Constant {X : QBS S} (h : Pre (XW X)) (f : SgT X) (ff : FinT f) (a₀ : Sg) where

    shifted : SgT X
    shifted = constT a₀ +T f

    private
      shifted-weight : ∀ x → map (expWT shifted) ⟨$⟩ x ≈ expW a₀ * (map (expWT f) ⟨$⟩ x)
      shifted-weight x = expW-+ a₀ (atSg f ff x)

    partition-const : ∫ᴹ {X} h (expWT shifted) ≈ expW a₀ * ∫ᴹ {X} h (expWT f)
    partition-const = trans
      (∫ᴹ-cong {X} h {expWT shifted} {mulH {X} (constW {X} (expW a₀)) (expWT f)} shifted-weight)
      (cmul h (expW a₀) (expWT f))

    private
      -- the integral against a normalised reweighting of h
      side : ∀ c (w g : Hom S X WQ) → ∫ᴹ {X} (scalePre c (reweightPre {X} w h)) g ≈ c * ∫ᴹ {X} h (mulH {X} w g)
      side c w g = trans (∫ᴹ-scale c (reweightPre {X} w h) g) (*-cong refl (∫ᴹ-reweight {X} w h g))

      moved : ∀ g → ∫ᴹ {X} h (mulH {X} (expWT shifted) g) ≈ expW a₀ * ∫ᴹ {X} h (mulH {X} (expWT f) g)
      moved g = trans
        (∫ᴹ-cong {X} h {mulH {X} (expWT shifted) g} {mulH {X} (constW {X} (expW a₀)) (mulH {X} (expWT f) g)}
          (λ x → times (map (expWT shifted) ⟨$⟩ x) (expW a₀) (map (expWT f) ⟨$⟩ x) (map g ⟨$⟩ x) (shifted-weight x)))
        (cmul h (expW a₀) (mulH {X} (expWT f) g))

      -- n e^{a₀} = m, since both invert Z(f)
      same-norm : ∀ n m → ∫ᴹ {X} h (expWT shifted) * n ≈ 1# → ∫ᴹ {X} h (expWT f) * m ≈ 1# → n * expW a₀ ≈ m
      same-norm n m hn hm = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym hm)) (trans (sym (*-assoc _ _ m))
        (trans (*-cong inv refl) (*-identityˡ m))))
        where
          Z = ∫ᴹ {X} h (expWT f)
          inv : (n * expW a₀) * Z ≈ 1#
          inv = trans (*-assoc n (expW a₀) Z) (trans (*-comm n _) (trans (*-cong (sym partition-const) refl) hn))

    normalise-const : (n m : Cut) → ∫ᴹ {X} h (expWT shifted) * n ≈ 1# → ∫ᴹ {X} h (expWT f) * m ≈ 1# →
      _≈ᴹ_ {X} (scalePre n (reweightPre {X} (expWT shifted) h)) (scalePre m (reweightPre {X} (expWT f) h))
    normalise-const n m hn hm g = trans (side n (expWT shifted) g)
      (trans (trans (*-cong refl (moved g)) (trans (sym (*-assoc n (expW a₀) _)) (*-cong (same-norm n m hn hm) refl)))
        (sym (side m (expWT f) g)))

  private
    -- the value of the exponent f − ⟨η, T⟩ + A, over variables so that no cut unfolds
    value-bound : ∀ e s t p c a u B ε → e ≃ s +S t → t ≃ (-S u) +S B → p ≃ c +S u → c ≃ a →
      s ≤S p +S ε → B ≤S (-S a) +S ε → e ≤S ε +S ε
    value-bound e s t p c a u B ε he ht hp hc upper hB = ≤S-resp
      (≃-sym {e} {s +S ((-S u) +S B)} (≃-trans {e} {s +S t} {s +S ((-S u) +S B)} he
        (+S-cong {s} {s} {t} {(-S u) +S B} (≃-refl {s}) ht)))
      (dense-bound a u ε)
      (+S-mono-≤ {s} {(a +S u) +S ε} upper′ (+S-mono-≤ { -S u} { -S u} {B} {(-S a) +S ε} (≤S-refl { -S u}) hB))
      where
        upper′ : s ≤S (a +S u) +S ε
        upper′ = ≤S-resp (≃-refl {s})
          (+S-cong {p} {a +S u} {ε} {ε} (≃-trans {p} {c +S u} {a +S u} hp (+S-cong {c} {a} {u} {u} hc (≃-refl {u})))
            (≃-refl {ε})) upper

  ----------------------------------------------------------------------------
  -- from a uniform approximation of the log-density to a KL bound

  module Approx {X : QBS S} (h : Pre (XW X)) (h-mass : ∫ᴹ {X} h (constW {X} 1#) ≈ 1#) (k : ℕ) (T : Fin k → SgT X)
    (b : Cut) (b-fin : Bnd b) (bounded : ∀ j x → at⁺ (T j) x + at⁻ (T j) x ≤ b)
    (f : SgT X) (ff : FinT f) (q-mass : ∫ᴹ {X} h (expWT f) ≈ 1#) where

    open Bdd h h-mass k T b b-fin bounded using (bdd-fin; norm; norm-mul; member; pz; bz; density-mass)
    private module Q (η : Vec k) = EP.Against h (expWT f) k T bdd-fin η (norm η) (norm-mul η) (pz η) (bz η)

    -- the density of q · h against the member at η
    ratio : Vec k → Hom S X WQ
    ratio η = Q.ratio η

    ratio-density : (η : Vec k) → _≈ᴹ_ {X} (densPre (member η) (ratio η)) (densPre h (expWT f))
    ratio-density η = Q.ratio-expFam η

    ratio-int : (η : Vec k) → KLInt (member η) (ratio η)
    ratio-int η = Q.KLInt-ratio η

    poly : Sg → Vec k → SgT X
    poly a₀ η = constT a₀ +T dotT k η T

    poly-fin : ∀ a₀ η → FinT (poly a₀ η)
    poly-fin a₀ η = FinT-+T {f = constT a₀} {dotT k η T} (FinT-constT a₀) (Q.fDot η)

    poly-norm : Sg → Vec k → Cut
    poly-norm a₀ η = expW (-S a₀) * norm η

    private
      module K (a₀ : Sg) (η : Vec k) = Constant h (dotT k η T) (Q.fDot η) a₀

    poly-norm-mul : ∀ a₀ η → ∫ᴹ {X} h (expWT (poly a₀ η)) * poly-norm a₀ η ≈ 1#
    poly-norm-mul a₀ η = trans (*-cong (K.partition-const a₀ η) refl)
      (trans (*-comm _ _) (trans (*-assoc (expW (-S a₀)) (norm η) _)
      (trans (*-cong refl (*-comm (norm η) _))
      (trans (*-cong refl (*-assoc (expW a₀) (partition h k η T) (norm η)))
      (trans (cancel-expW a₀ _) (norm-mul η))))))

    -- the normalised e^{a₀ + ⟨η, T⟩} · h is the member at η
    poly-member : ∀ a₀ η (n : Cut) → ∫ᴹ {X} h (expWT (poly a₀ η)) * n ≈ 1# →
      _≈ᴹ_ {X} (scalePre n (reweightPre {X} (expWT (poly a₀ η)) h)) (member η)
    poly-member a₀ η n hn = K.normalise-const a₀ η n (norm η) hn (norm-mul η)

    -- the parts of `KL-bound`: the exponent f − ⟨η, T⟩ + A(η) is a log-density, and is at most ε + ε
    private
      module Step (η : Vec k) where
        e : SgT X
        e = f +T Q.tilt η

        fe : FinT e
        fe = FinT-+T {f = f} {Q.tilt η} ff (Q.fTilt η)

        same : ∀ x → map (ratio η) ⟨$⟩ x ≈ map (expWT e) ⟨$⟩ x
        same x = sym (expW-+ (atSg f ff x) (atSg (Q.tilt η) (Q.fTilt η) x))

        mass : ∫ᴹ {X} (densPre (member η) (expWT e)) (constW {X} 1#) ≈ 1#
        mass = trans (∫-dens (member η) (expWT e) (constW {X} 1#))
          (trans (∫ᴹ-cong {X} (member η) {mulH {X} (expWT e) (constW {X} 1#)} {mulH {X} (ratio η) (constW {X} 1#)}
            (λ x → cong-times (map (expWT e) ⟨$⟩ x) (map (ratio η) ⟨$⟩ x) 1# (sym (same x))))
          (trans (sym (∫-dens (member η) (ratio η) (constW {X} 1#)))
          (trans (ratio-density η (constW {X} 1#)) (density-mass (expWT f) q-mass))))

        j : KLInt (member η) (expWT e)
        j = KLInt-fin (member η) (expWT e) (SignedExpect.bnd≈ lem₁ {X}
          (Bdd.member-mass h h-mass k T b b-fin bounded η) Is-1)

        u : ∀ x → Sg
        u x = atSg (dotT k η T) (Q.fDot η) x

      module Low (a₀ : Sg) (η : Vec k) (ε : Sg)
        (lower : ∀ x → atSg (poly a₀ η) (poly-fin a₀ η) x ≤S atSg f ff x +S ε) where

        -- e^{a₀} Z(η) ≤ e^{ε}
        shifted-le : expW a₀ * partition h k η T ≤ expW ε
        shifted-le = ≤-trans (≤-reflexive (sym (K.partition-const a₀ η)))
          (≤-trans (Nearby.partition-le h (poly a₀ η) f (poly-fin a₀ η) ff ε lower)
            (≤-reflexive (trans (*-cong refl q-mass) (*-identityʳ _))))

        Z-le : partition h k η T ≤ expW ((-S a₀) +S ε)
        Z-le = ≤-trans (≤-reflexive (sym (cancel-expW a₀ _)))
          (≤-trans (*-mono (expW (-S a₀)) shifted-le) (≤-reflexive (sym (expW-+ (-S a₀) ε))))

        A-le : Q.Aη η ≤S (-S a₀) +S ε
        A-le = ≤S-resp ≃-refl (log-expW ((-S a₀) +S ε))
          (logS-mono (pz η) (bz η) (expW-pos ((-S a₀) +S ε)) (expW-bnd ((-S a₀) +S ε)) Z-le)

    KL-bound : (a₀ : Sg) (η : Vec k) (ε : Sg) →
      (∀ x → atSg f ff x ≤S atSg (poly a₀ η) (poly-fin a₀ η) x +S ε) →
      (∀ x → atSg (poly a₀ η) (poly-fin a₀ η) x ≤S atSg f ff x +S ε) →
      (i : KLInt (member η) (ratio η)) → KL (member η) (ratio η) i ≤∞ ι∞ (ε +S ε)
    KL-bound a₀ η ε upper lower i = ≤∞-trans {KL P (ratio η) i} {KL P (expWT E.e) E.j} {ι∞ (ε +S ε)}
      (≤∞-refl {KL P (ratio η) i} {KL P (expWT E.e) E.j} (KL-cong P (ratio η) (expWT E.e) i E.j E.same))
      (KL-le-exponent P E.e E.fe (ε +S ε) bound E.mass E.j)
      where
        P = member η
        module E = Step η
        bound : ∀ x → atSg E.e E.fe x ≤S ε +S ε
        bound x = value-bound (atSg E.e E.fe x) (atSg f ff x) (atSg (Q.tilt η) (Q.fTilt η) x)
          (atSg (poly a₀ η) (poly-fin a₀ η) x) (atSg (constT {X} a₀) (FinT-constT a₀) x) a₀ (E.u x) (Q.Aη η) ε
          (atSg-+ ff (Q.fTilt η) x) (Q.tilt-at η x) (atSg-+ (FinT-constT a₀) (Q.fDot η) x) (atSg-const {X} a₀ x)
          (upper x) (Low.A-le a₀ η ε lower)

  ----------------------------------------------------------------------------
  -- the uniform law and the polynomials

  -- the tolerance ½ᵐ, as a signed value
  private
    hp-fin : ∀ m → Bnd (hp m)
    hp-fin 0 = Is-1
    hp-fin (suc m) = proj₁ (hp-fin m) , ≤-trans (hp-≤ m) (proj₂ (hp-fin m))

  tol : ℕ → Sg
  tol m = record { pos = hp m ; neg = 0# ; pos-fin = hp-fin m ; neg-fin = Is-0 }

  private
    tol-halves : ∀ m → tol (suc m) +S tol (suc m) ≃ tol m
    tol-halves m = mk≃ 0# Is-0 (+-cong (+-cong twice (sym (+-identityʳ 0#))) refl)
      where
        twice : hp (suc m) + hp (suc m) ≈ hp m
        twice = trans (sym (distribʳ (hp m) half half)) (trans (*-cong halves refl) (*-identityˡ (hp m)))

  module Density (f : SgT AQ) (ff : FinT f) (q-mass : ∫ᴹ {AQ} uniformH (expWT f) ≈ 1#) where

    module At (k : ℕ) = Approx {AQ} uniformH uniform-mass k (powers k) 1# Is-1 (powers-bounded k) f ff q-mass
    -- the families of `ExpFamilyPoly` (`Poly k` is this module, renamed)
    module B (k : ℕ) = Bdd {AQ} uniformH uniform-mass k (powers k) 1# Is-1 (powers-bounded k)

    -- f is within ε of the polynomial a₀ + η₁x + … + η_k x^k everywhere
    Within : (k : ℕ) → Sg → Vec k → Sg → Set₁
    Within k a₀ η ε =
      (∀ x → atSg f ff x ≤S atSg (At.poly k a₀ η) (At.poly-fin k a₀ η) x +S ε) ×
      (∀ x → atSg (At.poly k a₀ η) (At.poly-fin k a₀ η) x ≤S atSg f ff x +S ε)

    -- THE HYPOTHESIS: uniform polynomial approximation at every tolerance ½ᵐ
    PolyApprox : Set₁
    PolyApprox = ∀ m → Σ ℕ (λ k → Σ Sg (λ a₀ → Σ (Vec k) (λ η → Within k a₀ η (tol m))))

    -- the divergence of q · uniformH from the member at η
    D : (k : ℕ) (η : Vec k) → Sg∞
    D k η = KL (B.member k η) (At.ratio k η) (At.ratio-int k η)

    -- one tolerance: a polynomial within ½ᵐ⁺¹ gives a member within ½ᵐ
    KL-close : ∀ m k a₀ η → Within k a₀ η (tol (suc m)) → D k η ≤∞ ι∞ (tol m)
    KL-close m k a₀ η (upper , lower) = ≤∞-trans {D k η} {ι∞ (tol (suc m) +S tol (suc m))} {ι∞ (tol m)}
      (At.KL-bound k a₀ η (tol (suc m)) upper lower (At.ratio-int k η))
      (≤∞-refl {ι∞ (tol (suc m) +S tol (suc m))} {ι∞ (tol m)}
        (ι∞-cong {tol (suc m) +S tol (suc m)} {tol m} (tol-halves m)))

    KL-limit : PolyApprox → ∀ m → Σ ℕ (λ k → Σ (Vec k) (λ η → D k η ≤∞ ι∞ (tol m)))
    KL-limit approx m = let (k , a₀ , η , w) = approx (suc m) in k , η , KL-close m k a₀ η w

    -- the first k moments of the member at η* are those of q · uniformH
    Matches : (k : ℕ) → Vec k → Set₁
    Matches k η* = ∀ j → Ex {AQ} (densPre uniformH (expWT f)) (powers k j) (B.int-density k (expWT f) q-mass j)
                        ≃ Ex {AQ} (B.member k η*) (powers k j) (B.int-member k η* j)

    matched-le : ∀ m k (η η* : Vec k) → Matches k η* → D k η ≤∞ ι∞ (tol m) → D k η* ≤∞ ι∞ (tol m)
    matched-le m k η η* moments = ≤∞-trans {D k η*} {D k η} {ι∞ (tol m)}
      (B.Projection.moment-matching k (expWT f) q-mass η* moments η)

    -- a member with the moments of q · uniformH, if there is one, is as close
    KL-limit-moments : PolyApprox → ∀ m → Σ ℕ (λ k → (η* : Vec k) → Matches k η* → D k η* ≤∞ ι∞ (tol m))
    KL-limit-moments approx m = let (k , η , close) = KL-limit approx m in
      k , λ η* moments → matched-le m k η η* moments close
