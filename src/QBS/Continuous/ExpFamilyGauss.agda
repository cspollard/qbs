{-# OPTIONS --safe --without-K #-}

-- The Gaussian exponential family at every natural parameter (plan 07, item 79): `ExpFamily.gaussFam`, T = x on the
-- real line, base h = e^{−x²/2} dλ (`gaussBase`), for EVERY signed η.
--   * `partition-shift`: Z(η) = e^{η²/2} · Z(0) (`H` is ½); `partition-pos`, `partition-bnd`: 0 < Z(η) < ∞, so every η
--     has a normaliser (`norm`, `norm-mul`) and a member; no value is claimed for Z(0);
--   * `member-shift`: the member at η is the standard Gaussian `GaussReal.gaussR` translated by η, for any translation
--     by η (`ExpFamilyGaussTr.Tr`); `Inference/GaussExpFamily` identifies it with `GaussShift.gaussμ`, `gaussμ⁻` at
--     scale 1, that is N(±μ, 1);
--   * `logPartition-gauss`: A(η) = η²/2 + A(0);
--   * `mean-gauss`: x is integrable under every member and E_η[x] = η.
-- The KL divergences are in `Continuous/ExpFamilyGaussKL`.
-- Route: complete the square, ηx − x²/2 = η²/2 − (x − η)²/2, an identity of signed values, so no case split on the sign
-- of η is needed here (`master`); at the infinite points of `RQ` both sides vanish (e^{−x²/2} = 0); then translation
-- invariance of Lebesgue measure.  The mean integrates val (x + η) = val x + η against the standard Gaussian.
module QBS.Continuous.ExpFamilyGauss where

open import Function.Bundles using (_⟨$⟩_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Data.Empty using (⊥; ⊥-elim)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerRealsNear using (BndQ)
open import QBS.Analysis.LowerRealsArch using (lowerRealsArch)
open import QBS.Analysis.Archimedean using (Arch)
open import QBS.Analysis.ExpLower using (expC-zero; expC-cong)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.NegExpAdd using (module NegExpAdd)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.InfAlg using (module InfAlg)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyAux using (module ExpFamilyAux)
open import QBS.Continuous.ExpFamilyKL using (module ExpFamilyKL)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.HalfLine using (module HalfLine)
open import QBS.Continuous.RealLine using (module RealLine)
open import QBS.Continuous.RealDensity using (module RealDensity)
open import QBS.Continuous.GaussHalfLine using (module GaussHalfLine)
open import QBS.Continuous.GaussMoment using (module GaussMoment)
open import QBS.Continuous.GaussFinite using (module GaussFinite)
open import QBS.Continuous.ExpFamilyGaussTr using (module ExpFamilyGaussTr)
open import QBS.Inference.GaussReal using (module GaussReal)
import QBS.Continuous.ExpFamilyGaussAlg as GaussAlg

module ExpFamilyGauss (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; *-cong; +-comm; *-comm; *-assoc;
    *-identityˡ; *-identityʳ; +-identityˡ; +-identityʳ; zeroˡ; zeroʳ; distribʳ; ≤-refl; ≤-trans; ≤-reflexive; ≤-+ʳ;
    commutativeSemiring) renaming (Carrier to ∣A∣)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open Arch (lowerRealsArch lem) using (half) renaming (half+half to halves)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-sym; ≃-trans; mk≃; _+S_; _*S_; -S_; 0S; 1S; Bnd; finite; signedRing; ι;
    +S-cong; -S-cong; *S-cong)
  open Sg
  open SubSemiring finite using (Is-0; Is-1; Is-+)
  open import Algebra.Bundles using (CommutativeRing)
  open CommutativeRing signedRing using () renaming (+-identityʳ to +S-identityʳ)
  open NegExp lem using (negExp; negExp-cong)
  open NegExpAdd lem using (negExp-zero-or-bounded)
  open Weights lem using (WQ; constW)
  open SFinite lem using (∫ᴹ; ∫ᴹ-cong)
  open SFiniteIncl lem using (ιPre)
  open SFiniteReweight lem using (reweightPre; ∫ᴹ-reweight; mulH)
  open SFiniteSum lem using (∫ᴹ-scale)
  open SFiniteNorm lem using (inv-pos)
  open Product lem using (cmul)
  open SupTest lem using (∫ᴹ-monoX)
  open FatouAux lem₁ using (addX; ∫ᴹ-addX)
  open InfAlg lem₁ using (cancel-bnd)
  open SignedTest lem₁ using (posT; negT; idT)
  open SignedLog lem₁ using (PosQ; BndQ-mul; PosQ-mul; logS; log-mul)
  open SignedExpect lem₁ using (Int; Ex; bnd≈; bnd≤)
  open ExpWeight lem₁ using (expW; expW-+; expW-cong; expW-pos; expW-bnd; log-expW)
  open ExpFamily lem₁ using (partition; weight; gaussBase; gaussFam; logPartition)
  open ExpFamilyAux lem₁ using (PosQ-resp; BndQ-resp; logS-cong)
  open ExpFamilyKL lem₁ using (module Mass)
  open MonusAlg lem₁ using (rat-bnd; cut-total)
  open LebesgueShiftAlg lem using (bnd-rat)
  open HalfLine lem₁ using (lebPre)
  open RealLine lem₁ using (RQ; inlH; inrH; copairH; lebR)
  open RealDensity lem₁ using (module Sym; lebR-sym; ∫ᴹ-lebR-dens)
  open GaussHalfLine lem₁ using (phiH)
  open GaussMoment lem₁ using (Z)
  open GaussFinite lem₁ using (Z-bnd)
  open ExpFamilyGaussTr lem₁ public using (Fin; val; Tr; translation; module Shift)
  open GaussReal lem₁ using (gaussR; n′; nn; bXn; Xn)
  open GaussAlg signedRing using (complete-square; add-sub)
  open QBS
  open Hom

  -- ½
  private
    half-fin : Bnd half
    half-fin = 1 , ≤-trans (≤-trans ≤-+ʳ (≤-reflexive halves)) (≤-reflexive (sym (+-identityʳ 1#)))

  H : Sg
  H = ι half-fin

  H+H : H +S H ≃ 1S
  H+H = mk≃ 0# Is-0 (+-cong (+-cong halves (sym (+-identityʳ 0#))) refl)

  -- the density e^{−x²/2}, the weight e^{ηx} and the constant e^{η²/2}
  φ : Hom S RQ WQ
  φ = copairH phiH phiH

  w : Sg → Hom S RQ WQ
  w η = weight 1 (λ _ → η) (λ _ → idT)

  K : Sg → Cut
  K η = expW (H *S (η *S η))

  private
    mass₀ : ∣A∣
    mass₀ = Z + Z

  ----------------------------------------------------------------------------
  -- the weights at finite and infinite points

  private
    expW-neg : ∀ (s : Sg) b → neg s ≈ 0# → pos s ≈ b → expW (-S s) ≈ negExp b
    expW-neg s b en ep = trans (*-cong (trans (expC-cong lem en) (expC-zero lem)) (negExp-cong ep)) (*-identityˡ _)

    -- ½ s for a signed s with no negative part
    half-neg : ∀ (s : Sg) b → pos s ≈ b → neg s ≈ 0# → expW (-S (H *S s)) ≈ negExp (half * b)
    half-neg s b ep en = expW-neg (H *S s) (half * b)
      (trans (+-cong (trans (*-cong refl en) (zeroʳ _)) (zeroˡ _)) (+-identityʳ _))
      (trans (+-cong (*-cong refl ep) (zeroˡ _)) (+-identityʳ _))

    square-pos : ∀ a b x → a * a + b * b ≈ x * x → a * b + b * a ≈ 0# → (v : Sg) → pos v ≈ a → neg v ≈ b →
      expW (-S (H *S (v *S v))) ≈ negExp (half * (x * x))
    square-pos a b x e₁ e₂ v ea eb = half-neg (v *S v) (x * x)
      (trans (+-cong (*-cong ea ea) (*-cong eb eb)) e₁) (trans (+-cong (*-cong ea eb) (*-cong eb ea)) e₂)

  φ-val : ∀ y (fy : Fin y) → map φ ⟨$⟩ y ≈ expW (-S (H *S (val y fy *S val y fy)))
  φ-val (inj₁ x) fy = sym (square-pos x 0# x (trans (+-cong refl (zeroˡ 0#)) (+-identityʳ _))
    (trans (+-cong (zeroʳ x) (zeroˡ x)) (+-identityʳ 0#)) (val (inj₁ x) fy) refl refl)
  φ-val (inj₂ x) fy = sym (square-pos 0# x x (trans (+-cong (zeroˡ 0#) refl) (+-identityˡ _))
    (trans (+-cong (zeroˡ x) (zeroʳ x)) (+-identityʳ 0#)) (val (inj₂ x) fy) refl refl)

  private
    -- a finite square has a finite root
    sq-bnd : ∀ x → Bnd (half * (x * x)) → Bnd x
    sq-bnd x bh = [ (λ le → bnd≤ {RQ} le Is-1) , (λ ge → bnd≤ {RQ} (below ge) square) ]′ (cut-total x 1#)
      where
        square : Bnd (x * x)
        square = bnd≈ {RQ} {x * x} {half * (x * x) + half * (x * x)}
          (sym (trans (sym (distribʳ (x * x) half half)) (trans (*-cong halves refl) (*-identityˡ _)))) (Is-+ bh bh)
        below : 1# ≤ x → x ≤ x * x
        below ge = ≤-trans (≤-reflexive (sym (*-identityˡ x)))
          (≤-trans (≤-reflexive (*-comm 1# x)) (≤-trans (OmegaSemiring.*-mono A x ge) ≤-refl))

    square-fin : ∀ x → (negExp (half * (x * x)) ≈ 0#) ⊎ Bnd x
    square-fin x = [ inj₁ , (λ small → inj₂ (sq-bnd x (rat-bnd (half * (x * x)) small))) ]′
      (negExp-zero-or-bounded (half * (x * x)))

  φ-dich : ∀ y → (map φ ⟨$⟩ y ≈ 0#) ⊎ Fin y
  φ-dich (inj₁ x) = [ inj₁ , (λ bx → inj₂ (bx , Is-0)) ]′ (square-fin x)
  φ-dich (inj₂ x) = [ inj₁ , (λ bx → inj₂ (Is-0 , bx)) ]′ (square-fin x)

  φ-inf : ∀ y → (Fin y → ⊥) → map φ ⟨$⟩ y ≈ 0#
  φ-inf y no = [ (λ e → e) , (λ fy → ⊥-elim (no fy)) ]′ (φ-dich y)

  -- two tests that agree at the finite points have the same integral against e^{−x²/2} dx
  lebR-ae : ∀ (g g′ : Hom S RQ WQ) → (∀ y → Fin y → map g ⟨$⟩ y ≈ map g′ ⟨$⟩ y) →
    ∫ᴹ {RQ} lebR (mulH {RQ} φ g) ≈ ∫ᴹ {RQ} lebR (mulH {RQ} φ g′)
  lebR-ae g g′ e = ∫ᴹ-cong {RQ} lebR {mulH {RQ} φ g} {mulH {RQ} φ g′} pt
    where
      pt : ∀ y → (map φ ⟨$⟩ y) * (map g ⟨$⟩ y) ≈ (map φ ⟨$⟩ y) * (map g′ ⟨$⟩ y)
      pt y = [ (λ z → trans (*-cong z refl) (trans (zeroˡ _) (sym (trans (*-cong z refl) (zeroˡ _)))))
             , (λ fy → *-cong (refl {map φ ⟨$⟩ y}) (e y fy)) ]′ (φ-dich y)

  w-val : ∀ η y (fy : Fin y) → map (w η) ⟨$⟩ y ≈ expW (η *S val y fy)
  w-val η y fy = expW-cong {(η *S val y fy) +S 0S} {η *S val y fy} (+S-identityʳ (η *S val y fy))

  private
    -- e^{−v²/2} e^{ηv} = e^{η²/2} e^{−u²/2} for u = v − η, over variables
    square-weights : ∀ (η v u : Sg) a b c → a ≈ expW (-S (H *S (v *S v))) → b ≈ expW (η *S v) →
      c ≈ expW (-S (H *S (u *S u))) → u ≃ v +S (-S η) → a * b ≈ K η * c
    square-weights η v u a b c ea eb ec eu = trans (*-cong ea eb)
      (trans (sym (expW-+ (-S (H *S (v *S v))) (η *S v)))
      (trans (expW-cong {(-S (H *S (v *S v))) +S (η *S v)} {(H *S (η *S η)) +S (-S (H *S (u *S u)))} exponent)
      (trans (expW-+ (H *S (η *S η)) (-S (H *S (u *S u)))) (*-cong (refl {K η}) (sym ec)))))
      where
        d = v +S (-S η)
        exponent : (-S (H *S (v *S v))) +S (η *S v) ≃ (H *S (η *S η)) +S (-S (H *S (u *S u)))
        exponent = ≃-trans {(-S (H *S (v *S v))) +S (η *S v)} {(H *S (η *S η)) +S (-S (H *S (d *S d)))}
          {(H *S (η *S η)) +S (-S (H *S (u *S u)))} (complete-square H η v H+H)
          (+S-cong {H *S (η *S η)} {H *S (η *S η)} { -S (H *S (d *S d))} { -S (H *S (u *S u))}
            (≃-refl {H *S (η *S η)}) (-S-cong {H *S (d *S d)} {H *S (u *S u)}
              (*S-cong {H} {H} {d *S d} {u *S u} (≃-refl {H})
                (*S-cong {d} {u} {d} {u} (≃-sym {u} {d} eu) (≃-sym {u} {d} eu)))))

    times-weights : ∀ a b c k z → a * b ≈ k * c → a * (b * z) ≈ k * (c * z)
    times-weights a b c k z e = trans (sym (*-assoc a b z)) (trans (*-cong e refl) (*-assoc k c z))

    both-zero : ∀ a b c k z → a ≈ 0# → c ≈ 0# → a * (b * z) ≈ k * (c * z)
    both-zero a b c k z ea ec = trans (*-cong ea refl) (trans (zeroˡ _)
      (sym (trans (*-cong (refl {k}) (trans (*-cong ec refl) (zeroˡ z))) (zeroʳ k))))

  ----------------------------------------------------------------------------
  -- the partition function and the member, for a translation by η

  private
    gauss-cong : ∀ u v → u ≃ v → expW (-S (H *S (u *S u))) ≈ expW (-S (H *S (v *S v)))
    gauss-cong u v e = expW-cong { -S (H *S (u *S u))} { -S (H *S (v *S v))}
      (-S-cong {H *S (u *S u)} {H *S (v *S v)} (*S-cong {H} {H} {u *S u} {v *S v} (≃-refl {H})
        (*S-cong {u} {v} {u} {v} e e)))

  module At (η : Sg) (tr : Tr η) where
    open Tr tr

    private
      weights : ∀ (g : Hom S RQ WQ) y →
        (map φ ⟨$⟩ y) * ((map (w η) ⟨$⟩ y) * (map g ⟨$⟩ y)) ≈ K η * ((map φ ⟨$⟩ (map Tᵗ ⟨$⟩ y)) * (map g ⟨$⟩ y))
      weights g y = [ finite-case , infinite-case ]′ (lem₁ (Fin y))
        where
          finite-case : Fin y → _
          finite-case fy = times-weights (map φ ⟨$⟩ y) (map (w η) ⟨$⟩ y) (map φ ⟨$⟩ (map Tᵗ ⟨$⟩ y)) (K η) (map g ⟨$⟩ y)
            (square-weights η (val y fy) (val (map Tᵗ ⟨$⟩ y) (T-fin y fy)) _ _ _ (φ-val y fy) (w-val η y fy)
              (φ-val (map Tᵗ ⟨$⟩ y) (T-fin y fy)) (T-val y fy (T-fin y fy)))
          infinite-case : (Fin y → ⊥) → _
          infinite-case no = both-zero (map φ ⟨$⟩ y) (map (w η) ⟨$⟩ y) (map φ ⟨$⟩ (map Tᵗ ⟨$⟩ y)) (K η) (map g ⟨$⟩ y)
            (φ-inf y no) (φ-inf (map Tᵗ ⟨$⟩ y) (λ ft → no (T-fin⁻ y ft)))

      -- e^{−x²/2} is unchanged by translating there and back
      back : ∀ y → map φ ⟨$⟩ (map Tᵗ ⟨$⟩ (map Sᵗ ⟨$⟩ y)) ≈ map φ ⟨$⟩ y
      back y = [ finite-case , infinite-case ]′ (lem₁ (Fin y))
        where
          z = map Sᵗ ⟨$⟩ y
          z′ = map Tᵗ ⟨$⟩ z
          finite-case : Fin y → map φ ⟨$⟩ z′ ≈ map φ ⟨$⟩ y
          finite-case fy = trans (φ-val z′ f′) (trans (gauss-cong u v same) (sym (φ-val y fy)))
            where
              fz = S-fin y fy
              f′ = T-fin z fz
              u = val z′ f′
              v = val y fy
              same : u ≃ v
              same = ≃-trans {u} {val z fz +S (-S η)} {v} (T-val z fz f′) (≃-trans {val z fz +S (-S η)}
                {(v +S η) +S (-S η)} {v} (+S-cong {val z fz} {v +S η} { -S η} { -S η} (S-val y fy fz) (≃-refl { -S η}))
                (add-sub v η))
          infinite-case : (Fin y → ⊥) → map φ ⟨$⟩ z′ ≈ map φ ⟨$⟩ y
          infinite-case no = trans (φ-inf z′ (λ f′ → no (S-fin⁻ y (T-fin⁻ z f′)))) (sym (φ-inf y no))

    master : ∀ (g : Hom S RQ WQ) →
      ∫ᴹ {RQ} gaussBase (mulH {RQ} (w η) g) ≈ K η * ∫ᴹ {RQ} lebR (mulH {RQ} φ (_∘H_ S g Sᵗ))
    master g = trans (∫ᴹ-reweight {RQ} φ lebR (mulH {RQ} (w η) g))
      (trans (∫ᴹ-cong {RQ} lebR {mulH {RQ} φ (mulH {RQ} (w η) g)} {mulH {RQ} (constW {RQ} (K η)) moved} (weights g))
      (trans (cmul lebR (K η) moved) (*-cong (refl {K η}) (trans (sym (S-int moved))
        (∫ᴹ-cong {RQ} lebR {_∘H_ S moved Sᵗ} {mulH {RQ} φ (_∘H_ S g Sᵗ)}
          (λ y → *-cong (back y) (refl {map g ⟨$⟩ (map Sᵗ ⟨$⟩ y)})))))))
      where
        moved : Hom S RQ WQ
        moved = mulH {RQ} (_∘H_ S φ Tᵗ) g

    -- Z(η) = e^{η²/2} (Z + Z)
    partition-value : partition gaussBase 1 (λ _ → η) (λ _ → idT) ≈ K η * mass₀
    partition-value = trans (∫ᴹ-cong {RQ} gaussBase {w η} {mulH {RQ} (w η) (constW {RQ} 1#)}
        (λ y → sym (*-identityʳ _)))
      (trans (master (constW {RQ} 1#)) (*-cong (refl {K η})
        (trans (∫ᴹ-cong {RQ} lebR {mulH {RQ} φ (_∘H_ S (constW {RQ} 1#) Sᵗ)} {φ} (λ y → *-identityʳ _))
          (lebR-sym phiH Z refl))))

  ----------------------------------------------------------------------------
  -- every η

  partition-value : ∀ η → partition gaussBase 1 (λ _ → η) (λ _ → idT) ≈ K η * mass₀
  partition-value η = At.partition-value η (translation η)

  partition-shift : ∀ η →
    partition gaussBase 1 (λ _ → η) (λ _ → idT) ≈ K η * partition gaussBase 1 (λ _ → 0S) (λ _ → idT)
  partition-shift η = trans (partition-value η)
    (*-cong (refl {K η}) (sym (ExpFamily.partition-gauss0 lem₁ Z refl)))

  private
    mass-pos : PosQ mass₀
    mass-pos = let (a , b , 0<a , 0<b , ma , mb) = inv-pos mass₀ n′ nn in a , 0<a , ma

    mass-bnd : BndQ mass₀
    mass-bnd = bnd-rat mass₀ (Is-+ Z-bnd Z-bnd)

    K-pos : ∀ η → PosQ (K η)
    K-pos η = expW-pos (H *S (η *S η))

    K-bnd : ∀ η → BndQ (K η)
    K-bnd η = expW-bnd (H *S (η *S η))

  partition-pos : ∀ η → PosQ (partition gaussBase 1 (λ _ → η) (λ _ → idT))
  partition-pos η = PosQ-resp (sym (partition-value η)) (PosQ-mul {K η} {mass₀} (K-pos η) mass-pos)

  partition-bnd : ∀ η → BndQ (partition gaussBase 1 (λ _ → η) (λ _ → idT))
  partition-bnd η = BndQ-resp (sym (partition-value η)) (BndQ-mul {K η} {mass₀} (K-bnd η) mass-bnd)

  private
    K-inverse : ∀ η → K η * expW (-S (H *S (η *S η))) ≈ 1#
    K-inverse η = trans (sym (expW-+ a (-S a))) (trans (expW-cong {a +S (-S a)} {0S} (Bounded.+S-inverseʳ A a))
      (ExpWeight.expW-0 lem₁))
      where a = H *S (η *S η)

    norm-alg : ∀ k m i c → (k * m) * (c * i) ≈ (k * i) * (m * c)
    norm-alg = solve 4 (λ k m i c → (k :* m) :* (c :* i) := (k :* i) :* (m :* c)) refl

  norm : Sg → Cut
  norm η = n′ * expW (-S (H *S (η *S η)))

  norm-mul : ∀ η → partition gaussBase 1 (λ _ → η) (λ _ → idT) * norm η ≈ 1#
  norm-mul η = trans (*-cong (partition-value η) refl)
    (trans (norm-alg (K η) mass₀ (expW (-S (H *S (η *S η)))) n′)
      (trans (*-cong (K-inverse η) nn) (*-identityˡ 1#)))

  ----------------------------------------------------------------------------
  -- the member is the translated standard Gaussian

  -- integrals against the standard Gaussian
  gauss-int : ∀ (g : Hom S RQ WQ) → ∫ᴹ {RQ} (ιPre {RQ} gaussR) g ≈ n′ * ∫ᴹ {RQ} lebR (mulH {RQ} φ g)
  gauss-int g = trans (Sym.∫-sym phiH Z refl n′ nn g) (*-cong (refl {n′}) (sym (∫ᴹ-lebR-dens phiH phiH g)))

  gauss-ae : ∀ (g g′ : Hom S RQ WQ) → (∀ y → Fin y → map g ⟨$⟩ y ≈ map g′ ⟨$⟩ y) →
    ∫ᴹ {RQ} (ιPre {RQ} gaussR) g ≈ ∫ᴹ {RQ} (ιPre {RQ} gaussR) g′
  gauss-ae g g′ e = trans (gauss-int g) (trans (*-cong (refl {n′}) (lebR-ae g g′ e)) (sym (gauss-int g′)))

  private
    -- n e^{η²/2} is the normaliser n′ of the standard Gaussian
    same-norm : ∀ z k m i c → z ≈ k * m → z * i ≈ 1# → m * c ≈ 1# → i * k ≈ c
    same-norm z k m i c ez ei ec = trans (sym (*-identityʳ _)) (trans (*-cong refl (sym ec))
      (trans (solve 4 (λ i k m c → (i :* k) :* (m :* c) := ((k :* m) :* i) :* c) refl i k m c)
      (trans (*-cong (trans (*-cong (sym ez) refl) ei) refl) (*-identityˡ c))))

  member-shift : ∀ η (tr : Tr η) (c : Cut) (hc : partition gaussBase 1 (λ _ → η) (λ _ → idT) * c ≈ 1#)
    (f : Hom S RQ WQ) →
    ∫ᴹ {RQ} (gaussFam η c hc) f ≈ ∫ᴹ {RQ} (ιPre {RQ} gaussR) (_∘H_ S f (Tr.Sᵗ tr))
  member-shift η tr c hc f = trans (∫ᴹ-scale {RQ} c (reweightPre {RQ} (w η) gaussBase) f)
    (trans (*-cong (refl {c}) (trans (∫ᴹ-reweight {RQ} (w η) gaussBase f) (At.master η tr f)))
    (trans (sym (*-assoc c (K η) I)) (trans (*-cong
      (same-norm _ (K η) mass₀ c n′ (At.partition-value η tr) hc nn) (refl {I}))
      (sym (gauss-int (_∘H_ S f (Tr.Sᵗ tr)))))))
    where
      I = ∫ᴹ {RQ} lebR (mulH {RQ} φ (_∘H_ S f (Tr.Sᵗ tr)))

  ----------------------------------------------------------------------------
  -- the log-partition: A(η) = η²/2 + A(0)

  -- log (Z + Z), the value of A(0)
  A₀ : Sg
  A₀ = logS mass₀ mass-pos mass-bnd

  -- the logarithm of any cut equal to Z(η), over a variable cut
  log-value : ∀ η x (px : PosQ x) (bx : BndQ x) → x ≈ partition gaussBase 1 (λ _ → η) (λ _ → idT) →
    logS x px bx ≃ (H *S (η *S η)) +S A₀
  log-value η x px bx e = ≃-trans {logS x px bx} {logS (K η * mass₀) pkm bkm} {(H *S (η *S η)) +S A₀}
    (logS-cong {x} {K η * mass₀} px bx pkm bkm (trans e (partition-value η)))
    (≃-trans {logS (K η * mass₀) pkm bkm} {logS (K η) (K-pos η) (K-bnd η) +S A₀}
      (log-mul (K η) mass₀ (K-pos η) mass-pos (K-bnd η) mass-bnd)
      (+S-cong {logS (K η) (K-pos η) (K-bnd η)} {H *S (η *S η)} {A₀} {A₀}
        (log-expW (H *S (η *S η))) (≃-refl {A₀})))
    where
      pkm = PosQ-mul {K η} {mass₀} (K-pos η) mass-pos
      bkm = BndQ-mul {K η} {mass₀} (K-bnd η) mass-bnd

  logPartition-gauss : ∀ η pz bz pz₀ bz₀ →
    logPartition gaussBase 1 (λ _ → η) (λ _ → idT) pz bz
      ≃ (H *S (η *S η)) +S logPartition gaussBase 1 (λ _ → 0S) (λ _ → idT) pz₀ bz₀
  logPartition-gauss η pz bz pz₀ bz₀ = ≃-trans {logS _ pz bz} {a +S A₀} {a +S logS _ pz₀ bz₀}
    (log-value η _ pz bz refl) (+S-cong {a} {a} {A₀} {logS _ pz₀ bz₀} (≃-refl {a}) (≃-sym {logS _ pz₀ bz₀} {A₀}
      (logS-cong pz₀ bz₀ mass-pos mass-bnd (ExpFamily.partition-gauss0 lem₁ Z refl))))
    where a = H *S (η *S η)

  ----------------------------------------------------------------------------
  -- the mean: E_η[x] = η

  private
    gauss-mass : ∫ᴹ {RQ} (ιPre {RQ} gaussR) (constW {RQ} 1#) ≈ 1#
    gauss-mass = trans (gauss-int (constW {RQ} 1#)) (trans (*-cong (refl {n′})
      (trans (∫ᴹ-cong {RQ} lebR {mulH {RQ} φ (constW {RQ} 1#)} {φ} (λ y → *-identityʳ _)) (lebR-sym phiH Z refl)))
      (trans (*-comm n′ _) nn))

    Eᵍ : Hom S RQ WQ → ∣A∣
    Eᵍ g = ∫ᴹ {RQ} (ιPre {RQ} gaussR) g

    xp xn : Hom S RQ WQ
    xp = posT idT
    xn = negT idT

    -- under the standard Gaussian E x⁺ = E x⁻, and both are finite
    odd : Eᵍ xp ≈ Eᵍ xn
    odd = trans (Sym.∫-sym phiH Z refl n′ nn xp) (trans (*-cong (refl {n′}) (trans (+-comm _ _) (+-cong
      (∫ᴹ-cong {WQ} lebPre {mulH {WQ} phiH (_∘H_ S xp inrH)} {mulH {WQ} phiH (_∘H_ S xn inlH)} (λ x → refl))
      (∫ᴹ-cong {WQ} lebPre {mulH {WQ} phiH (_∘H_ S xp inlH)} {mulH {WQ} phiH (_∘H_ S xn inrH)} (λ x → refl)))))
      (sym (Sym.∫-sym phiH Z refl n′ nn xn)))

    xn-fin : Bnd (Eᵍ xn)
    xn-fin = bnd≈ {RQ} (trans (∫ᴹ-cong {RQ} (ιPre {RQ} gaussR) {xn} {Xn} pt) (Sym.∫-sym phiH Z refl n′ nn Xn)) bXn
      where
        pt : ∀ y → map xn ⟨$⟩ y ≈ map Xn ⟨$⟩ y
        pt (inj₁ x) = refl
        pt (inj₂ x) = refl

    xp-fin : Bnd (Eᵍ xp)
    xp-fin = bnd≈ {RQ} odd xn-fin

  module Mean (η : Sg) (tr : Tr η) where
    open Tr tr

    private
      a = proj₁ S-bound
      a-fin = proj₁ (proj₂ S-bound)

      |x|+a : Hom S RQ WQ
      |x|+a = addX (addX xp xn) (constW {RQ} a)

      |x|+a-fin : Bnd (Eᵍ |x|+a)
      |x|+a-fin = bnd≈ {RQ} (trans (∫ᴹ-addX {RQ} (ιPre {RQ} gaussR) (addX xp xn) (constW {RQ} a))
          (+-cong (∫ᴹ-addX {RQ} (ιPre {RQ} gaussR) xp xn) (Mass.∫const (ιPre {RQ} gaussR) gauss-mass a)))
        (Is-+ (Is-+ xp-fin xn-fin) a-fin)

    shifted-fin⁺ : Bnd (Eᵍ (_∘H_ S xp Sᵗ))
    shifted-fin⁺ = bnd≤ {RQ} (∫ᴹ-monoX (ιPre {RQ} gaussR) {_∘H_ S xp Sᵗ} {|x|+a}
      (λ y → ≤-trans ≤-+ʳ (proj₂ (proj₂ S-bound) y))) |x|+a-fin

    shifted-fin⁻ : Bnd (Eᵍ (_∘H_ S xn Sᵗ))
    shifted-fin⁻ = bnd≤ {RQ} (∫ᴹ-monoX (ιPre {RQ} gaussR) {_∘H_ S xn Sᵗ} {|x|+a}
      (λ y → ≤-trans (≤-trans ≤-+ʳ (≤-reflexive (+-comm _ _))) (proj₂ (proj₂ S-bound) y))) |x|+a-fin

    private
      -- val (x + η) = val x + η, at each finite point, with its witness cancelled
      shift-pt : ∀ y → Fin y → map (addX (_∘H_ S xp Sᵗ) (addX xn (constW {RQ} (neg η)))) ⟨$⟩ y
                              ≈ map (addX (addX xp (constW {RQ} (pos η))) (_∘H_ S xn Sᵗ)) ⟨$⟩ y
      shift-pt y fy with S-val y fy (S-fin y fy)
      ... | mk≃ k fk e = cancel-bnd fk (trans (+-comm _ _) (trans e (+-comm _ _)))

      integrated : Eᵍ (_∘H_ S xp Sᵗ) + (Eᵍ xn + neg η) ≈ (Eᵍ xp + pos η) + Eᵍ (_∘H_ S xn Sᵗ)
      integrated = trans (sym (trans (∫ᴹ-addX {RQ} γ (_∘H_ S xp Sᵗ) (addX xn (constW {RQ} (neg η))))
          (+-cong refl (trans (∫ᴹ-addX {RQ} γ xn (constW {RQ} (neg η)))
            (+-cong refl (Mass.∫const γ gauss-mass (neg η)))))))
        (trans (gauss-ae (addX (_∘H_ S xp Sᵗ) (addX xn (constW {RQ} (neg η))))
            (addX (addX xp (constW {RQ} (pos η))) (_∘H_ S xn Sᵗ)) shift-pt)
          (trans (∫ᴹ-addX {RQ} γ (addX xp (constW {RQ} (pos η))) (_∘H_ S xn Sᵗ))
            (+-cong (trans (∫ᴹ-addX {RQ} γ xp (constW {RQ} (pos η)))
              (+-cong refl (Mass.∫const γ gauss-mass (pos η)))) refl)))
        where γ = ιPre {RQ} gaussR

    shifted-mean : Eᵍ (_∘H_ S xp Sᵗ) + neg η ≈ pos η + Eᵍ (_∘H_ S xn Sᵗ)
    shifted-mean = cancel-bnd xn-fin (trans
      (solve 3 (λ e s m → e :+ (s :+ m) := s :+ (e :+ m)) refl (Eᵍ xn) (Eᵍ (_∘H_ S xp Sᵗ)) (neg η))
      (trans integrated (trans (+-cong (+-cong odd refl) refl)
        (+-assoc′ (Eᵍ xn) (pos η) (Eᵍ (_∘H_ S xn Sᵗ))))))
      where +-assoc′ = OmegaSemiring.+-assoc A

  module _ (η : Sg) (c : Cut) (hc : partition gaussBase 1 (λ _ → η) (λ _ → idT) * c ≈ 1#) where
    private
      tr = translation η
      module M = Mean η tr

    int-gauss : Int {RQ} (gaussFam η c hc) idT
    int-gauss = bnd≈ {RQ} (member-shift η tr c hc (posT idT)) M.shifted-fin⁺ ,
                bnd≈ {RQ} (member-shift η tr c hc (negT idT)) M.shifted-fin⁻

    mean-gauss : Ex {RQ} (gaussFam η c hc) idT int-gauss ≃ η
    mean-gauss = mk≃ 0# Is-0 (+-cong (trans (+-cong (member-shift η tr c hc (posT idT)) refl)
      (trans M.shifted-mean (+-cong refl (sym (member-shift η tr c hc (negT idT)))))) refl)
