{-# OPTIONS --safe --without-K #-}

-- When two samples have the same posterior under every prior, for an exponential family (plan 07, item 82).
-- The sample t : Fin N → Vec k (values of the statistic) has likelihood L(θ) = ∏ᵢ e^{⟨η(θ), tᵢ⟩ − A(θ)} (`likData`).
-- A prior is any s-finite measure μ on Θ, its posterior L · μ divided by the mass.  For samples t, t′ of the same size N:
--   * `SamePosterior μ t t′`: the posteriors under μ agree, whatever their normalisers;
--   * `SameContrast t t′`: ⟨η(θ₀) − η(θ₁), Σ t⟩ ≃ ⟨η(θ₀) − η(θ₁), Σ t′⟩ for all θ₀, θ₁, written without differences: the
--     log-likelihood ratios of any two parameters agree;  `same⇒Δη`, `Δη⇒same`: the form with the difference (`Δη`);
--   * `posterior⇒contrast`: SamePosterior for every two-point prior δ_θ₀ + δ_θ₁ (`pairPrior`) gives SameContrast;
--   * `contrast⇒posterior`: SameContrast gives SamePosterior for EVERY prior;
--   * `pairs-decide`: hence agreement under the two-point priors gives agreement under every prior.
-- So nothing is assumed of the family: where η does not separate parameters, no posterior does either.
-- Route: the posterior under δ_θ₀ + δ_θ₁ has the weights n L(θ₀), n L(θ₁) with sum 1.  If ηⱼ(θ₀) and ηⱼ(θ₁) differ for some
-- j, the test function e^{ηⱼ} separates the points, so equal posteriors have equal weights (`PosteriorContrastAlg.two-point`
-- in the field `SignedField`), hence L(θ₀) L′(θ₁) ≈ L′(θ₀) L(θ₁), and `expW-inj` takes logarithms.  If no ηⱼ differs the
-- contrasts are trivially equal.  Conversely L ≈ e^c L′ with c the difference at a fixed θ₀, and normalising removes e^c.
module QBS.Inference.PosteriorContrast where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Properties using (all?; ¬∀⟶∃¬)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Algebra.Bundles using (CommutativeRing)
open import Relation.Binary.Bundles using (Setoid)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Series using (module Series)
open import QBS.Analysis.LowerReals using (Cut; ⊕-inl; module _⊑_)
import QBS.Analysis.LowerInverse as LI
open import QBS.Analysis.RationalLemmas using (<-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedField using (module SignedField)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.InfAlg using (module InfAlg)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteSum using (module SFiniteSum)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamilyPost using (module ExpFamilyPost)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)
open import QBS.Inference.PosteriorContrastAlg using (module PosteriorContrastAlg; module RatioAlg)

module PosteriorContrast (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using ( _≈_; _≤_; _+_; _*_; 0#; 1#; refl; sym; trans; +-cong; +-comm; +-identityʳ; *-cong; *-comm; *-assoc
          ; *-identityˡ; zeroˡ; distribˡ; ≤-trans; ≤-reflexive )
  open RatioAlg (OmegaSemiring.commutativeSemiring A) using (ratio)
  module CutR = SetoidReasoning (OmegaSemiring.setoid A)
  open Series A using (∑ᶠ; ∑ᶠ-shift; ∑ᶠ-zero; ≤-+ˡ)
  open Weights lem using (WQ; constW)
  open Bounded A
    using ( Sg; Sgˢ; Bnd; nat; finite; signedRing; 0S; 1S; _≃_; mk≃; _+S_; _*S_; -S_; ι; ι-+; ι-*; ≃-refl; ≃-sym; ≃-trans
          ; +S-cong )
  open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
  module SgR = SetoidReasoning Sgˢ
  open SgLinAlg signedRing using (Vec; _≈V_; _·_)
  open ExpFamAlg signedRing using (sumV; scaleA)
  open ExpFamilyPostAlg signedRing using (expo)
  open PosteriorContrastAlg signedRing using (two-point-eq; diff-zero; drop-expo; shift-expo; trivial-contrast; contrast⇒dot; dot⇒contrast)
  open SignedLog lem₁ using (PosQ; logS; logP-cong; logN-cong)
  open SignedOrderTotal lem₁ using (_≃S?_; _≤S?_; _≤S_; _#S_; ≤S-antisym)
  open SignedField lem₁ using (#⇒invertibleS; ι-cong)
  open LebesgueShiftAlg lem using (bnd-rat)
  open InfAlg lem₁ using (cancel-bnd)
  open SignedTest lem₁ using (SgT; FinT; FinTs)
  open SFinite lem using (module C; XW; _≈ᴹ_; ∫ᴹ; ∫ᴹ-cong; ∫ᴹ-η)
  open C using (Pre)
  open SFiniteSum lem using (scalePre; ∫ᴹ-scale; sumPre; ∫ᴹ-sum)
  open SFiniteReweight lem using (reweightPre; mulH; ∫ᴹ-reweight)
  open SFiniteNorm lem using (normPre; massP; ∫-normPre; inv-unique; inv-resp; inv-ok)
  open SFiniteIncl lem using (ιPre)
  open Product lem using (cmul)
  open ExpWeight lem₁ using (expW; expWT; atSg; expW-cong; expW-+; expW-pos; expW-bnd; expW-fin; log-expW)
  open ExpFamilyPost lem₁ using (module Posteriors)
  open Hom

  private
    module R = CommutativeRing signedRing

  ----------------------------------------------------------------------------
  -- e^s determines s

  expW-inj : ∀ {s t} → expW s ≈ expW t → s ≃ t
  expW-inj {s} {t} e = ≃-trans (≃-sym (log-expW s)) (≃-trans
    (mk≃ 0# Is-0 (+-cong (+-cong (logP-cong e) (logN-cong (sym e))) refl)) (log-expW t))

  ----------------------------------------------------------------------------
  -- finite values as signed values

  private
    ≄⇒# : ∀ x y → (x ≃ y → ⊥) → x #S y
    ≄⇒# x y ne = pick (x ≤S? y) (y ≤S? x)
      where
        pick : Dec (x ≤S y) → Dec (y ≤S x) → x #S y
        pick (yes p) (yes q) = ⊥-elim (ne (≤S-antisym p q))
        pick (no p) _ = inj₂ p
        pick (yes _) (no q) = inj₁ q

    ι-inj : ∀ {a b} (ba : Bnd a) (bb : Bnd b) → ι ba ≃ ι bb → a ≈ b
    ι-inj {a} {b} ba bb (mk≃ k fk e) = cancel-bnd fk (begin
      k + a       ≈⟨ +-comm k a ⟩
      a + k       ≈⟨ +-cong (sym (+-identityʳ a)) refl ⟩
      a + 0# + k  ≈⟨ e ⟩
      b + 0# + k  ≈⟨ +-cong (+-identityʳ b) refl ⟩
      b + k       ≈⟨ +-comm b k ⟩
      k + b       ∎)
      where open CutR

    bnd-≤ : ∀ {a b} → a ≤ b → Bnd b → Bnd a
    bnd-≤ h (n , e) = n , ≤-trans h e

  private
    fst-bnd : ∀ {x y} → x + y ≈ 1# → Bnd x
    fst-bnd {x} {y} e = bnd-≤ (≤-trans ≤-+ˡ (≤-reflexive (trans (+-comm y x) e))) Is-1

    sum-ι : ∀ {x y} (bx : Bnd x) (by : Bnd y) → x + y ≈ 1# → ι bx +S ι by ≃ 1S
    sum-ι bx by e = ≃-trans {ι bx +S ι by} {ι (Is-+ bx by)} {1S} (≃-sym {ι (Is-+ bx by)} {ι bx +S ι by} (ι-+ bx by))
      (ι-cong (Is-+ bx by) Is-1 e)

    module _ {f g} (bf : Bnd f) (bg : Bnd g) where
      expand : ∀ {x y} (bx : Bnd x) (by : Bnd y) →
        ι bx *S ι bf +S ι by *S ι bg ≃ ι (Is-+ (Is-* bx bf) (Is-* by bg))
      expand bx by = ≃-trans {ι bx *S ι bf +S ι by *S ι bg} {ι (Is-* bx bf) +S ι (Is-* by bg)}
        {ι (Is-+ (Is-* bx bf) (Is-* by bg))}
        (+S-cong {ι bx *S ι bf} {ι (Is-* bx bf)} {ι by *S ι bg} {ι (Is-* by bg)}
          (≃-sym {ι (Is-* bx bf)} {ι bx *S ι bf} (ι-* bx bf)) (≃-sym {ι (Is-* by bg)} {ι by *S ι bg} (ι-* by bg)))
        (≃-sym {ι (Is-+ (Is-* bx bf) (Is-* by bg))} {ι (Is-* bx bf) +S ι (Is-* by bg)} (ι-+ (Is-* bx bf) (Is-* by bg)))

      same-mean : ∀ {a b a′ b′} (ba : Bnd a) (bb : Bnd b) (ba′ : Bnd a′) (bb′ : Bnd b′) →
        a * f + b * g ≈ a′ * f + b′ * g → ι ba *S ι bf +S ι bb *S ι bg ≃ ι ba′ *S ι bf +S ι bb′ *S ι bg
      same-mean ba bb ba′ bb′ h = ≃-trans {M} {I} {M′} (expand ba bb) (≃-trans {I} {I′} {M′}
        (ι-cong (Is-+ (Is-* ba bf) (Is-* bb bg)) (Is-+ (Is-* ba′ bf) (Is-* bb′ bg)) h) (≃-sym {M′} {I′} (expand ba′ bb′)))
        where
          I = ι (Is-+ (Is-* ba bf) (Is-* bb bg))
          I′ = ι (Is-+ (Is-* ba′ bf) (Is-* bb′ bg))
          M = ι ba *S ι bf +S ι bb *S ι bg
          M′ = ι ba′ *S ι bf +S ι bb′ *S ι bg

  -- two distributions (a, b) and (a′, b′) on two points, with equal means of a finite f that differs at the points
  two-point-weights : ∀ {a b a′ b′ f g} (bf : Bnd f) (bg : Bnd g) → (f ≈ g → ⊥) → a + b ≈ 1# → a′ + b′ ≈ 1# →
    a * f + b * g ≈ a′ * f + b′ * g → a ≈ a′
  two-point-weights {a} {b} {a′} {b′} {f} {g} bf bg ne s s′ h = ι-inj ba ba′ (two-point-eq (ι ba) (ι bb) (ι ba′) (ι bb′)
      (ι bf) (ι bg) (proj₁ inverse) (proj₂ inverse) (sum-ι ba bb s) (sum-ι ba′ bb′ s′)
      (same-mean bf bg ba bb ba′ bb′ h))
    where
      ba = fst-bnd s
      bb = fst-bnd (trans (+-comm b a) s)
      ba′ = fst-bnd s′
      bb′ = fst-bnd (trans (+-comm b′ a′) s′)
      inverse = #⇒invertibleS {ι bf +S -S ι bg}
        (≄⇒# (ι bf +S -S ι bg) 0S (λ e → ne (ι-inj bf bg (diff-zero (ι bf) (ι bg) e))))

  -- a sum of finite values, the first positive, is invertible (for arbitrary cuts, so that no exponential is unfolded)
  sum-inverse : ∀ x y → PosQ x → Bnd x → Bnd y → Σ Cut (λ n → (x + y) * n ≈ 1#)
  sum-inverse x y (q , 0<q , m) bx by = LI.invC (x + y) ,
    inv-ok (x + y) (q , 0<q , _⊑_.ap (⊕-inl x y) q m) (proj₁ below , λ m′ → <-irrefl ≃ℚ-refl (proj₂ below _ m′))
    where below = bnd-rat (x + y) (Is-+ bx by)

  ----------------------------------------------------------------------------
  -- the prior δ_x + δ_y

  module _ {X : QBS S} where
    private
      Pt = Setoid.Carrier (QBS.Carrier X)

      δ : Pt → Pre (XW X)
      δ x = C.ηPre {XW X} (1# , x)

      terms : Pt → Pt → ℕ → Pre (XW X)
      terms x y zero = δ x
      terms x y (suc zero) = δ y
      terms x y (suc (suc n)) = scalePre {X} 0# (δ x)

    pairPrior : Pt → Pt → Pre (XW X)
    pairPrior x y = sumPre {X} (terms x y)

    ∫-pairPrior : ∀ x y (f : Hom S X WQ) → ∫ᴹ {X} (pairPrior x y) f ≈ (map f ⟨$⟩ x) + (map f ⟨$⟩ y)
    ∫-pairPrior x y f = begin
      ∫ᴹ {X} (pairPrior x y) f                       ≈⟨ ∫ᴹ-sum {X} (terms x y) f ⟩
      ∑ᶠ a                                           ≈⟨ ∑ᶠ-shift a ⟩
      a 0 + ∑ᶠ (λ n → a (suc n))                     ≈⟨ +-cong refl (∑ᶠ-shift (λ n → a (suc n))) ⟩
      a 0 + (a 1 + ∑ᶠ (λ n → a (suc (suc n))))
        ≈⟨ +-cong (∫ᴹ-η {X} x f) (+-cong (∫ᴹ-η {X} y f)
             (∑ᶠ-zero (λ n → trans (∫ᴹ-scale {X} 0# (δ x) f) (zeroˡ _)))) ⟩
      (map f ⟨$⟩ x) + ((map f ⟨$⟩ y) + 0#)           ≈⟨ +-cong refl (+-identityʳ _) ⟩
      (map f ⟨$⟩ x) + (map f ⟨$⟩ y)                  ∎
      where open CutR
            a = λ n → ∫ᴹ {X} (terms x y n) f

    -- a pre-measure on X has a point of X
    point : Pre (XW X) → Pt
    point p = proj₂ (C.Pre.α p ⟨$⟩ C.r₀)

    -- proportional measures have the same normalisation
    norm-scale : ∀ (c : Cut) (p q : Pre (XW X)) → _≈ᴹ_ {X} p (scalePre {X} c q) →
      ∀ n m (hn : massP p * n ≈ 1#) (hm : massP q * m ≈ 1#) →
      _≈ᴹ_ {X} (ιPre (normPre p n hn)) (ιPre (normPre q m hm))
    norm-scale c p q h n m hn hm f = begin
      ∫ᴹ (ιPre (normPre p n hn)) f  ≈⟨ ∫-normPre p n hn f ⟩
      n * ∫ᴹ p f                    ≈⟨ *-cong refl (trans (h f) (∫ᴹ-scale {X} c q f)) ⟩
      n * (c * ∫ᴹ q f)              ≈⟨ sym (*-assoc n c _) ⟩
      (n * c) * ∫ᴹ q f              ≈⟨ *-cong (inv-unique {massP q} mc hm) refl ⟩
      m * ∫ᴹ q f                    ≈⟨ sym (∫-normPre q m hm f) ⟩
      ∫ᴹ (ιPre (normPre q m hm)) f  ∎
      where
        open CutR
        mc : massP q * (n * c) ≈ 1#
        mc = trans (*-comm _ _) (trans (*-assoc n c _) (trans (*-comm _ _)
          (trans (*-cong (sym (trans (h _) (∫ᴹ-scale {X} c q _))) refl) hn)))

    -- proportional densities give proportional measures
    reweight-scale : ∀ (c : Cut) (v w : Hom S X WQ) (p : Pre (XW X)) →
      (∀ x → map v ⟨$⟩ x ≈ c * (map w ⟨$⟩ x)) → _≈ᴹ_ {X} (reweightPre {X} v p) (scalePre {X} c (reweightPre {X} w p))
    reweight-scale c v w p e f = begin
      ∫ᴹ {X} (reweightPre {X} v p) f                      ≈⟨ ∫ᴹ-reweight {X} v p f ⟩
      ∫ᴹ {X} p (mulH {X} v f)                             ≈⟨ ∫ᴹ-cong {X} p {mulH {X} v f} {mulH {X} (constW {X} c) (mulH {X} w f)}
        (λ x → trans (*-cong (e x) refl) (*-assoc c _ _)) ⟩
      ∫ᴹ {X} p (mulH {X} (constW {X} c) (mulH {X} w f))   ≈⟨ cmul {X} p c (mulH {X} w f) ⟩
      c * ∫ᴹ {X} p (mulH {X} w f)                         ≈⟨ *-cong refl (sym (∫ᴹ-reweight {X} w p f)) ⟩
      c * ∫ᴹ {X} (reweightPre {X} w p) f                  ≈⟨ sym (∫ᴹ-scale {X} c (reweightPre {X} w p) f) ⟩
      ∫ᴹ {X} (scalePre {X} c (reweightPre {X} w p)) f     ∎
      where open CutR

  ----------------------------------------------------------------------------
  -- samples with the same posterior

  module _
      {Θ : QBS S}
      {k : ℕ}
      (η : Fin k → SgT Θ)
      (A-stat : SgT Θ)
      (finη : FinTs η)
      (finA : FinT A-stat) where

    private
      CarrierΘ = Setoid.Carrier (QBS.Carrier Θ)
      module P (μ : Pre (XW Θ)) = Posteriors {Θ} μ η A-stat finη finA

    -- the values η(θ)
    ηAt : CarrierΘ → Vec k
    ηAt θ j = atSg (η j) (finη j) θ

    -- the posterior of the sample t under the prior μ, not normalised
    posteriorOf : ∀ {N} → Pre (XW Θ) → (Fin N → Vec k) → Pre (XW Θ)
    posteriorOf μ t = reweightPre (P.likData μ t) μ

    SamePosterior : ∀ {N} → Pre (XW Θ) → (Fin N → Vec k) → (Fin N → Vec k) → Set₁
    SamePosterior μ t t′ = ∀ n n′ (hn : massP (posteriorOf μ t) * n ≈ 1#) (hn′ : massP (posteriorOf μ t′) * n′ ≈ 1#) →
      _≈ᴹ_ {Θ} (ιPre (normPre (posteriorOf μ t) n hn)) (ιPre (normPre (posteriorOf μ t′) n′ hn′))

    SameContrast : ∀ {N} → (Fin N → Vec k) → (Fin N → Vec k) → Set₁
    SameContrast t t′ = ∀ θ₀ θ₁ →
      sumV t · ηAt θ₀ +S sumV t′ · ηAt θ₁ ≃ sumV t′ · ηAt θ₀ +S sumV t · ηAt θ₁

    -- the difference of the parameters, for which the contrast is a dot product
    Δη : CarrierΘ → CarrierΘ → Vec k
    Δη θ₀ θ₁ j = ηAt θ₀ j +S -S ηAt θ₁ j

    same⇒Δη : ∀ {N} (t t′ : Fin N → Vec k) → SameContrast t t′ → ∀ θ₀ θ₁ → Δη θ₀ θ₁ · sumV t ≃ Δη θ₀ θ₁ · sumV t′
    same⇒Δη t t′ h θ₀ θ₁ = contrast⇒dot (sumV t) (sumV t′) (ηAt θ₀) (ηAt θ₁) (h θ₀ θ₁)

    Δη⇒same : ∀ {N} (t t′ : Fin N → Vec k) → (∀ θ₀ θ₁ → Δη θ₀ θ₁ · sumV t ≃ Δη θ₀ θ₁ · sumV t′) → SameContrast t t′
    Δη⇒same t t′ h θ₀ θ₁ = dot⇒contrast (sumV t) (sumV t′) (ηAt θ₀) (ηAt θ₁) (h θ₀ θ₁)

    private
      -- the exponent of the likelihood, ⟨Σ t, η(θ)⟩ − N A(θ)
      ex : ∀ {N} → (Fin N → Vec k) → CarrierΘ → Sg
      ex {N} t θ = expo (sumV t) N (ηAt θ) (atSg A-stat finA θ)

      lik-at : ∀ {N} μ (t : Fin N → Vec k) θ → map (P.likData μ t) ⟨$⟩ θ ≈ expW (ex t θ)
      lik-at {N} μ t θ = trans (P.likData-factor μ t θ) (P.priorWeight-at μ (sumV t) N θ)

    private
      -- likelihoods whose exponents differ by d are proportional
      lik-shift : ∀ {N} μ (t t′ : Fin N → Vec k) d θ → ex t θ ≃ d +S ex t′ θ →
        map (P.likData μ t) ⟨$⟩ θ ≈ expW d * (map (P.likData μ t′) ⟨$⟩ θ)
      lik-shift μ t t′ d θ h = trans (lik-at μ t θ) (trans (expW-cong {ex t θ} {d +S ex t′ θ} h)
        (trans (expW-+ d (ex t′ θ)) (*-cong refl (sym (lik-at μ t′ θ)))))

    contrast⇒posterior : ∀ {N} (t t′ : Fin N → Vec k) → SameContrast t t′ → ∀ μ → SamePosterior μ t t′
    contrast⇒posterior {N} t t′ h μ = norm-scale {Θ} (expW d) (posteriorOf μ t) (posteriorOf μ t′)
      (reweight-scale {Θ} (expW d) (P.likData μ t) (P.likData μ t′) μ (λ θ → lik-shift μ t t′ d θ
        (shift-expo N (sumV t) (sumV t′) (ηAt θ₀) (ηAt θ) (atSg A-stat finA θ) (h θ₀ θ))))
      where
        θ₀ = point {Θ} μ
        d = sumV t · ηAt θ₀ +S -S (sumV t′ · ηAt θ₀)

    private
      -- the posterior under δ_θ₀ + δ_θ₁
      module TwoPoint (θ₀ θ₁ : CarrierΘ) {N : ℕ} where
        μ : Pre (XW Θ)
        μ = pairPrior {Θ} θ₀ θ₁

        -- the likelihoods of a sample s at the two parameters, their sum, and its inverse
        l₀ l₁ inv : (Fin N → Vec k) → Cut
        l₀ s = expW (ex s θ₀)
        l₁ s = expW (ex s θ₁)
        inverse : ∀ s → Σ Cut (λ n → (l₀ s + l₁ s) * n ≈ 1#)
        inverse s = sum-inverse (l₀ s) (l₁ s) (expW-pos (ex s θ₀)) (expW-fin (ex s θ₀)) (expW-fin (ex s θ₁))
        inv s = proj₁ (inverse s)
        mass-inv : ∀ s → (l₀ s + l₁ s) * inv s ≈ 1#
        mass-inv s = proj₂ (inverse s)

        ∫-post : ∀ s f → ∫ᴹ {Θ} (posteriorOf μ s) f ≈ l₀ s * (map f ⟨$⟩ θ₀) + l₁ s * (map f ⟨$⟩ θ₁)
        ∫-post s f = trans (∫ᴹ-reweight {Θ} (P.likData μ s) μ f) (trans (∫-pairPrior {Θ} θ₀ θ₁ (mulH {Θ} (P.likData μ s) f))
          (+-cong (*-cong (lik-at μ s θ₀) refl) (*-cong (lik-at μ s θ₁) refl)))

        post-inv : ∀ s → massP (posteriorOf μ s) * inv s ≈ 1#
        post-inv s = inv-resp (sym (trans (∫-post s (constW {Θ} 1#)) (+-cong (*-one _) (*-one _)))) (mass-inv s)
          where *-one = λ x → trans (*-comm x 1#) (*-identityˡ x)

        weights-sum : ∀ s → inv s * l₀ s + inv s * l₁ s ≈ 1#
        weights-sum s = trans (sym (distribˡ (inv s) (l₀ s) (l₁ s))) (trans (*-comm _ _) (mass-inv s))

        mean : ∀ s f → ∫ᴹ (ιPre (normPre (posteriorOf μ s) (inv s) (post-inv s))) f
          ≈ (inv s * l₀ s) * (map f ⟨$⟩ θ₀) + (inv s * l₁ s) * (map f ⟨$⟩ θ₁)
        mean s f = trans (∫-normPre (posteriorOf μ s) (inv s) (post-inv s) f) (trans (*-cong refl (∫-post s f))
          (trans (distribˡ (inv s) _ _) (+-cong (sym (*-assoc _ _ _)) (sym (*-assoc _ _ _)))))

      -- two samples with the same such posterior
      module Pair (θ₀ θ₁ : CarrierΘ) {N : ℕ} (t t′ : Fin N → Vec k) (same : SamePosterior (pairPrior {Θ} θ₀ θ₁) t t′) where
        open TwoPoint θ₀ θ₁

        means : ∀ f → (inv t * l₀ t) * (map f ⟨$⟩ θ₀) + (inv t * l₁ t) * (map f ⟨$⟩ θ₁)
          ≈ (inv t′ * l₀ t′) * (map f ⟨$⟩ θ₀) + (inv t′ * l₁ t′) * (map f ⟨$⟩ θ₁)
        means f = trans (sym (mean t f))
          (trans (same (inv t) (inv t′) (post-inv t) (post-inv t′) f) (mean t′ f))

        -- ηⱼ separates θ₀ and θ₁
        separated : ∀ j → (ηAt θ₀ j ≃ ηAt θ₁ j → ⊥) → l₀ t * l₁ t′ ≈ l₀ t′ * l₁ t
        separated j ne = ratio (l₀ t + l₁ t) (inv t) (inv t′) (l₀ t) (l₁ t) (l₀ t′) (l₁ t′) (mass-inv t)
          (two-point-weights b₀ b₁ (λ e → ne (expW-inj e)) (weights-sum t) (weights-sum t′) m)
          (two-point-weights b₁ b₀ (λ e → ne (expW-inj (sym e))) (swap-sum t) (swap-sum t′)
            (trans (+-comm _ _) (trans m (+-comm _ _))))
          where
            b₀ = expW-fin (ηAt θ₀ j)
            b₁ = expW-fin (ηAt θ₁ j)
            swap-sum = λ s → trans (+-comm _ _) (weights-sum s)
            m = means (expWT (η j))

        logs : l₀ t * l₁ t′ ≈ l₀ t′ * l₁ t →
          sumV t · ηAt θ₀ +S sumV t′ · ηAt θ₁ ≃ sumV t′ · ηAt θ₀ +S sumV t · ηAt θ₁
        logs h = drop-expo N (sumV t) (sumV t′) (ηAt θ₀) (ηAt θ₁) (atSg A-stat finA θ₀) (atSg A-stat finA θ₁)
          (expW-inj {ex t θ₀ +S ex t′ θ₁} {ex t′ θ₀ +S ex t θ₁}
            (trans (expW-+ (ex t θ₀) (ex t′ θ₁)) (trans h (sym (expW-+ (ex t′ θ₀) (ex t θ₁))))))

    posterior⇒contrast : ∀ {N} (t t′ : Fin N → Vec k) →
      (∀ θ₀ θ₁ → SamePosterior (pairPrior {Θ} θ₀ θ₁) t t′) → SameContrast t t′
    posterior⇒contrast t t′ same θ₀ θ₁ = go (all? sameη?)
      where
        open Pair θ₀ θ₁ t t′ (same θ₀ θ₁)
        sameη? : ∀ j → Dec (ηAt θ₀ j ≃ ηAt θ₁ j)
        sameη? j = ηAt θ₀ j ≃S? ηAt θ₁ j

        go : Dec (∀ j → ηAt θ₀ j ≃ ηAt θ₁ j) → _
        go (yes e) = trivial-contrast (sumV t) (sumV t′) (ηAt θ₀) (ηAt θ₁) e
        go (no ne) = logs (separated (proj₁ differ) (proj₂ differ))
          where differ = ¬∀⟶∃¬ k _ sameη? ne

    -- the two-point priors decide for every prior
    pairs-decide : ∀ {N} (t t′ : Fin N → Vec k) →
      (∀ θ₀ θ₁ → SamePosterior (pairPrior {Θ} θ₀ θ₁) t t′) → ∀ μ → SamePosterior μ t t′
    pairs-decide t t′ h = contrast⇒posterior t t′ (posterior⇒contrast t t′ h)
