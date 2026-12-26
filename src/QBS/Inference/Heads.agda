{-# OPTIONS --safe --without-K #-}

-- What an embedding is sufficient for, by what its head learns: data sets (plan 07, "What the head learns").  The
-- statements are types of `HeadsStatements`:
--   * `lik-++`, `lik-copies`: the likelihood of joined data is the product, that of m copies of zs is (lik zs)ᵐ;
--   * `monoid-pool`: a pool in a commutative monoid, with the size, is `Updatable`;
--   * `head-linked`: a head exact at every size ≥ N₀ gives equal likelihood ratios between `Joined` points;
--   * `posterior-head`, `profile-head`: the marginal posterior under π ⋉ ρ, and the profile likelihood ratio;
--   * `all-heads`: if all points are joined, the embedding is sufficient in every sense.
-- Route: across one link, X = xs ++ m·zs and Y = ys ++ m·zs still have equal embeddings, so `HeadsPeak.peak-ratio` applies
-- to lik xs, lik ys and lik zs; along a chain the positive finite values at the middle point cancel.  For the posterior,
-- `Nuisance.marginal-density` turns `SameMarginal` into equal posteriors of the marginal likelihoods under π, then
-- `HeadsPrior.full-head`; the profile is a supremum (`HeadsReduce.sup-sublinear`).  With all points joined,
-- `ratio-proportional`, then `joint-marginal`, `joint-profile`, and g xs p = lik xs p / lik xs p₀.
module QBS.Inference.Heads where

open import Algebra.Bundles using (CommutativeMonoid)
open import Data.List.Base using (List; []; _∷_; _++_; length; foldr)
open import Data.List.Properties using (length-++)
open import Data.Nat.Base using (ℕ; zero; suc; z≤n) renaming (_≤_ to _≤ℕ_; _+_ to _+ℕ_)
import Data.Nat.Properties as ℕP
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Bundles using (_⟨$⟩_)
open import Level using (Level)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive using (ε; _◅_)
open import Relation.Binary.PropositionalEquality.Core as ≡ using (_≡_)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Core
open import QBS.Limits using (_×Q_)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.LowerReals using (Cut)
open import QBS.Analysis.LowerInverse using (invC)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.RationalLemmas using (<-irrefl; ≃-refl)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Inference.CondIID using (module CondIID)
open import QBS.Inference.HeadsPeak using (module HeadsPeak)
open import QBS.Inference.HeadsPrior using (module HeadsPrior)
open import QBS.Inference.HeadsReduce using (module HeadsReduce)
open import QBS.Inference.Nuisance using (module Nuisance)
open import QBS.Inference.NuisanceProfile using (module NuisanceProfile)
open import QBS.Inference.NuisanceStatements using (module NuisanceStatements)
open import QBS.Inference.HeadsStatements using (module HeadsStatements)

module Heads (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁
    A = Lebesgue.A lem
  open OmegaSemiring A
    using ( _≈_; _*_; 1#; refl; sym; trans; *-cong; *-comm; *-assoc; *-identityˡ; *-identityʳ; setoid
          ; commutativeSemiring )
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:*_; _:=_)
  open Weights lem using (WQ; constW)
  open Bounded A using (Bnd; finite)
  open SignedLog lem₁ using (PosQ-one; PosQ-mul)
  open LebesgueShiftAlg lem using (bnd-rat)
  open SFinite lem using (module C; XW; TQ; ∫ᴹ)
  open C using (Pre)
  open SFiniteIncl lem using (ιPre)
  open SFiniteReweight lem using (reweightPre; mulH)
  open SFiniteNorm lem using (massP; massP-cong; normPre; ∫-normPre; inv-ok; inv-resp)
  open CondIID lem₁ using (jointM)
  open HeadsPeak lem₁ using (peak-ratio; Good; Often)
  open HeadsPrior lem₁ using (full-head; ratio-proportional)
  open HeadsReduce lem₁ using (integral-sublinear; sup-sublinear)
  open Nuisance lem₁ using (marg-at; marginal-density; joint-marginal)
  open NuisanceProfile lem₁ using (joint-profile)
  open NuisanceStatements lem₁
  open HeadsStatements lem₁
  open Hom

  private
    positive-mul : ∀ {x y} → Positive x → Positive y → Positive (x * y)
    positive-mul {x} {y} (px , bx) (py , by) = PosQ-mul {x} {y} px py , SubSemiring.Is-* finite bx by

    inverse : ∀ x → Positive x → Σ Cut (λ n → x * n ≈ 1#)
    inverse x (px , bx) = invC x , inv-ok x px (proj₁ (bnd-rat x bx) , λ m → <-irrefl ≃-refl (proj₂ (bnd-rat x bx) _ m))

    cancelᵖ : ∀ {x y z} → Positive z → x * z ≈ y * z → x ≈ y
    cancelᵖ {x} {y} {z} pz e = trans (sym (back x)) (trans (*-cong e refl) (back y))
      where
        i = inverse z pz
        back : ∀ w → (w * z) * proj₁ i ≈ w
        back w = trans (*-assoc w z _) (trans (*-cong refl (proj₂ i)) (*-identityʳ w))

    -- cross-ratios pass through a middle point
    through : ∀ {xp yp xr yr xq yq} → Positive (xr * yr) → xp * yr ≈ xr * yp → xr * yq ≈ xq * yr → xp * yq ≈ xq * yp
    through {xp} {yp} {xr} {yr} {xq} {yq} pos h g = cancelᵖ pos (begin
      (xp * yq) * (xr * yr)
        ≈⟨ solve 4 (λ a b c d → (a :* b) :* (c :* d) := (a :* d) :* (c :* b)) refl xp yq xr yr ⟩
      (xp * yr) * (xr * yq)  ≈⟨ *-cong h g ⟩
      (xr * yp) * (xq * yr)
        ≈⟨ solve 4 (λ c e f d → (c :* e) :* (f :* d) := (f :* e) :* (c :* d)) refl xr yp xq yr ⟩
      (xq * yp) * (xr * yr) ∎)
      where open SetoidReasoning setoid

  module _ {Θ Ψ : QBS S} where
    private
      ΘΨ = _×Q_ S Θ Ψ

    module _ {δ : Level} {D : Set δ} (L : D → Lik {Θ} {Ψ}) where

      private
        val : List D → Pt ΘΨ → Cut
        val xs p = map (lik {Θ} {Ψ} L xs) ⟨$⟩ p

      copies : ℕ → List D → List D
      copies zero zs = []
      copies (suc m) zs = zs ++ copies m zs

      lik-++ : ∀ xs ys p → val (xs ++ ys) p ≈ val xs p * val ys p
      lik-++ [] ys p = sym (*-identityˡ _)
      lik-++ (x ∷ xs) ys p = trans (*-cong refl (lik-++ xs ys p)) (sym (*-assoc _ _ _))

      lik-copies : ∀ m zs p → val (copies m zs) p ≈ map (pow {ΘΨ} m (lik {Θ} {Ψ} L zs)) ⟨$⟩ p
      lik-copies zero zs p = refl
      lik-copies (suc m) zs p = trans (lik-++ zs (copies m zs) p) (*-cong refl (lik-copies m zs p))

      length-copies : ∀ m (zs : List D) → 1 ≤ℕ length zs → m ≤ℕ length (copies m zs)
      length-copies zero zs h = z≤n
      length-copies (suc m) zs h = ≡.subst (suc m ≤ℕ_) (≡.sym (length-++ zs))
        (ℕP.+-mono-≤ h (length-copies m zs h))

      lik-with : ∀ xs m zs p → map (mulH {ΘΨ} (lik {Θ} {Ψ} L xs) (pow {ΘΨ} m (lik {Θ} {Ψ} L zs))) ⟨$⟩ p
        ≈ val (xs ++ copies m zs) p
      lik-with xs m zs p = trans (*-cong refl (sym (lik-copies m zs p))) (sym (lik-++ xs (copies m zs) p))

      monoid-pool : ∀ {c ℓ} (M : CommutativeMonoid c ℓ) (t : D → CommutativeMonoid.Carrier M) → MonoidPool {Θ} {Ψ} L M t
      monoid-pool M t = (λ h → proj₁ h) , λ {xs} {ys} zs h →
        ≡.trans (length-++ xs) (≡.trans (≡.cong (_+ℕ length zs) (proj₁ h)) (≡.sym (length-++ ys))) ,
        M.trans (pool-++ xs zs) (M.trans (M.∙-cong (proj₂ h) M.refl) (M.sym (pool-++ ys zs)))
        where
          module M = CommutativeMonoid M
          pool = foldr (λ x m → M._∙_ (t x) m) M.ε
          pool-++ : ∀ xs ys → M._≈_ (pool (xs ++ ys)) (M._∙_ (pool xs) (pool ys))
          pool-++ [] ys = M.sym (M.identityˡ _)
          pool-++ (x ∷ xs) ys = M.trans (M.∙-cong M.refl (pool-++ xs ys)) (M.sym (M.assoc _ _ _))

      private
        lik-positive : (∀ x p → Positive (map (L x) ⟨$⟩ p)) → ∀ xs p → Positive (val xs p)
        lik-positive pos [] p = PosQ-one , SubSemiring.Is-1 finite
        lik-positive pos (x ∷ xs) p = positive-mul (pos x p) (lik-positive pos xs p)

      module _ {r : Level} (R : List D → List D → Set r) (N₀ : ℕ) where

        private
          module Linked (up : Updatable {Θ} {Ψ} L R) (𝒩 : Nbhds {Θ} {Ψ}) (E : Elim {Θ} {Ψ})
              (sub : ∀ θ → Sublinear {Ψ} (E θ)) (reg : Regular {Θ} {Ψ} L 𝒩)
              (fin : ∀ xs θ → N₀ ≤ℕ length xs → Bnd (reduce E (lik {Θ} {Ψ} L xs) θ))
              (head : ∀ xs ys → R xs ys → N₀ ≤ℕ length xs →
                SameRatio (reduce E (lik {Θ} {Ψ} L xs)) (reduce E (lik {Θ} {Ψ} L ys))) where

            ℓ : List D → Lik {Θ} {Ψ}
            ℓ = lik {Θ} {Ψ} L

            -- E sees only the values of the likelihood
            same-values : ∀ (l l′ : Lik {Θ} {Ψ}) θ → (∀ p → map l ⟨$⟩ p ≈ map l′ ⟨$⟩ p) → reduce E l θ ≈ reduce E l′ θ
            same-values l l′ θ e = trans
              (proj₂ (sub θ) 1# (at {Θ} {Ψ} l′ θ) (at {Θ} {Ψ} l θ) (λ x → trans (e (θ , x)) (sym (*-identityˡ _))))
              (*-identityˡ _)

            long : ∀ xs zs → 1 ≤ℕ length zs → ∀ m → N₀ ≤ℕ m → N₀ ≤ℕ length (xs ++ copies m zs)
            long xs zs h m le = ℕP.≤-trans le (ℕP.≤-trans (length-copies m zs h)
              (≡.subst (length (copies m zs) ≤ℕ_) (≡.sym (length-++ xs)) (ℕP.m≤n+m _ (length xs))))

            eventually : ∀ xs zs → 1 ≤ℕ length zs → ∀ θ → EventuallyFinite {Θ} {Ψ} E (ℓ zs) (ℓ xs) θ
            eventually xs zs h θ = N₀ , λ m le → SubSemiring.Is-resp finite
              (sym (same-values (mulH {ΘΨ} (ℓ xs) (pow {ΘΨ} m (ℓ zs))) (ℓ (xs ++ copies m zs)) θ (lik-with xs m zs)))
              (fin (xs ++ copies m zs) θ (long xs zs h m le))

            eventually-one : ∀ zs → 1 ≤ℕ length zs → ∀ θ → EventuallyFinite {Θ} {Ψ} E (ℓ zs) (constW {ΘΨ} 1#) θ
            eventually-one zs h θ = eventually [] zs h θ

            good : ∀ xs ys zs → 1 ≤ℕ length zs → ∀ θ ψ → Peak {Θ} {Ψ} 𝒩 E (ℓ zs) (θ , ψ) →
              Good {Θ} {Ψ} 𝒩 E (ℓ xs) (ℓ ys) (ℓ zs) θ ψ
            good xs ys zs h θ ψ peak = peak , eventually-one zs h θ , side xs , side ys
              where
                side : ∀ us → ContinuousAt {Θ} {Ψ} 𝒩 (ℓ us) (θ , ψ) × Bnd (val us (θ , ψ)) ×
                  EventuallyFinite {Θ} {Ψ} E (ℓ zs) (ℓ us) θ
                side us = proj₂ reg us (θ , ψ) , proj₂ (lik-positive (proj₁ reg) us (θ , ψ)) , eventually us zs h θ

            often : ∀ xs ys → R xs ys → ∀ zs → 1 ≤ℕ length zs → ∀ θ₀ θ₁ →
              Often {Θ} {Ψ} E (ℓ xs) (ℓ ys) (ℓ zs) θ₀ θ₁
            often xs ys rel zs h θ₀ θ₁ M = M +ℕ N₀ , ℕP.m≤m+n M N₀ ,
              trans (*-cong (to xs θ₀) (to ys θ₁))
                (trans (head (xs ++ copies m zs) (ys ++ copies m zs) (proj₂ up (copies m zs) rel)
                  (long xs zs h m (ℕP.m≤n+m N₀ M)) θ₀ θ₁) (sym (*-cong (to xs θ₁) (to ys θ₀))))
              where
                m = M +ℕ N₀
                to : ∀ us θ → reduce E (mulH {ΘΨ} (ℓ us) (pow {ΘΨ} m (ℓ zs))) θ ≈ reduce E (ℓ (us ++ copies m zs)) θ
                to us θ = same-values (mulH {ΘΨ} (ℓ us) (pow {ΘΨ} m (ℓ zs))) (ℓ (us ++ copies m zs)) θ (lik-with us m zs)

            step : ∀ xs ys → R xs ys → ∀ p q → Link {Θ} {Ψ} L 𝒩 E p q → val xs p * val ys q ≈ val xs q * val ys p
            step xs ys rel (θ₀ , ψ₀) (θ₁ , ψ₁) (zs , h , peak₀ , peak₁) =
              peak-ratio {Θ} {Ψ} 𝒩 E sub (ℓ xs) (ℓ ys) (ℓ zs) θ₀ ψ₀ θ₁ ψ₁ (good xs ys zs h θ₀ ψ₀ peak₀)
                (good xs ys zs h θ₁ ψ₁ peak₁) (often xs ys rel zs h θ₀ θ₁)

            joined : ∀ xs ys → R xs ys → ∀ p q → Joined {Θ} {Ψ} L 𝒩 E p q → val xs p * val ys q ≈ val xs q * val ys p
            joined xs ys rel p .p ε = refl
            joined xs ys rel p q (_◅_ {j = m} link rest) = through {val xs p} {val ys p} {val xs m} {val ys m}
              (positive-mul (lik-positive (proj₁ reg) xs m) (lik-positive (proj₁ reg) ys m))
              (step xs ys rel p m link) (joined xs ys rel m q rest)

        head-linked : HeadLinked {Θ} {Ψ} L R N₀
        head-linked up 𝒩 E sub reg fin head = Linked.joined up 𝒩 E sub reg fin head

        private
          module Posterior (up : Updatable {Θ} {Ψ} L R) (π : Pre (XW Θ)) (ρ : Hom S Θ (TQ Ψ))
              (exact : ExactPosterior {Θ} {Ψ} L R N₀ π ρ) where
            ℓ : List D → Lik {Θ} {Ψ}
            ℓ = lik {Θ} {Ψ} L

            v : List D → Hom S Θ WQ
            v xs = marginalLik {Θ} {Ψ} ρ (ℓ xs)

            E : Elim {Θ} {Ψ}
            E = integralE {Θ} {Ψ} L R N₀ ρ

            at-θ : ∀ us θ → marg {Θ} {Ψ} ρ (ℓ us) θ ≈ reduce E (ℓ us) θ
            at-θ us θ = marg-at {Θ} {Ψ} ρ (ℓ us) θ

            finite-at : ∀ xs θ → N₀ ≤ℕ length xs → Bnd (reduce E (ℓ xs) θ)
            finite-at xs θ le = SubSemiring.Is-resp finite (at-θ xs θ) (proj₁ (proj₂ exact) xs θ le)

            μ = jointM {Θ} {Ψ} π ρ

            density : ∀ xs → massP {Θ} (marginalPosterior {Θ} {Ψ} μ (ℓ xs)) ≈ massP {Θ} (reweightPre {Θ} (v xs) π)
            density xs = massP-cong {Θ} {marginalPosterior {Θ} {Ψ} μ (ℓ xs)} {reweightPre {Θ} (v xs) π}
              (marginal-density {Θ} {Ψ} π ρ (ℓ xs))

            normalisable : ∀ xs → N₀ ≤ℕ length xs → Σ Cut (λ n → massP {Θ} (reweightPre {Θ} (v xs) π) * n ≈ 1#)
            normalisable xs le = proj₁ (proj₁ exact xs le) , inv-resp (density xs) (proj₂ (proj₁ exact xs le))

            -- a normalised reweighting of π is the normalised marginal posterior
            side : ∀ us k (h : massP {Θ} (reweightPre {Θ} (v us) π) * k ≈ 1#)
              (h′ : massP {Θ} (marginalPosterior {Θ} {Ψ} μ (ℓ us)) * k ≈ 1#) f →
              ∫ᴹ {Θ} (ιPre {Θ} (normPre {Θ} (reweightPre {Θ} (v us) π) k h)) f
              ≈ ∫ᴹ {Θ} (ιPre {Θ} (normPre {Θ} (marginalPosterior {Θ} {Ψ} μ (ℓ us)) k h′)) f
            side us k h h′ f = trans (∫-normPre {Θ} (reweightPre {Θ} (v us) π) k h f) (trans
              (*-cong refl (sym (marginal-density {Θ} {Ψ} π ρ (ℓ us) f)))
              (sym (∫-normPre {Θ} (marginalPosterior {Θ} {Ψ} μ (ℓ us)) k h′ f)))

            posteriors : ∀ xs ys → R xs ys → N₀ ≤ℕ length xs → SamePosterior {Θ} π (v xs) (v ys)
            posteriors xs ys rel le n n′ hn hn′ f = trans (side xs n hn hn₁ f) (trans
              (proj₂ (proj₂ (proj₂ exact)) xs ys rel le n n′ hn₁ hn₁′ f) (sym (side ys n′ hn′ hn₁′ f)))
              where
                hn₁ = inv-resp (sym (density xs)) hn
                hn₁′ = inv-resp (sym (density ys)) hn′

            ratio : ∀ xs ys → R xs ys → N₀ ≤ℕ length xs → SameRatio (reduce E (ℓ xs)) (reduce E (ℓ ys))
            ratio xs ys rel le θ₀ θ₁ = trans (*-cong (sym (at-θ xs θ₀)) (sym (at-θ ys θ₁)))
              (trans (full-head {Θ} π (v xs) (v ys) (normalisable xs le) (normalisable ys le′) (posteriors xs ys rel le)
                (λ θ → seen xs ys θ le le′) (λ θ → seen ys xs θ le′ le) θ₀ θ₁)
                (*-cong (at-θ xs θ₁) (at-θ ys θ₀)))
              where
                le′ = ≡.subst (N₀ ≤ℕ_) (proj₁ up rel) le
                seen = proj₁ (proj₂ (proj₂ exact))

        posterior-head : PosteriorHead {Θ} {Ψ} L R N₀
        posterior-head up 𝒩 π ρ reg exact =
          head-linked up 𝒩 E (λ θ → integral-sublinear {Ψ} (map ρ ⟨$⟩ θ)) reg finite-at ratio
          where open Posterior up π ρ exact

        profile-head : ProfileHead {Θ} {Ψ} L R N₀
        profile-head up 𝒩 E isSup reg (fin , same) = head-linked up 𝒩 E sub reg
          (λ xs θ le → fin xs (profile xs) θ le (is-profile xs))
          (λ xs ys rel le → same xs ys rel le (profile xs) (profile ys) (is-profile xs) (is-profile ys))
          where
            sub : ∀ θ → Sublinear {Ψ} (E θ)
            sub θ = proj₁ (proj₂ (sup-sublinear {Ψ}) (E θ) (isSup θ))
            profile : List D → Pt Θ → Cut
            profile xs θ = reduce E (lik {Θ} {Ψ} L xs) θ
            is-profile : ∀ xs → IsProfile {Θ} {Ψ} (lik {Θ} {Ψ} L xs) (profile xs)
            is-profile xs θ = isSup θ (at {Θ} {Ψ} (lik {Θ} {Ψ} L xs) θ)

        private
          -- likelihood ratios agree at all pairs of points; g xs p = lik xs p / lik xs p₀
          module Everywhere (p₀ : Pt ΘΨ) (pos : ∀ xs p → Positive (val xs p))
              (ratio : ∀ xs ys → R xs ys → SameRatio (val xs) (val ys)) where
            proportional : ∀ xs ys → R xs ys → Proportional {ΘΨ} (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys)
            proportional xs ys rel = ratio-proportional {ΘΨ} (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys) p₀ (pos xs p₀) (pos ys p₀)
              (ratio xs ys rel)

            i : ∀ xs → Σ Cut (λ n → val xs p₀ * n ≈ 1#)
            i xs = inverse (val xs p₀) (pos xs p₀)

            g : List D → Pt ΘΨ → Cut
            g xs p = val xs p * proj₁ (i xs)

            factor : ∀ xs p → val xs p ≈ g xs p * val xs p₀
            factor xs p = sym (trans (*-assoc _ _ _) (trans (*-cong refl (trans (*-comm _ _) (proj₂ (i xs)))) (*-identityʳ _)))

            g-same : ∀ xs ys → R xs ys → ∀ p → g xs p ≈ g ys p
            g-same xs ys rel p = cancelᵖ (positive-mul (pos xs p₀) (pos ys p₀)) (begin
              g xs p * (val xs p₀ * val ys p₀)   ≈⟨ sym (*-assoc _ _ _) ⟩
              (g xs p * val xs p₀) * val ys p₀   ≈⟨ *-cong (sym (factor xs p)) refl ⟩
              val xs p * val ys p₀               ≈⟨ ratio xs ys rel p p₀ ⟩
              val xs p₀ * val ys p               ≈⟨ *-cong refl (factor ys p) ⟩
              val xs p₀ * (g ys p * val ys p₀)
                ≈⟨ solve 3 (λ a b c → a :* (b :* c) := b :* (a :* c)) refl (val xs p₀) (g ys p) (val ys p₀) ⟩
              g ys p * (val xs p₀ * val ys p₀)   ∎)
              where open SetoidReasoning setoid

        -- equal likelihood ratios everywhere, from any source, are sufficiency in every sense
        ratio-sufficient : Pt ΘΨ → (∀ x p → Positive (map (L x) ⟨$⟩ p)) →
          (∀ xs ys → R xs ys → SameRatio (val xs) (val ys)) → SufficientEverySense {Θ} {Ψ} L R N₀
        ratio-sufficient p₀ pos ratio =
          (λ xs ys rel → proportional xs ys rel
             , joint-marginal {Θ} {Ψ} (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys) (proportional xs ys rel)
             , joint-profile {Θ} {Ψ} (lik {Θ} {Ψ} L xs) (lik {Θ} {Ψ} L ys) (proportional xs ys rel))
          , g , (λ xs → val xs p₀) , (λ {xs} {ys} → g-same xs ys) , factor
          where open Everywhere p₀ (lik-positive pos) ratio

        all-heads : AllHeads {Θ} {Ψ} L R N₀
        all-heads 𝒩 E p₀ reg suff joined = ratio-sufficient p₀ (proj₁ reg) (λ xs ys rel p q → suff xs ys rel p q (joined p q))
