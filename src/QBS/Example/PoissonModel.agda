{-# OPTIONS --safe --without-K #-}

-- A counting experiment, unbinned and binned (plan 08, close).  Events are points of a space X.  Signal and
-- background have densities `s` and `b` against an s-finite base measure ρ, the parameter θ sets the signal strength
-- `m θ`, and the events are a Poisson process of intensity g(θ , x) · ρ(dx), where g(θ , x) = m(θ) s(x) + b(x).
-- With S = ∫ s dρ and B = ∫ b dρ:
--   * unbinned: the likelihood `likelihood = LK g ρ` is a morphism of θ and the data, with value
--     e^{−(m(θ) S + B)} ∏ⱼ (m(θ) s(xⱼ) + b(xⱼ)) at θ and x₁ … xₙ (`likelihood-at`); it is a density of the process
--     against `ExpM ρ` (`density`); and Bayes' rule at fixed data (`bayes-rule`);
--   * binned, for `c : X ⇒ FinQ k`: with Sᵢ, Bᵢ the integrals of s, b over bin i, the expected count in bin i is
--     m(θ) Sᵢ + Bᵢ (`bin-mean`) and the joint probability of the counts is the product of the Poisson weights at
--     those means (`binned-joint`);
--   * the two together: if g(θ , ·) is constant on each bin, then the probability of the bin counts of the data xs is
--     `likelihood (θ , xs) · binFactor xs`, with `binFactor xs = ∏ᵢ ρ(bin i)^nᵢ / nᵢ!` (`binned-unbinned`).  The
--     factor does not depend on θ, so where it is neither 0 nor ∞ the two likelihoods carry the same information:
--     binning loses nothing for such a model.  The identity holds as it stands at 0 and ∞ (0 · ∞ = 0, x⁰ = 1).
-- Route: `likelihood-at` from `PoissonLikelihood.LK-at` and linearity; `density` and `bayes-rule` are
-- `PPP-likelihoodK` and `bayesPPP`; `binned-joint` is `PoissonBinned.counts-joint-bins`; `binned-unbinned` from
-- `FinProducts.poisson-regroup`, `PoissonBinned.binMean-sum`, `PoissonBins.prodL-bins` and `NegExpAdd.negExp-⊕`.
-- Everything from the library comes through the one import `QBS.Poisson`.
module QBS.Example.PoissonModel where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (_,_)
open import Function.Bundles using (_⟨$⟩_)
open import Relation.Binary.PropositionalEquality.Core using (cong) renaming (sym to ≡-sym)
open import Relation.Binary.Bundles using (Setoid)
import Relation.Binary.Reasoning.Setoid as SetoidReasoning

open import QBS.Poisson

module PoissonModel (lem₁ : LEM₁) where
  open Poisson lem₁
  open Values using (_≈_; _+_; _*_; 1#; refl; sym; trans; +-cong; *-cong; setoid) renaming (Carrier to ∣A∣)
  open SetoidReasoning setoid
  open QBS
  open Hom

  module Model {Θ X : QBS S} (m : Hom S Θ WQ) (ρ : C.Pre (XW X)) (s b : Hom S X WQ) where

    -- the intensity g(θ , x) = m(θ) s(x) + b(x), one morphism on Θ × X
    g : Hom S (_×Q_ S Θ X) WQ
    g = addX (mulH (_∘H_ S m (fstQ S)) (_∘H_ S s (sndQ S))) (_∘H_ S b (sndQ S))

    strength : ∣ Θ ∣ → ∣A∣
    strength θ = map m ⟨$⟩ θ

    -- g(θ , ·), and the measure g(θ , ·) · ρ
    gθ : ∣ Θ ∣ → Hom S X WQ
    gθ θ = fixH {Θ} {X} θ g

    intensity : ∣ Θ ∣ → C.Pre (XW X)
    intensity θ = reweightPre {X} (gθ θ) ρ

    -- the total signal and background
    Sig Bkg : ∣A∣
    Sig = ∫ᴹ {X} ρ s
    Bkg = ∫ᴹ {X} ρ b

    -- linearity in the two components, over any measure
    ∫-g : ∀ θ (ν : C.Pre (XW X)) → ∫ᴹ {X} ν (gθ θ) ≈ strength θ * ∫ᴹ {X} ν s + ∫ᴹ {X} ν b
    ∫-g θ ν = begin
      ∫ᴹ {X} ν (gθ θ)                      ≈⟨ ∫ᴹ-cong {X} ν {gθ θ} {addX ms b} (λ _ → refl) ⟩
      ∫ᴹ {X} ν (addX ms b)                 ≈⟨ ∫ᴹ-addX {X} ν ms b ⟩
      ∫ᴹ {X} ν ms + ∫ᴹ {X} ν b             ≈⟨ +-cong (cmul ν (strength θ) s) refl ⟩
      strength θ * ∫ᴹ {X} ν s + ∫ᴹ {X} ν b ∎
      where ms = mulH {X} (constW {X} (strength θ)) s

    -- the expected number of events
    expected : ∀ θ → massP {X} (intensity θ) ≈ strength θ * Sig + Bkg
    expected θ = trans (massP-reweight (gθ θ) ρ) (∫-g θ ρ)

    ----------------------------------------------------------------------------
    -- unbinned

    likelihood : Hom S (_×Q_ S Θ (ListQ X)) WQ
    likelihood = LK g ρ

    -- `LK` is abstract: `LK-at` gives its value at θ and a sequence
    likelihood-seq : ∀ θ xs →
      map likelihood ⟨$⟩ (θ , xs) ≈ negExp (strength θ * Sig + Bkg) * (map (prodL (gθ θ)) ⟨$⟩ xs)
    likelihood-seq θ xs = trans (LK-at g ρ θ xs) (*-cong (negExp-cong (expected θ)) refl)

    -- the same at events x₀ … x_{n−1}, written out
    likelihood-at : ∀ θ n (x : Fin n → ∣ X ∣) → map likelihood ⟨$⟩ (θ , tupleL n x) ≈
      negExp (strength θ * Sig + Bkg) * ∏ⁿ n (λ j → strength θ * (map s ⟨$⟩ x j) + (map b ⟨$⟩ x j))
    likelihood-at θ n x = trans (likelihood-seq θ (tupleL n x)) (*-cong refl (prodL-tupleL (gθ θ) n x))

    -- the likelihood is the density of the process against `ExpM ρ`, at every θ
    density : ∀ θ → _≈ᴹ_ {ListQ X} (PPP (intensity θ))
      (reweightPre {ListQ X} (fixH {Θ} {ListQ X} θ likelihood) (ExpM ρ))
    density θ = PPP-likelihoodK g ρ θ

    -- Bayes' rule at fixed data xs, for a prior p and the inverse n of the evidence
    module Posterior (xs : ∣ ListQ X ∣) (p : C.Pre Θ) (n : ∣A∣)
      (h : ∫ᴹ {Θ} (ιPre {Θ} p) (likAt g ρ xs) * n ≈ 1#) where

      posterior : C.Pre Θ
      posterior = posteriorPPP g ρ xs p n h

      bayes-rule : ∀ (f : Hom S Θ WQ) →
        ∫ᴹ {Θ} (ιPre {Θ} posterior) f ≈ n * ∫ᴹ {Θ} (ιPre {Θ} p) (mulH {Θ} (likAt g ρ xs) f)
      bayes-rule f = bayesPPP g ρ xs p n h f

    ----------------------------------------------------------------------------
    -- binned

    module Binned {k : ℕ} (c : Hom S X (FinQ k)) where

      -- the i-th bin, and the integrals of s and b over it
      bin : Fin k → Hom S X BoolQ
      bin = cell c

      Sᵢ Bᵢ : Fin k → ∣A∣
      Sᵢ i = ∫ᴹ {X} (restrict (bin i) ρ) s
      Bᵢ i = ∫ᴹ {X} (restrict (bin i) ρ) b

      -- the expected count in bin i
      binMass : ∣ Θ ∣ → Fin k → ∣A∣
      binMass θ = binMean c (intensity θ)

      bin-mean : ∀ θ i → binMass θ i ≈ strength θ * Sᵢ i + Bᵢ i
      bin-mean θ i = trans (binMean-reweight c (gθ θ) ρ i) (∫-g θ (restrict (bin i) ρ))

      -- the indicator of the event "there are nᵢ events in bin i, for every i"
      binEvent : (Fin k → ℕ) → Hom S (ListQ X) WQ
      binEvent = countEvent c

      -- the data lie in the event of their own counts
      binEvent-own : ∀ xs → map (binEvent (λ i → binCount c i xs)) ⟨$⟩ xs ≈ 1#
      binEvent-own = countEvent-own c

      binned-joint : ∀ θ (ns : Fin k → ℕ) → ∫ᴹ {ListQ X} (PPP (intensity θ)) (binEvent ns) ≈
        ∏ⁿ k (λ i → poissonW (strength θ * Sᵢ i + Bᵢ i) (ns i))
      binned-joint θ ns = begin
        ∫ᴹ {ListQ X} (PPP (intensity θ)) (binEvent ns)    ≈⟨ joint ⟩
        ∏ⁿ k (λ i → poissonW (binMass θ i) (ns i))        ≈⟨ ∏ⁿ≈∏ᵛ k _ ⟩
        ∏ᵛ k (λ i → poissonW (binMass θ i) (ns i))
          ≈⟨ ∏ᵛ-cong k (λ i → poisson-cong (ns i) (bin-mean θ i)) ⟩
        ∏ᵛ k (λ i → poissonW (strength θ * Sᵢ i + Bᵢ i) (ns i))  ≈⟨ sym (∏ⁿ≈∏ᵛ k _) ⟩
        ∏ⁿ k (λ i → poissonW (strength θ * Sᵢ i + Bᵢ i) (ns i)) ∎
        where
          joint = counts-joint-bins c (intensity θ) ns
          poisson-cong : ∀ n {l l′} → l ≈ l′ → poissonW l n ≈ poissonW l′ n
          poisson-cong n e = *-cong (negExp-cong e) (*-cong refl (pw-cong n e))

      --------------------------------------------------------------------------
      -- binned against unbinned, for an intensity that is constant on each bin

      -- ρ(bin i), the counts of the data, and the factor ∏ᵢ rᵢ^nᵢ / nᵢ!, free of θ
      r : Fin k → ∣A∣
      r i = massP {X} (restrict (bin i) ρ)

      countsOf : ∣ ListQ X ∣ → Fin k → ℕ
      countsOf xs i = binCount c i xs

      binFactor : ∣ ListQ X ∣ → ∣A∣
      binFactor xs = ∏ⁿ k (λ i → pw (r i) (countsOf xs i) * fact⁻¹ (countsOf xs i))

      module Constant (θ : ∣ Θ ∣) (γ : Fin k → ∣A∣) (const : ∀ x → map g ⟨$⟩ (θ , x) ≈ γ (binOf c x)) where

        private
          -- a point of bin i has intensity γᵢ
          on-bin : ∀ i x → Setoid._≈_ (Carrier BoolQ) (map (bin i) ⟨$⟩ x) trueQ → map (gθ θ) ⟨$⟩ x ≈ γ i
          on-bin i x e = trans (const x)
            (Setoid.reflexive setoid (cong γ (≡-sym (cell-disjoint c x i (binOf c x) e (cell-true c x)))))

        binMass-const : ∀ i → binMass θ i ≈ γ i * r i
        binMass-const i = trans (binMean-reweight c (gθ θ) ρ i)
          (∫-restrict-const (bin i) (gθ θ) (γ i) (on-bin i) ρ)

        private
          -- e^{−∑ᵢ lᵢ} ∏ᵢ γᵢ^nᵢ is the unbinned likelihood
          to-likelihood : ∀ xs →
            negExp (∑ⁿ k (binMass θ)) * ∏ᵛ k (λ i → pw (γ i) (countsOf xs i)) ≈ map likelihood ⟨$⟩ (θ , xs)
          to-likelihood xs = trans
            (*-cong (negExp-cong (sym (binMean-sum c (intensity θ))))
              (sym (prodL-bins c (gθ θ) γ const xs)))
            (sym (LK-at g ρ θ xs))

        binned-unbinned : ∀ xs → ∫ᴹ {ListQ X} (PPP (intensity θ)) (binEvent (countsOf xs)) ≈
          (map likelihood ⟨$⟩ (θ , xs)) * binFactor xs
        binned-unbinned xs = begin
          ∫ᴹ {ListQ X} (PPP (intensity θ)) (binEvent ns)    ≈⟨ joint ⟩
          ∏ⁿ k (λ i → poissonW (binMass θ i) (ns i))        ≈⟨ ∏ⁿ≈∏ᵛ k _ ⟩
          ∏ᵛ k (λ i → poissonW (binMass θ i) (ns i))
            ≈⟨ poisson-regroup negExp negExp-cong negExp-zero negExp-⊕ k (binMass θ) γ r (λ i → fact⁻¹ (ns i)) ns
                 binMass-const ⟩
          (negExp (∑ⁿ k (binMass θ)) * ∏ᵛ k (λ i → pw (γ i) (ns i))) * ∏ᵛ k (λ i → pw (r i) (ns i) * fact⁻¹ (ns i))
            ≈⟨ *-cong (to-likelihood xs) (sym (∏ⁿ≈∏ᵛ k _)) ⟩
          (map likelihood ⟨$⟩ (θ , xs)) * binFactor xs ∎
          where
            ns = countsOf xs
            joint = counts-joint-bins c (intensity θ) ns
