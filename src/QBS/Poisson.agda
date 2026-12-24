{-# OPTIONS --safe --without-K #-}

-- One import for Poisson processes, their likelihoods and their counts (plan 08, close; an index, no new results).
-- `open import QBS.Poisson` brings the vocabulary of quasi-Borel spaces (`QBS`, `Hom`, products, the random source
-- `S`), and `open Poisson lem₁` the names below, grouped by topic.  Two abbreviations are new: `Measureˢ X`, the
-- s-finite measures on X, and `Prob X`, the probability measures.  Arithmetic is not opened, since its names (`refl`,
-- `_+_`) clash with the standard library's: use `open Values using (…)` for [0,∞] and `open Signed using (…)` for
-- signed values.
-- Route: `open … public` only.  For the proofs see the module named above each group; `Example/PoissonModel` is a
-- worked use.
module QBS.Poisson where

open import QBS.Core public using (QBS; module QBS; Hom; module Hom; idH; _∘H_)
open import QBS.Limits public using (1Q; _×Q_; fstQ; sndQ; pairQ)
open import QBS.Classical public using (LEM₁; lemOf)
open import QBS.Category.Concrete public using (DiscQ; uncurryDisc)
open import QBS.Continuous.Sample public using (S)
open import QBS.Analysis.LowerReals public using (_⊑_)

open import QBS.BoolQ using (module BoolOn)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.Exp using (module Exp)
open import QBS.Analysis.FinProducts using (module FinProducts)
open import QBS.Analysis.NegExp using (module NegExp)
open import QBS.Analysis.NegExpAdd using (module NegExpAdd)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.Weights using (module Weights)
open import QBS.Continuous.SFinite using (module SFinite)
open import QBS.Continuous.SFiniteStrong using (module SFiniteStrong)
open import QBS.Continuous.SFiniteIncl using (module SFiniteIncl)
open import QBS.Continuous.SFiniteReweight using (module SFiniteReweight)
open import QBS.Continuous.SFiniteNorm using (module SFiniteNorm)
open import QBS.Continuous.FatouAux using (module FatouAux)
open import QBS.Continuous.SupTest using (module SupTest)
open import QBS.Continuous.Product using (module Product)
open import QBS.Continuous.FinProd using (module FinProd)
open import QBS.Continuous.IID using (module IID)
open import QBS.Continuous.Independence using (module Independence)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SignedExpect using (module SignedExpect)
open import QBS.Continuous.SignedVar using (module SignedVar)
open import QBS.Continuous.SignedCov using (module SignedCov)
open import QBS.Continuous.RealLine using (module RealLine)
open import QBS.Continuous.ListQ using (module ListQ)
open import QBS.Continuous.ListEntries using (module ListEntries)
open import QBS.Continuous.ListSplit using (module ListSplit)
open import QBS.Continuous.SumMeasure using (module SumMeasure)
open import QBS.Continuous.ExpMeasure using (module ExpMeasure)
open import QBS.Continuous.PoissonProcess using (module PoissonProcess)
open import QBS.Continuous.KernelScale using (module KernelScale)
open import QBS.Continuous.PoissonKernel using (module PoissonKernel)
open import QBS.Continuous.PoissonSplit using (module PoissonSplit)
open import QBS.Continuous.PoissonRestrict using (module PoissonRestrict)
open import QBS.Continuous.PoissonPartition using (module PoissonPartition)
open import QBS.Continuous.PoissonSuper using (module PoissonSuper)
open import QBS.Continuous.PoissonBins using (module PoissonBins)
open import QBS.Continuous.PoissonSum using (module PoissonSum)
open import QBS.Continuous.PoissonSelect using (module PoissonSelect)
open import QBS.Continuous.Campbell using (module Campbell)
open import QBS.Continuous.LogRat public using (rc)
open import QBS.Continuous.RationalSigned using (module RationalSigned)
open import QBS.Inference.PoissonLikelihood using (module PoissonLikelihood)
open import QBS.Inference.PoissonDist using (module PoissonDist)
open import QBS.Inference.PoissonBinned using (module PoissonBinned)

module Poisson (lem₁ : LEM₁) where

  -- [0,∞], not opened: `open Values using (_≈_; _*_; refl; …)`
  open Lebesgue (lemOf lem₁) public using (A)
  module Values = OmegaSemiring A
  open Exp A public using (pw; natE)
  open FinProducts A public using (∑ⁿ; ∏ᵛ; ∏ᵛ-cong; pw-cong; poisson-regroup)
  open NegExp (lemOf lem₁) public using (negExp; negExp-cong; negExp-zero)
  open NegExpAdd (lemOf lem₁) public using (negExp-⊕)

  -- spaces of values, tests, and their integrals
  open BoolOn S public using (BoolQ; trueQ; falseQ; ifQ)
  open Weights (lemOf lem₁) public using (WQ; constW)
  open RealLine lem₁ public using (RQ)
  open SFinite (lemOf lem₁) public using (XW; TQ; ∫ᴹ; ∫ᴹ-map; ∫ᴹ-cong; _≈ᴹ_; mapM; module C)
  open SFiniteStrong (lemOf lem₁) public using (fixH)
  open SFiniteReweight (lemOf lem₁) public using (mulH; reweightPre; ∫ᴹ-reweight)
  open FatouAux lem₁ public using (addX; ∫ᴹ-addX)
  open SupTest (lemOf lem₁) public using (∫ᴹ-monoX)
  open Product (lemOf lem₁) public using (cmul; prodPre)

  -- s-finite measures and probability measures on X; the inclusion, and the total mass
  Measureˢ Prob : QBS S → Set₁
  Measureˢ X = C.Pre (XW X)
  Prob X = C.Pre X

  open SFiniteIncl (lemOf lem₁) public using (ιPre)
  open SFiniteNorm (lemOf lem₁) public using (massP)

  -- finite products
  open FinProd lem₁ public using (ΠQ; tupleQ; prodT; prodⁿ; ∏ⁿ)
  open IID lem₁ public using (fⁿ; mapM-prodⁿ)
  open Independence lem₁ public using (Indep)

  -- finite sequences
  open ListQ lem₁ public
    using (Pow; ListQ; inj; nilH; consH; _++_; mapL; prodL; prodL-nil; prodL-cons; prodL-++; prodL-mapL; prodL-1)
  open ListEntries lem₁ public
    using (tupleL; prodL-tupleL; fromList; prodL-fromList; lengthL; entryL; lengthL-cong; lengthL-tupleL;
           entryL-tupleL; tupleL-entryL; lengthL-nil; lengthL-cons; lengthL-++; lengthL-fromList; lengthL-mapL)

  -- the process and its density
  open ExpMeasure lem₁ public
    using (fact⁻¹; layer; layer-∫; ∏-const; ExpM; ∫-ExpM; ExpM-cong; pow-density; ExpM-density; ExpM-map)
  open PoissonProcess lem₁ public using (PPP; PPP-∫; PPP-prob; PPPᵖ; ∫-PPPᵖ; PPP-map; L; PPP-likelihood)

  -- kernels, and the likelihood jointly in a parameter and the data
  open KernelScale lem₁ public using (_⊙_; ⊙-at)
  open PoissonKernel lem₁ public using (ExpK; ExpK-at; PPPK; PPPK-at; PPP-cong)
  open PoissonLikelihood lem₁ public
    using (massP-reweight; LK; LK-at; LK-value; PPP-likelihoodK; PPPK-likelihood; PPP-joint; likAt; likAt-at;
           posteriorPPP; bayesPPP)

  -- splitting by side, restriction, superposition
  open SumMeasure lem₁ public using (_⊕ᴹ_)
  open ListSplit lem₁ public using (part)
  open PoissonSplit lem₁ public using (ExpM-split; PPP-split)
  open PoissonRestrict lem₁ public
    using (notH; ind; restrict; filterL; filterL-in; filterL-out; PPP-restrict; PPP-filter; restrict-Indep₂)
  open PoissonSuper lem₁ public using (SymT; sumL-sym; prodL-sym; _+ᴹ_; ∫-+ᴹ; ExpM-super; PPP-super)

  -- keeping and relabelling the points
  open PoissonSelect lem₁ public
    using (keepˡ; selectL; selectL-nil; selectL-in; selectL-out; PPP-select-joint; PPP-select; onˡ; onʳ; selectM; restM;
           ∫-selectM; ∫-restM; select-⊕; PPP-selectM)

  -- the number of points
  open PoissonDist lem₁ public
    using (ℕQ; numQ; count; atQ; atQ-same; atQ-other; poissonW; PoissonM; ∫-PoissonM; PoissonM-at; Poisson;
           ∫-Poisson; count-law; count-prob; law-count; countS; massS; count-mean; count-var)

  -- counts in bins: for a map `c : X ⇒ FinQ k`, and for a disjoint family that covers the intensity
  open PoissonPartition lem₁ public
    using (FinQ; finQ; cell; cell-disjoint; cell-true; cell-covers; Disjoint; Covers; PPP-cells; cells-Indep)
  open PoissonBinned lem₁ public
    using (count-lengthL; binCounts; binMean; binMean-sum; binMean-reweight; countEvent; countEvent-own;
           counts-law-bins; counts-joint-bins; counts-Indep-bins)
  open PoissonDist lem₁ public using (counts; counts-law; counts-joint; counts-Indep)
  open PoissonBins lem₁ public using (∏ⁿ≈∏ᵛ; ∫-restrict-const; binOf; binCount; prodL-bins)

  -- sums over the points, and Campbell's formulas
  open PoissonSum lem₁ public using (sumL; sumL-nil; sumL-cons; sumL-++; PPP-sum₁; PPP-sum₂)
  open SignedTest lem₁ public using (SgT; fromW; _*T_)
  open SignedExpect lem₁ public using (Int; Ex)
  open SignedVar lem₁ public using (Int₂; Var)
  open SignedCov lem₁ public using (Cov)
  open Campbell lem₁ public
    using (sumT; sumT-Int; sumT-Int₂; campbell₁; campbell₂; campbell-var; wT; sqW; compound-mean; compound-cov)

  -- signed values (with `Signed.natE≈nat`), not opened, and the rationals among them
  module Signed = Bounded A
  open RationalSigned (lemOf lem₁) public
    using (rc-⊕-sub; rc-⊗ˡ; ratS; ratℚ; ratℚ-0; ratℚ-1; ratℚ-+; ratℚ-neg; ratℚ-*; ratℚ-mono; ratℚ-reflect; ratℚ-injective)
