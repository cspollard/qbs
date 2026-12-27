{-# OPTIONS --safe --without-K #-}

-- The exponential distribution with a positive rational rate: `Inference/ExpRateDist` at (a+1)/(b+1).
-- `Continuous/ExpRateMoment.Rat` gives the data `(l, c, μ, ν)`, with no relation between a and b (`DistRat`); in
-- particular every positive integer a+1 = (a+1)/1 is covered (`DistRat a 0`).
-- A module of its own so that each half stays within 2 GB of heap.
module QBS.Inference.ExpRateDistRat where

open import Data.Nat.Base using (ℕ)

open import QBS.Classical using (LEM₁)
open import QBS.Continuous.ExpRateMoment using (module ExpRateMoment)
open import QBS.Inference.ExpRateDist using (module ExpRateDist)

module ExpRateDistRat (lem₁ : LEM₁) where
  open ExpRateMoment lem₁ using (module Rat)
  open ExpRateDist lem₁ using (module Dist)

  -- the rate (a+1)/(b+1), for all a and b
  module DistRat (a b : ℕ) where
    open Rat a b using (ratL; ratC; ratLC; ratLμ; ratCν)
    open Dist ratL ratC a b ratLC ratLμ ratCν public
