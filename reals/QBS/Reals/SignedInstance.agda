{-# OPTIONS --safe --without-K #-}

-- The signed values over the lower reals are an Archimedean ordered Heyting field with a pseudo-ordered lattice, in the
-- sense of `agda-reals` (`Data.Real.Abstract`): `isOrderedHeytingField`, `isPseudoOrderedLattice`, `isArchimedean`.
-- This makes the analysis over an abstract field there, such as Bernstein's theorem, available at `Sg`.
-- Route: the fields of the records are the lemmas of `SignedOrderTotal`, `SignedLattice` and `SignedField`.
-- Plan 07, item 81.  This module is outside `src/`, so that `qbs` itself does not need `agda-reals`.
module QBS.Reals.SignedInstance where

open import Relation.Binary.Structures using (IsStrictPartialOrder)
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)
open import QBS.Continuous.SignedLattice using (module SignedLattice)
open import QBS.Continuous.SignedField using (module SignedField)

module SignedInstance (lem₁ : LEM₁) where
  open Lebesgue (lemOf lem₁) using (A)
  open Bounded A using (_≃_; _+S_; _*S_; -S_; 0S; 1S; isCommutativeRing)
  open SignedOrderTotal lem₁ using (_<S_; _#S_; <S-resp-≃; <S-asym; <S-cotrans; <S-tight; #S⇔<S⊎>; 0<1S; +S-mono-<;
    <S-isStrictPartialOrder)
  open SignedLattice lem₁ using (maxS; minS; maxS-cong; minS-cong; x≤maxS; y≤maxS; maxS-<-split; minS≤x; minS≤y;
    minS-<-split)
  open SignedField lem₁ using (*S-pos; #⇒invertibleS; invertible⇒#S; archimedeanS)

  open import Data.Real.Abstract.Order.Structures _≃_ using (IsPseudoOrder)
  open import Data.Real.Abstract.Field.Structures _≃_ using (IsOrderedHeytingField)
  open import Data.Real.Abstract.Lattice.Structures _≃_ using (IsPseudoOrderedLattice)
  open import Data.Real.Abstract.Archimedean using (IsArchimedean)

  isPseudoOrder : IsPseudoOrder _<S_
  isPseudoOrder = record
    { isEquivalence = IsStrictPartialOrder.isEquivalence <S-isStrictPartialOrder
    ; <-resp-≈ = <S-resp-≃ ; asym = <S-asym ; cotrans = <S-cotrans ; ≤-antisym = <S-tight }

  isOrderedHeytingField : IsOrderedHeytingField _#S_ _+S_ _*S_ -S_ 0S 1S _<S_
  isOrderedHeytingField = record
    { isCommutativeRing = isCommutativeRing
    ; isApartnessPseudoOrder = record { isPseudoOrder = isPseudoOrder ; #⇔<⊎> = #S⇔<S⊎> }
    ; 0<1 = 0<1S ; +-mono-< = +S-mono-< ; *-pos = *S-pos
    ; #⇒invertible = #⇒invertibleS ; invertible⇒# = invertible⇒#S }

  isPseudoOrderedLattice : IsPseudoOrderedLattice _<S_ maxS minS
  isPseudoOrderedLattice = record
    { isPseudoOrder = isPseudoOrder ; ⊔-cong = maxS-cong ; ⊓-cong = minS-cong
    ; x≤x⊔y = x≤maxS ; y≤x⊔y = y≤maxS ; ⊔-<-split = maxS-<-split
    ; x⊓y≤x = minS≤x ; x⊓y≤y = minS≤y ; ⊓-<-split = minS-<-split }

  isArchimedean : IsArchimedean isOrderedHeytingField
  isArchimedean = record { archimedean = archimedeanS }
