{-# OPTIONS --safe --without-K #-}

-- Signed values over the lower reals: positive products, inverses and the Archimedean property (the field part of an
-- ordered Heyting field; `0<1S` and `+S-mono-<` are in `SignedOrderTotal`).
--   * `nonneg-rep`, `pos-rep`: x ≥ 0 is ι d for a bounded cut d, and x > 0 when d has a positive rational element
--     (`ι-pos` is the converse);
--   * `*S-pos`, through the representation `PosRep` of a positive value;
--   * `#⇒invertibleS` : x #S 0S → Inverse x (that is, Σ y, x *S y ≃ 1S), and `invertible⇒#S` : x *S y ≃ 1S → x #S 0S;
--   * `fromℕS n = n × 1S` and `archimedeanS` : ∀ x → Σ n, x <S fromℕS n.
-- Route: for x ≥ 0 the parts satisfy neg x ≤ pos x, and d = pos x ∸ neg x (`Monus`).  A d without a positive element is
-- below 0.  Products by `ι-*` and `SignedLog.PosQ-mul`; the inverse of ι d is ι (recC d), by `ExpFamilyRate.recC-bnd` and
-- `mul-recC`, and x < 0 reduces to −x.  Conversely, x neither below nor above 0 is 0, so 1 ≃ 0.  Archimedean: the bound
-- m of pos x gives x ≤ fromℕS m < fromℕS (m + 1).  Plan 07, item 81.
module QBS.Continuous.SignedField where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Product.Base using (Σ-syntax; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
open import Algebra.Bundles using (CommutativeRing; RawSemiring)
import Algebra.Definitions.RawSemiring as RawSemiringDefs
import Algebra.Properties.Ring as RingProperties
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)

open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Omega using (module OmegaSemiring)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.Signed using (SubSemiring)
open import QBS.Analysis.LowerReals using (Cut; module Cut; mk⊑; module _⊑_)
open import QBS.Analysis.RationalLemmas using (neg-or-nonneg; ≤-<-trans; <-trans; <-irrefl) renaming (≃-refl to ≃ℚ-refl)
open import QBS.Continuous.LogRecip using (recC)
open import QBS.Continuous.Monus using (module Monus)
open import QBS.Continuous.MonusAlg using (module MonusAlg)
open import QBS.Continuous.SignedLog using (module SignedLog)
open import QBS.Continuous.LebesgueShiftAlg using (module LebesgueShiftAlg)
open import QBS.Continuous.ExpFamilyRate using (module ExpFamilyRate)
open import QBS.Continuous.SignedOrderTotal using (module SignedOrderTotal)

open Cut using (mem; down; open′)
open _⊑_ using (ap)

module SignedField (lem₁ : LEM₁) where
  private
    lem = lemOf lem₁

  open Lebesgue lem using (A)
  open OmegaSemiring A using (_≈_; _≤_; _+_; _*_; 0#; 1#; +-comm; +-identityʳ; ≤-trans; ≤-reflexive; +-mono; ≤-refl;
    0-least) renaming (refl to reflᴬ; sym to symᴬ; trans to transᴬ; +-cong to +-congᴬ)
  open Bounded A using (Bnd; nat; finite; Sg; _−_[_,_]; _≃_; mk≃; _+S_; _*S_; -S_; 0S; 1S; ι; ι-+; ι-*; ≃-refl; ≃-sym;
    ≃-trans; +S-cong; *S-cong; *S-congˡ; +S-inverseʳ; +S-identityˡ; signedRing)
  open SubSemiring finite using (Is-0; Is-1; Is-+; Is-*)
  open SignedOrderTotal lem₁ using (_≤S_; _<S_; _#S_; _≤S?_; ≤S-intro; ≤S-cancel; ≤S-total; ≤S-antisym; ≃⇒≤S;
    ≤S-resp; <S-resp-≃; ≤S-<S-trans; 0<1S; +S-mono-<)
  open Monus lem₁ using (monus; monus-add)
  open MonusAlg lem₁ using (monus-le; rat-bnd)
  open LebesgueShiftAlg lem using (bnd-rat)
  open SignedLog lem₁ using (PosQ; PosQ-mul)
  open ExpFamilyRate lem₁ using (recC-bnd; mul-recC)
  open Sg

  private
    module R = CommutativeRing signedRing
    module RP = RingProperties R.ring

    rawSemiring : RawSemiring _ _
    rawSemiring = record { Carrier = Sg ; _≈_ = _≃_ ; _+_ = _+S_ ; _*_ = _*S_ ; 0# = 0S ; 1# = 1S }

  open RawSemiringDefs rawSemiring using (_×_)

  ----------------------------------------------------------------------------
  -- the embedded finite values

  ι-cong : ∀ {a b} (ba : Bnd a) (bb : Bnd b) → a ≈ b → ι ba ≃ ι bb
  ι-cong ba bb e = mk≃ 0# Is-0 (+-congᴬ (+-congᴬ e reflᴬ) reflᴬ)

  nonneg-rep : ∀ {x} → 0S ≤S x → Σ[ d ∈ Cut ] Σ[ bd ∈ Bnd d ] x ≃ ι bd
  nonneg-rep {x} h = d , bd , mk≃ 0# Is-0 (+-congᴬ eq reflᴬ)
    where
      le : neg x ≤ pos x
      le = ≤-trans (≤-reflexive (symᴬ (transᴬ (+-comm 0# (neg x)) (+-identityʳ (neg x)))))
        (≤-trans (≤S-cancel h) (≤-reflexive (+-identityʳ (pos x))))
      d = monus (pos x) (neg x)
      bd : Bnd d
      bd = proj₁ (pos-fin x) , ≤-trans (monus-le (pos x) (neg x) (neg-fin x)) (proj₂ (pos-fin x))
      eq : pos x + 0# ≈ d + neg x
      eq = transᴬ (+-identityʳ (pos x)) (transᴬ (symᴬ (monus-add (pos x) (neg x) (neg-fin x) le)) (+-comm (neg x) d))

  private
    -- a cut without a positive element is below 0
    no-pos : ∀ d → (PosQ d → ⊥) → d ≤ 0#
    no-pos d np = mk⊑ (λ q m → go q m (neg-or-nonneg q))
      where
        go : ∀ q → mem d q → _ → mem 0# q
        go q m (inj₁ q<0) = q<0
        go q m (inj₂ 0≤q) with open′ d m
        ... | q′ , q<q′ , m′ = ⊥-elim (np (q′ , ≤-<-trans 0≤q q<q′ , m′))

    ι≤0 : ∀ {d} (bd : Bnd d) → d ≤ 0# → ι bd ≤S 0S
    ι≤0 bd le = ≤S-intro (+-mono le ≤-refl)

  ι-pos : ∀ {d} (bd : Bnd d) → PosQ d → 0S <S ι bd
  ι-pos {d} bd (s , 0<s , ms) le = <-irrefl ≃ℚ-refl (<-trans 0<s (ap d≤0 s ms))
    where
      d≤0 : d ≤ 0#
      d≤0 = ≤-trans (≤-reflexive (symᴬ (+-identityʳ d))) (≤-trans (≤S-cancel le) (≤-reflexive (+-identityʳ 0#)))

  -- the representation of a positive value
  PosRep : Sg → Set₁
  PosRep x = Σ[ d ∈ Cut ] Σ[ pd ∈ PosQ d ] Σ[ bd ∈ Bnd d ] x ≃ ι bd

  private
    pos-of-nonneg : ∀ {x} → 0S <S x → (Σ[ d ∈ Cut ] Σ[ bd ∈ Bnd d ] x ≃ ι bd) → PosRep x
    pos-of-nonneg {x} 0<x (d , bd , e) =
      [ (λ pd → d , pd , bd , e)
      , (λ np → ⊥-elim (0<x (≤S-resp {ι bd} {x} {0S} {0S} (≃-sym {x} {ι bd} e) (≃-refl {0S}) (ι≤0 bd (no-pos d np))))) ]′
      (lem (PosQ d))

  pos-rep : ∀ {x} → 0S <S x → PosRep x
  pos-rep {x} 0<x = [ (λ 0≤x → pos-of-nonneg 0<x (nonneg-rep 0≤x)) , (λ x≤0 → ⊥-elim (0<x x≤0)) ]′ (≤S-total 0S x)

  private
    mul-rep : ∀ {x y} → PosRep x → PosRep y → 0S <S (x *S y)
    mul-rep {x} {y} (d , pd , bd , ex) (d′ , pd′ , bd′ , ey) =
      proj₁ <S-resp-≃ {0S} {ι (Is-* bd bd′)} {x *S y} e (ι-pos (Is-* bd bd′) (PosQ-mul {d} {d′} pd pd′))
      where
        e : ι (Is-* bd bd′) ≃ x *S y
        e = ≃-trans {ι (Is-* bd bd′)} {ι bd *S ι bd′} {x *S y} (ι-* bd bd′)
          (≃-sym {x *S y} {ι bd *S ι bd′} (*S-cong {x} {ι bd} {y} {ι bd′} ex ey))

  *S-pos : ∀ {x y} → 0S <S x → 0S <S y → 0S <S (x *S y)
  *S-pos px py = mul-rep (pos-rep px) (pos-rep py)

  ----------------------------------------------------------------------------
  -- inverses

  -- x has an inverse
  Inverse : Sg → Set₁
  Inverse x = Σ[ y ∈ Sg ] (x *S y) ≃ 1S

  private
    inv-rep : ∀ {x} → PosRep x → Inverse x
    inv-rep {x} (d , pd , bd , e) = ι br , eq
      where
        br : Bnd (recC d)
        br = rat-bnd (recC d) (recC-bnd pd)
        one : d * recC d ≈ 1#
        one = mul-recC pd (bnd-rat d bd)
        eq : (x *S ι br) ≃ 1S
        eq = ≃-trans {x *S ι br} {ι bd *S ι br} {1S} (*S-congˡ {x} {ι bd} (ι br) e)
          (≃-trans {ι bd *S ι br} {ι (Is-* bd br)} {1S} (≃-sym {ι (Is-* bd br)} {ι bd *S ι br} (ι-* bd br))
            (ι-cong (Is-* bd br) Is-1 one))

    neg-pos : ∀ {x} → x <S 0S → 0S <S (-S x)
    neg-pos {x} x<0 = proj₁ <S-resp-≃ (+S-identityˡ (-S x))
      (proj₂ <S-resp-≃ (+S-inverseʳ x) (+S-mono-< (-S x) x<0))

    neg-mul : ∀ x y → ((-S x) *S y) ≃ (x *S (-S y))
    neg-mul x y = ≃-trans (≃-sym (RP.-‿distribˡ-* x y)) (RP.-‿distribʳ-* x y)

  private
    inv-negate : ∀ {x} → Inverse (-S x) → Inverse x
    inv-negate {x} (y , e) = -S y , ≃-trans {x *S (-S y)} {(-S x) *S y} {1S} (≃-sym {(-S x) *S y} {x *S (-S y)} (neg-mul x y)) e

  #⇒invertibleS : ∀ {x} → x #S 0S → Inverse x
  #⇒invertibleS {x} = [ (λ x<0 → inv-negate (inv-rep (pos-rep (neg-pos x<0)))) , (λ 0<x → inv-rep (pos-rep 0<x)) ]′

  private
    zero-not-inv : ∀ {x y} → x ≃ 0S → (x *S y) ≃ 1S → ⊥
    zero-not-inv {x} {y} x0 e = 0<1S (≃⇒≤S {1S} {0S} (≃-trans {1S} {x *S y} {0S} (≃-sym {x *S y} {1S} e)
      (≃-trans {x *S y} {0S *S y} {0S} (*S-congˡ {x} {0S} y x0) (R.zeroˡ y))))

    apart : ∀ {x y} → (x *S y) ≃ 1S → Dec (x ≤S 0S) → Dec (0S ≤S x) → x #S 0S
    apart e (no 0<x) _ = inj₂ 0<x
    apart e (yes _) (no x<0) = inj₁ x<0
    apart {x} {y} e (yes x≤0) (yes 0≤x) = ⊥-elim (zero-not-inv {x} {y} (≤S-antisym {x} {0S} x≤0 0≤x) e)

  invertible⇒#S : ∀ {x y} → (x *S y) ≃ 1S → x #S 0S
  invertible⇒#S {x} {y} e = apart {x} {y} e (x ≤S? 0S) (0S ≤S? x)

  ----------------------------------------------------------------------------
  -- the Archimedean property

  fromℕS : ℕ → Sg
  fromℕS n = n × 1S

  private
    bnd-nat : ∀ n → Bnd (nat n)
    bnd-nat n = n , ≤-refl

    fromℕS-ι : ∀ n → fromℕS n ≃ ι (bnd-nat n)
    fromℕS-ι zero = ≃-refl
    fromℕS-ι (suc n) = ≃-trans (+S-cong (≃-refl {1S}) (fromℕS-ι n))
      (≃-trans (≃-sym (ι-+ Is-1 (bnd-nat n))) (ι-cong (Is-+ Is-1 (bnd-nat n)) (bnd-nat (suc n)) reflᴬ))

    below-nat : ∀ x → x ≤S fromℕS (proj₁ (pos-fin x))
    below-nat x = ≤S-resp ≃-refl (≃-sym (fromℕS-ι m))
      (≤S-intro (≤-trans (≤-reflexive (+-identityʳ (pos x))) (≤-trans (proj₂ (pos-fin x)) le)))
      where
        m = proj₁ (pos-fin x)
        le : nat m ≤ nat m + neg x
        le = ≤-trans (≤-reflexive (symᴬ (+-identityʳ (nat m)))) (+-mono ≤-refl 0-least)

    fromℕS-<suc : ∀ n → fromℕS n <S fromℕS (suc n)
    fromℕS-<suc n = proj₁ <S-resp-≃ (≃-refl {fromℕS (suc n)})
      (proj₂ <S-resp-≃ (+S-identityˡ (fromℕS n)) (+S-mono-< (fromℕS n) 0<1S))

  archimedeanS : ∀ x → Σ[ n ∈ ℕ ] x <S fromℕS n
  archimedeanS x = suc (proj₁ (pos-fin x)) , ≤S-<S-trans (below-nat x) (fromℕS-<suc (proj₁ (pos-fin x)))
