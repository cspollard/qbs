{-# OPTIONS --safe --without-K #-}

-- Semiring identities for Campbell's formulas (plan 08, item 77), over any `OmegaSemiring`:
--   * `cov-alg`, the cross-added form of E[ΣfΣg] − E Σf · E Σg = ∫ f g, from the values of the two parts of E[ΣfΣg],
--     and `cov-sg`, the same for signed values: x − y z ≃ r;
--   * `le-sq+1`, the bound u ≤ w + 1 from u² ≤ w, used to integrate u from u²;
--   * `wt-pos`, `wt-neg`: the parts of (w h)(w k) are those of (w w)(h k), for signed w = a − b, h = c − d, k = e − f.
-- Route: the ring solver.
module QBS.Continuous.CampbellAlg where

import Level as L
import Relation.Binary.Reasoning.PartialOrder as PartialOrderReasoning

open import QBS.Analysis.Omega using (OmegaSemiring)
open import QBS.Analysis.SignedOmega using (module Bounded)

module CampbellAlg (A : OmegaSemiring (L.suc L.zero)) where
  open OmegaSemiring A renaming (Carrier to ∣A∣)
  open Bounded A using (Sg; _≃_; mk≃; _+S_; _*S_; -S_; finite)
  open import QBS.Analysis.Signed using (SubSemiring)
  open SubSemiring finite using (Is-0)
  open Sg using (pos; neg)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring using (solve; _:+_; _:*_; _:=_; con)

  -- u ≤ u² + 1 and u² ≤ w give u ≤ w + 1
  le-sq+1 : ∀ {u w} → u * 1# ≤ u * u + 1# * 1# → u * u ≤ w → u ≤ w + 1#
  le-sq+1 {u} {w} h le = begin
    u                    ≈⟨ sym (*-identityʳ u) ⟩
    u * 1#               ≤⟨ h ⟩
    u * u + 1# * 1#      ≤⟨ +-mono le (≤-reflexive (*-identityˡ 1#)) ⟩
    w + 1# ∎
    where open PartialOrderReasoning poset

  cov-alg : ∀{P N Hp Hn Q Q′ R R′} → P ≈ Hp + Q → N ≈ Hn + Q′ → R′ ≈ Q′ → R ≈ Q →
    (P + R′) + Hn + 0# ≈ Hp + (N + R) + 0#
  cov-alg {P} {N} {Hp} {Hn} {Q} {Q′} {R} {R′} eP eN eR′ eR = trans (+-cong (+-cong (+-cong eP eR′) refl) refl)
    (trans (solve 4 (λ h n q q′ → (h :+ q :+ q′) :+ n :+ con 0 := h :+ (n :+ q′ :+ q) :+ con 0) refl Hp Hn Q Q′)
      (+-cong (+-cong refl (+-cong (sym eN) (sym eR))) refl))

  -- `x − y z ≃ r`, from the parts of x and of the product y z; stated on signed values so that the large terms of
  -- an application are only ever matched as variables
  cov-sg : ∀ (x y z r : Sg) {Q Q′} → pos x ≈ pos r + Q → neg x ≈ neg r + Q′ →
    pos y * neg z + neg y * pos z ≈ Q′ → pos y * pos z + neg y * neg z ≈ Q → x +S -S (y *S z) ≃ r
  cov-sg x y z r eP eN eR′ eR = mk≃ 0# Is-0 (cov-alg eP eN eR′ eR)

  wt-pos : ∀ a b c d e f → (a * c + b * d) * (a * e + b * f) + (a * d + b * c) * (a * f + b * e) ≈
    (a * a + b * b) * (c * e + d * f) + (a * b + b * a) * (c * f + d * e)
  wt-pos = solve 6 (λ a b c d e f → (a :* c :+ b :* d) :* (a :* e :+ b :* f) :+ (a :* d :+ b :* c) :* (a :* f :+ b :* e)
    := (a :* a :+ b :* b) :* (c :* e :+ d :* f) :+ (a :* b :+ b :* a) :* (c :* f :+ d :* e)) refl

  wt-neg : ∀ a b c d e f → (a * c + b * d) * (a * f + b * e) + (a * d + b * c) * (a * e + b * f) ≈
    (a * a + b * b) * (c * f + d * e) + (a * b + b * a) * (c * e + d * f)
  wt-neg = solve 6 (λ a b c d e f → (a :* c :+ b :* d) :* (a :* f :+ b :* e) :+ (a :* d :+ b :* c) :* (a :* e :+ b :* f)
    := (a :* a :+ b :* b) :* (c :* f :+ d :* e) :+ (a :* b :+ b :* a) :* (c :* e :+ d :* f)) refl
