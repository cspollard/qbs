{-# OPTIONS --safe --without-K #-}

-- The ring identities of `Continuous/ExpFamilyGauss`, over an abstract commutative ring with h + h ≈ 1.
open import Algebra.Bundles using (CommutativeRing)

module QBS.Continuous.ExpFamilyGaussAlg {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R hiding (zero)
  open import Algebra.Properties.Ring ring using (-‿+-comm; -‿involutive; -‿distribˡ-*; -‿distribʳ-*)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open import Relation.Binary.Reasoning.Setoid setoid

  private
    cancel : ∀ x y → (x + y) + - y ≈ x
    cancel x y = trans (+-assoc x y (- y)) (trans (+-cong refl (-‿inverseʳ y)) (+-identityʳ x))

    cancel′ : ∀ x y → (x + - y) + y ≈ x
    cancel′ x y = trans (+-assoc x (- y) y) (trans (+-cong refl (-‿inverseˡ y)) (+-identityʳ x))

    double : ∀ h x → h + h ≈ 1# → h * x + h * x ≈ x
    double h x e = trans (sym (distribʳ x h h)) (trans (*-cong e refl) (*-identityˡ x))

  add-sub : ∀ v e → (v + e) + - e ≈ v
  add-sub = cancel

  sub-add : ∀ v e → (v + - e) + e ≈ v
  sub-add = cancel′

  -- (v − η)² h = h v² − v η + h η², when h + h = 1
  private
    square : ∀ h η v → h + h ≈ 1# → h * ((v + - η) * (v + - η)) ≈ (h * (v * v) + h * (η * η)) + - (η * v)
    square h η v e = begin
      h * ((v + m) * (v + m))
        ≈⟨ solve 3 (λ h v m → h :* ((v :+ m) :* (v :+ m))
                        := (h :* (v :* v) :+ h :* (m :* m)) :+ (h :* (m :* v) :+ h :* (m :* v)))
             refl h v m ⟩
      (h * (v * v) + h * (m * m)) + (h * (m * v) + h * (m * v))
        ≈⟨ +-cong (+-cong refl (*-cong refl neg-square)) (trans (double h (m * v) e) (sym (-‿distribˡ-* η v))) ⟩
      (h * (v * v) + h * (η * η)) + - (η * v) ∎
      where
        m = - η
        neg-square : m * m ≈ η * η
        neg-square = trans (sym (-‿distribˡ-* η m))
          (trans (-‿cong (sym (-‿distribʳ-* η η))) (-‿involutive (η * η)))

  complete-square : ∀ h η v → h + h ≈ 1# →
    - (h * (v * v)) + η * v ≈ h * (η * η) + - (h * ((v + - η) * (v + - η)))
  complete-square h η v e = sym (begin
    t + - (h * ((v + - η) * (v + - η)))   ≈⟨ +-cong refl (-‿cong (square h η v e)) ⟩
    t + - ((s + t) + - u)
      ≈⟨ +-cong refl (trans (sym (-‿+-comm (s + t) (- u))) (+-cong (sym (-‿+-comm s t)) (-‿involutive u))) ⟩
    t + ((- s + - t) + u)
      ≈⟨ solve 4 (λ b x y c → b :+ ((x :+ y) :+ c) := (x :+ c) :+ (b :+ y)) refl t (- s) (- t) u ⟩
    (- s + u) + (t + - t)                 ≈⟨ +-cong refl (-‿inverseʳ t) ⟩
    (- s + u) + 0#                        ≈⟨ +-identityʳ _ ⟩
    - s + u ∎)
    where
      s = h * (v * v)
      t = h * (η * η)
      u = η * v

  square-neg : ∀ m → (0# + - m) * (0# + - m) ≈ m * m
  square-neg m = trans (*-cong (+-identityˡ (- m)) (+-identityˡ (- m)))
    (trans (sym (-‿distribˡ-* m (- m))) (trans (-‿cong (sym (-‿distribʳ-* m m))) (-‿involutive (m * m))))

  private
    expand : ∀ h a b → h + h ≈ 1# → (b + - a) * a ≈ a * b + - (h * (a * a) + h * (a * a))
    expand h a b e = trans (distribʳ a b (- a)) (+-cong (*-comm b a)
      (trans (sym (-‿distribˡ-* a a)) (-‿cong (sym (double h (a * a) e)))))

    regroup : ∀ x y z n → ((x + z) + (- y + - z)) + (n + (y + y)) ≈ (x + y) + n
    regroup x y z n = begin
      ((x + z) + (- y + - z)) + (n + (y + y))
        ≈⟨ solve 6 (λ x z u w n y → ((x :+ z) :+ (u :+ w)) :+ (n :+ (y :+ y))
                                    := ((x :+ n) :+ y) :+ ((z :+ w) :+ (y :+ u)))
             refl x z (- y) (- z) n y ⟩
      ((x + n) + y) + ((z + - z) + (y + - y))
        ≈⟨ +-cong refl (trans (+-cong (-‿inverseʳ z) (-‿inverseʳ y)) (+-identityʳ 0#)) ⟩
      ((x + n) + y) + 0#        ≈⟨ +-identityʳ _ ⟩
      (x + n) + y               ≈⟨ solve 3 (λ x n y → (x :+ n) :+ y := (x :+ y) :+ n) refl x n y ⟩
      (x + y) + n ∎

  -- (h b² + z) − (h a² + z) − (b − a) a = h (b − a)²
  kl-square : ∀ h a b z → h + h ≈ 1# →
    ((h * (b * b) + z) + - (h * (a * a) + z)) + - ((b + - a) * a + 0#) ≈ h * ((b + - a) * (b + - a))
  kl-square h a b z e = begin
    ((x + z) + - (y + z)) + - ((b + - a) * a + 0#)
      ≈⟨ +-cong (+-cong refl (sym (-‿+-comm y z))) (-‿cong (trans (+-identityʳ _) (expand h a b e))) ⟩
    ((x + z) + (- y + - z)) + - (a * b + - (y + y))
      ≈⟨ +-cong refl (trans (sym (-‿+-comm (a * b) (- (y + y)))) (+-cong refl (-‿involutive (y + y)))) ⟩
    ((x + z) + (- y + - z)) + (- (a * b) + (y + y))   ≈⟨ regroup x y z (- (a * b)) ⟩
    (x + y) + - (a * b)                               ≈⟨ sym (square h a b e) ⟩
    h * ((b + - a) * (b + - a)) ∎
    where
      x = h * (b * b)
      y = h * (a * a)
