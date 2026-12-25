{-# OPTIONS --safe --without-K #-}

-- Commutative ring algebra for `Inference/PosteriorContrast`.
--   * `two-point`: if a + b ≈ 1 ≈ a′ + b′ and a f + b g ≈ a′ f + b′ g, then (a − a′)(f − g) ≈ 0: two distributions on
--     two points with the same mean of a function that separates the points have the same weights;
--   * `diff-zero`: a − b ≈ 0 gives a ≈ b;  `unit-cancel`: x d ≈ 0 with d invertible gives x ≈ 0;
--   * `two-point-eq`: both together, for f − g invertible: then a ≈ a′;
--   * `move`: a + d ≈ b + c gives a ≈ (c − d) + b;  `drop-expo`, `shift-expo`: the same for the exponents ⟨x, e⟩ − N a,
--     whose part N a does not depend on the sample;  `trivial-contrast`: equal parameter values give equal contrasts;
--   * `contrast⇒dot`, `dot⇒contrast`: ⟨x, e₀⟩ + ⟨y, e₁⟩ ≈ ⟨y, e₀⟩ + ⟨x, e₁⟩ says that e₀ − e₁ has the same product with x and y;
--   * `RatioAlg.ratio`, in a commutative semiring: weights n l₀, n l₁ of total mass 1 equal to n′ l₀′, n′ l₁′ have the same
--     ratio, l₀ l₁′ ≈ l₀′ l₁.
-- Route: the solver for commutative semirings, with a and f written as (a − a′) + a′ and (f − g) + g, and cancellation.
module QBS.Inference.PosteriorContrastAlg where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
import Algebra.Properties.Group as GroupProperties

open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Continuous.ExpFamilyPostAlg using (module ExpFamilyPostAlg)

module PosteriorContrastAlg {c ℓ} (R : CommutativeRing c ℓ) where
  open CommutativeRing R
  open SgLinAlg R using (Vec; _≈V_; _·_; Σ-cong; Σ-+)
  open ExpFamilyPostAlg R using (expo)
  open GroupProperties +-group using () renaming (∙-cancelʳ to +-cancelʳ)
  open import Algebra.Solver.Ring.NaturalCoefficients.Default commutativeSemiring
  open import Relation.Binary.Reasoning.Setoid setoid

  -- a ≈ (a − b) + b
  split : ∀ a b → a ≈ (a - b) + b
  split a b = sym (trans (+-assoc a (- b) b) (trans (+-congˡ (-‿inverseˡ b)) (+-identityʳ a)))

  move : ∀ {a b c d} → a + d ≈ b + c → a ≈ (c - d) + b
  move {a} {b} {c} {d} h = +-cancelʳ d a ((c - d) + b) (begin
    a + d              ≈⟨ h ⟩
    b + c              ≈⟨ +-congˡ (split c d) ⟩
    b + ((c - d) + d)  ≈⟨ solve 3 (λ b x d → b :+ (x :+ d) := (x :+ b) :+ d) refl b (c - d) d ⟩
    ((c - d) + b) + d  ∎)

  private
    cross : ∀ {a b a′ b′ f g} → a + b ≈ 1# → a′ + b′ ≈ 1# → a * f + b * g ≈ a′ * f + b′ * g →
      a * f + a′ * g ≈ a′ * f + a * g
    cross {a} {b} {a′} {b′} {f} {g} s s′ h = +-cancelʳ (1# * g) _ _ (begin
      (a * f + a′ * g) + 1# * g          ≈⟨ +-congˡ (*-congʳ (sym s)) ⟩
      (a * f + a′ * g) + (a + b) * g     ≈⟨ solve 5 (λ a b a′ f g →
        (a :* f :+ a′ :* g) :+ (a :+ b) :* g := (a :* f :+ b :* g) :+ (a :+ a′) :* g) refl a b a′ f g ⟩
      (a * f + b * g) + (a + a′) * g     ≈⟨ +-congʳ h ⟩
      (a′ * f + b′ * g) + (a + a′) * g   ≈⟨ solve 5 (λ a b′ a′ f g →
        (a′ :* f :+ b′ :* g) :+ (a :+ a′) :* g := (a′ :* f :+ a :* g) :+ (a′ :+ b′) :* g) refl a b′ a′ f g ⟩
      (a′ * f + a * g) + (a′ + b′) * g   ≈⟨ +-congˡ (*-congʳ s′) ⟩
      (a′ * f + a * g) + 1# * g          ∎)

  two-point : ∀ {a b a′ b′ f g} → a + b ≈ 1# → a′ + b′ ≈ 1# → a * f + b * g ≈ a′ * f + b′ * g →
    (a - a′) * (f - g) ≈ 0#
  two-point {a} {b} {a′} {b′} {f} {g} s s′ h = +-cancelʳ (a′ * f + a * g) _ _ (begin
    u * v + (a′ * f + a * g)                      ≈⟨ +-congˡ (+-cong (*-congˡ (split f g)) (*-congʳ (split a a′))) ⟩
    u * v + (a′ * (v + g) + (u + a′) * g)         ≈⟨ solve 4 (λ u v a′ g →
      u :* v :+ (a′ :* (v :+ g) :+ (u :+ a′) :* g) := (u :+ a′) :* (v :+ g) :+ a′ :* g) refl u v a′ g ⟩
    (u + a′) * (v + g) + a′ * g                   ≈⟨ +-congʳ (*-cong (sym (split a a′)) (sym (split f g))) ⟩
    a * f + a′ * g                                ≈⟨ cross s s′ h ⟩
    a′ * f + a * g                                ≈⟨ sym (+-identityˡ _) ⟩
    0# + (a′ * f + a * g)                         ∎)
    where u = a - a′
          v = f - g

  diff-zero : ∀ a b → a - b ≈ 0# → a ≈ b
  diff-zero a b h = trans (split a b) (trans (+-congʳ h) (+-identityˡ b))

  unit-cancel : ∀ x d y → d * y ≈ 1# → x * d ≈ 0# → x ≈ 0#
  unit-cancel x d y dy h = begin
    x            ≈⟨ sym (*-identityʳ x) ⟩
    x * 1#       ≈⟨ *-congˡ (sym dy) ⟩
    x * (d * y)  ≈⟨ sym (*-assoc x d y) ⟩
    (x * d) * y  ≈⟨ *-congʳ h ⟩
    0# * y       ≈⟨ zeroˡ y ⟩
    0#           ∎

  two-point-eq : ∀ a b a′ b′ f g y → (f - g) * y ≈ 1# → a + b ≈ 1# → a′ + b′ ≈ 1# → a * f + b * g ≈ a′ * f + b′ * g → a ≈ a′
  two-point-eq a b a′ b′ f g y inv s s′ h = diff-zero a a′ (unit-cancel (a - a′) (f - g) y inv (two-point s s′ h))

  drop : ∀ x₀ y₀ x₁ y₁ p₀ p₁ → (x₀ + p₀) + (y₁ + p₁) ≈ (y₀ + p₀) + (x₁ + p₁) → x₀ + y₁ ≈ y₀ + x₁
  drop x₀ y₀ x₁ y₁ p₀ p₁ h = +-cancelʳ (p₀ + p₁) _ _ (trans (regroup x₀ y₁) (trans h (sym (regroup y₀ x₁))))
    where
      regroup : ∀ u v → (u + v) + (p₀ + p₁) ≈ (u + p₀) + (v + p₁)
      regroup u v = solve 4 (λ u v p q → (u :+ v) :+ (p :+ q) := (u :+ p) :+ (v :+ q)) refl u v p₀ p₁

  shift : ∀ x₀ y₀ x y p → x₀ + y ≈ y₀ + x → x + p ≈ (x₀ - y₀) + (y + p)
  shift x₀ y₀ x y p h = trans (+-congʳ (move (trans (+-comm x y₀) (trans (sym h) (+-comm x₀ y))))) (+-assoc _ y p)

  -- the same for the exponents ⟨x, e⟩ − N a of `ExpFamilyPostAlg.expo`
  drop-expo : ∀ {k} N (x y e₀ e₁ : Vec k) a₀ a₁ →
    expo x N e₀ a₀ + expo y N e₁ a₁ ≈ expo y N e₀ a₀ + expo x N e₁ a₁ → x · e₀ + y · e₁ ≈ y · e₀ + x · e₁
  drop-expo N x y e₀ e₁ a₀ a₁ = drop (x · e₀) (y · e₀) (x · e₁) (y · e₁) _ _

  shift-expo : ∀ {k} N (x y e₀ e : Vec k) a → x · e₀ + y · e ≈ y · e₀ + x · e →
    expo x N e a ≈ (x · e₀ - y · e₀) + expo y N e a
  shift-expo N x y e₀ e a = shift (x · e₀) (y · e₀) (x · e) (y · e) _

  -- where e₀ = e₁, any two vectors have the same contrast
  trivial-contrast : ∀ {k} (x y e₀ e₁ : Vec k) → e₀ ≈V e₁ → x · e₀ + y · e₁ ≈ y · e₀ + x · e₁
  trivial-contrast {k} x y e₀ e₁ h = trans (+-comm _ _) (+-cong (dot y (λ i → sym (h i))) (dot x h))
    where
      dot : ∀ z {u v : Vec k} → u ≈V v → z · u ≈ z · v
      dot z e = Σ-cong k (λ i → *-congˡ (e i))

  -- contrasts as dot products with the difference e₀ − e₁
  private
    dot-diff : ∀ {k} (x e₀ e₁ : Vec k) → (λ j → e₀ j - e₁ j) · x + x · e₁ ≈ x · e₀
    dot-diff {k} x e₀ e₁ = trans (sym (Σ-+ k _ _)) (Σ-cong k (λ j → begin
      (e₀ j - e₁ j) * x j + x j * e₁ j   ≈⟨ +-congˡ (*-comm (x j) (e₁ j)) ⟩
      (e₀ j - e₁ j) * x j + e₁ j * x j   ≈⟨ sym (distribʳ (x j) (e₀ j - e₁ j) (e₁ j)) ⟩
      ((e₀ j - e₁ j) + e₁ j) * x j       ≈⟨ *-congʳ (sym (split (e₀ j) (e₁ j))) ⟩
      e₀ j * x j                         ≈⟨ *-comm (e₀ j) (x j) ⟩
      x j * e₀ j                         ∎))

    rearrange : ∀ {k} (x y e₀ e₁ : Vec k) →
      x · e₀ + y · e₁ ≈ (λ j → e₀ j - e₁ j) · x + (x · e₁ + y · e₁)
    rearrange x y e₀ e₁ = trans (+-congʳ (sym (dot-diff x e₀ e₁))) (+-assoc _ _ _)

  contrast⇒dot : ∀ {k} (x y e₀ e₁ : Vec k) → x · e₀ + y · e₁ ≈ y · e₀ + x · e₁ →
    (λ j → e₀ j - e₁ j) · x ≈ (λ j → e₀ j - e₁ j) · y
  contrast⇒dot x y e₀ e₁ h = +-cancelʳ (x · e₁ + y · e₁) _ _ (trans (sym (rearrange x y e₀ e₁))
    (trans h (trans (rearrange y x e₀ e₁) (+-congˡ (+-comm (y · e₁) (x · e₁))))))

  dot⇒contrast : ∀ {k} (x y e₀ e₁ : Vec k) → (λ j → e₀ j - e₁ j) · x ≈ (λ j → e₀ j - e₁ j) · y →
    x · e₀ + y · e₁ ≈ y · e₀ + x · e₁
  dot⇒contrast x y e₀ e₁ h = trans (rearrange x y e₀ e₁)
    (trans (+-cong h (+-comm (x · e₁) (y · e₁))) (sym (rearrange y x e₀ e₁)))

module RatioAlg {c ℓ} (R : CommutativeSemiring c ℓ) where
  open CommutativeSemiring R
  open import Algebra.Solver.Ring.NaturalCoefficients.Default R
  open import Relation.Binary.Reasoning.Setoid setoid

  ratio : ∀ m n n′ l₀ l₁ l₀′ l₁′ → m * n ≈ 1# → n * l₀ ≈ n′ * l₀′ → n * l₁ ≈ n′ * l₁′ → l₀ * l₁′ ≈ l₀′ * l₁
  ratio m n n′ l₀ l₁ l₀′ l₁′ mn h₀ h₁ = begin
    l₀ * l₁′                ≈⟨ *-congʳ (via l₀ l₀′ h₀) ⟩
    (m * (n′ * l₀′)) * l₁′  ≈⟨ solve 4 (λ m n a b → (m :* (n :* a)) :* b := a :* (m :* (n :* b))) refl m n′ l₀′ l₁′ ⟩
    l₀′ * (m * (n′ * l₁′))  ≈⟨ *-congˡ (sym (via l₁ l₁′ h₁)) ⟩
    l₀′ * l₁                ∎
    where
      via : ∀ l l′ → n * l ≈ n′ * l′ → l ≈ m * (n′ * l′)
      via l l′ h = begin
        l               ≈⟨ sym (*-identityˡ l) ⟩
        1# * l          ≈⟨ *-congʳ (sym mn) ⟩
        (m * n) * l     ≈⟨ *-assoc m n l ⟩
        m * (n * l)     ≈⟨ *-congˡ h ⟩
        m * (n′ * l′)   ∎
