{-# OPTIONS --safe --without-K #-}

-- How large an embedding must be (plan 07, items 84 and 85); the statements are in `Inference/EmbeddingSizeStatements`.
--   * `head-exists`: the head g = N a + ⟨w, z⟩ is a finite signed test;
--   * `separated-posterior`: if s(θ, x) is within ε of a(θ) + b(x) + ⟨w(θ), T(x)⟩, then the posterior from the head
--     at z = Σᵢ T(xᵢ) is within the KL bound of item 83 at e = Nε of the true one, for every N and every prior μ
--     under which the evidence of the data is in (0, ∞);
--   * `cover-sufficient`: if points pt j cover Θ to within ε, then data sets of size N with equal pools of the
--     log-likelihoods s(pt j, ·) have posteriors within the bound at e = 2Nε;
--   * `choice-separated`: with a measurable choice of one near point, that embedding is `Separated`.
-- No choice of points is made for any particular Θ, and nothing is said about the dimension of the data.
-- Route: for `separated-posterior`, the sum of b over the data is a constant B, and the log-likelihood of the data is
-- within Nε of g + B (`Core.sum-near`); apply `ExpSieveQuad.quadratic-KL` and drop B
-- (`EmbeddingSizeAux.KLWithin-shift`).  `cover-sufficient` compares both data sets with the pool at a near point.
module QBS.Inference.EmbeddingSize where

open import Data.Fin.Base using (Fin)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Algebra.Bundles using (CommutativeRing)

open import QBS.Core
open import QBS.Classical using (LEM₁; lemOf)
open import QBS.Analysis.Lebesgue using (module Lebesgue)
open import QBS.Analysis.SignedOmega using (module Bounded)
open import QBS.Analysis.SignedOrder using (module SignedOrder)
open import QBS.Analysis.SgLinAlg using (module SgLinAlg)
open import QBS.Analysis.ExpFamAlg using (module ExpFamAlg)
open import QBS.Continuous.Sample using (S)
open import QBS.Continuous.SignedTest using (module SignedTest)
open import QBS.Continuous.SgMoments using (module SgMoments)
open import QBS.Continuous.ExpWeight using (module ExpWeight)
open import QBS.Continuous.ExpFamily using (module ExpFamily)
open import QBS.Continuous.ExpFamilyPostAux using (module ExpFamilyPostAux)
open import QBS.Continuous.ExpSieveQuad using (module ExpSieveQuad)
open import QBS.Inference.EmbeddingSizeAux using (module EmbeddingSizeAux)
open import QBS.Inference.EmbeddingSizeStatements using (module EmbeddingSizeStatements)

module EmbeddingSize (lem₁ : LEM₁) where
  private
    A = Lebesgue.A (lemOf lem₁)
  open Bounded A using (Sg; _≃_; ≃-refl; ≃-sym; ≃-trans; +S-cong; _+S_; _*S_; 0S; signedRing; *S-identityˡ)
  open SignedOrder A using (_≤S_; ≃⇒≤S; ≤S-trans; ≤S-resp; +S-mono-≤; ≤S-refl)
  open SgLinAlg signedRing using (Vec; _·_; _≈V_) renaming (Σ to ΣS; Σ-cong to ΣS-cong; Σ-+ to ΣS-+)
  open ExpFamAlg signedRing using (sumV; scaleA; ·-sumV)
  open CommutativeRing signedRing using () renaming (+-comm to +S-comm; +-assoc to +S-assoc; *-comm to *S-comm;
    +-identityʳ to +S-identityʳ; +-identityˡ to +S-identityˡ; zeroˡ to *S-zeroˡ)
  open SignedTest lem₁ using (SgT; FinT; FinTs; constT; _+T_; FinT-+T; FinT-constT)
  open SgMoments lem₁ using (sumT)
  open ExpWeight lem₁ using (atSg)
  open ExpFamily lem₁ using (dotT; FinT-dotT)
  open ExpFamilyPostAux lem₁ using (atSg-+; atSg-const; atSg-dot)
  open ExpSieveQuad lem₁ using (quadratic-KL)
  open EmbeddingSizeAux lem₁ using (FinT-sumT; atSg-sumT; Σ-mono-≤; Σ-single; KLWithin-shift)
  open EmbeddingSizeStatements lem₁
  open QBS

  private
    ·-comm : ∀ {k} (u v : Vec k) → u · v ≃ v · u
    ·-comm {k} u v = ΣS-cong k (λ j → *S-comm (u j) (v j))

    -- the sum of values that are each close
    sum-near : ∀ N (u v : Fin N → Sg) (ε : Sg) → (∀ i → u i ≤S v i +S ε) → ΣS N u ≤S ΣS N v +S scaleA N ε
    sum-near N u v ε le = ≤S-trans (Σ-mono-≤ N u (λ i → v i +S ε) le) (≃⇒≤S (ΣS-+ N v (λ _ → ε)))

  module _ {δ} {Θ : QBS S} {D : Set δ} (s : D → SgT Θ) (fin : ∀ x → FinT (s x)) where

    private
      finL : ∀ {N} (xs : Fin N → D) → FinT (loglik s fin xs)
      finL {N} xs = FinT-sumT N (λ i → s (xs i)) (λ i → fin (xs i))

      loglik-at : ∀ {N} (xs : Fin N → D) θ → atSg (loglik s fin xs) (finL xs) θ ≃ ΣS N (λ i → at s fin (xs i) θ)
      loglik-at {N} xs θ = atSg-sumT N (λ i → s (xs i)) (λ i → fin (xs i)) θ

    module _ {k : ℕ} (w : Fin k → SgT Θ) (a : SgT Θ) (fw : FinTs w) (fa : FinT a) where

      head-exists : HeadExists s fin w a fw fa
      head-exists N z = g , fg , λ θ →
        ≃-trans (atSg-+ fA (FinT-dotT k z w fw) θ)
          (+S-cong (atSg-sumT N (λ _ → a) (λ _ → fa) θ)
            (≃-trans (atSg-dot k z fw θ) (·-comm z (weightsAt s fin w a fw fa θ))))
        where
          fA = FinT-sumT N (λ _ → a) (λ _ → fa)
          g = sumT N (λ _ → a) +T dotT k z w
          fg = FinT-+T {f = sumT N (λ _ → a)} {dotT k z w} fA (FinT-dotT k z w fw)

      -- the log-likelihood of N data is within N ε of the head plus the sum of b
      module Separate (T : D → Vec k) (b : D → Sg) (ε : Sg) (sep : Separated s fin w a fw fa T b ε)
        {N : ℕ} (xs : Fin N → D) (g : SgT Θ) (fg : FinT g)
        (head : IsHead s fin w a fw fa N (sumV (λ i → T (xs i))) g fg) where

        B : Sg
        B = ΣS N (λ i → b (xs i))

        g′ : SgT Θ
        g′ = g +T constT B

        fg′ : FinT g′
        fg′ = FinT-+T {f = g} {constT B} fg (FinT-constT B)

        g′-at : ∀ θ → atSg g′ fg′ θ ≃ atSg g fg θ +S B
        g′-at θ = ≃-trans (atSg-+ fg (FinT-constT B) θ) (+S-cong (≃-refl {atSg g fg θ}) (atSg-const {Θ} B θ))

        private
          module _ (θ : ∣ Θ ∣) where
            aθ : Sg
            aθ = atSg a fa θ
            W : Vec k
            W = weightsAt s fin w a fw fa θ
            t : Fin N → Sg
            t i = (aθ +S b (xs i)) +S (W · T (xs i))

            total : ΣS N t ≃ atSg g′ fg′ θ
            total = ≃-trans (ΣS-+ N (λ i → aθ +S b (xs i)) (λ i → W · T (xs i)))
              (≃-trans (+S-cong (ΣS-+ N (λ _ → aθ) (λ i → b (xs i))) (≃-sym (·-sumV W (λ i → T (xs i)))))
              (≃-trans (+S-assoc (scaleA N aθ) B _)
              (≃-trans (+S-cong (≃-refl {scaleA N aθ}) (+S-comm B _))
              (≃-trans (≃-sym (+S-assoc (scaleA N aθ) _ B))
              (≃-trans (+S-cong (≃-sym (head θ)) (≃-refl {B})) (≃-sym (g′-at θ)))))))

        near : Within (loglik s fin xs) g′ (finL xs) fg′ (scaleA N ε)
        near θ = ≤S-resp (≃-sym (loglik-at xs θ)) (+S-cong (total θ) (≃-refl {scaleA N ε}))
            (sum-near N (λ i → at s fin (xs i) θ) (t θ) ε (λ i → proj₁ (sep (xs i) θ))) ,
          ≤S-resp (total θ) (+S-cong (≃-sym (loglik-at xs θ)) (≃-refl {scaleA N ε}))
            (sum-near N (t θ) (λ i → at s fin (xs i) θ) ε (λ i → proj₂ (sep (xs i) θ)))

      separated-posterior : SeparatedPosterior s fin w a fw fa
      separated-posterior T b ε sep {N} c cb xs g fg head μ pos bnd =
        KLWithin-shift μ (loglik s fin xs) g M.g′ fg M.fg′ M.B c M.g′-at
          (quadratic-KL μ (loglik s fin xs) M.g′ (finL xs) M.fg′ (scaleA N ε) c cb M.near pos bnd)
        where module M = Separate T b ε sep xs g fg head

    module _ {k : ℕ} (pt : Fin k → ∣ Θ ∣) ε where

      private
        T : D → Vec k
        T = atPoints s fin pt ε

        -- data sets with equal pools: log p(xs) ≤ log p(ys) + 2 N ε
        half : Covers s fin pt ε → ∀ {N} (xs ys : Fin N → D) → sumV (λ i → T (xs i)) ≈V sumV (λ i → T (ys i)) →
          ∀ θ → atSg (loglik s fin xs) (finL xs) θ ≤S
            atSg (loglik s fin ys) (finL ys) θ +S (scaleA N ε +S scaleA N ε)
        half cov {N} xs ys eq θ = ≤S-resp (≃-sym (loglik-at xs θ))
          (≃-trans (+S-assoc _ (scaleA N ε) (scaleA N ε)) (+S-cong (≃-sym (loglik-at ys θ)) (≃-refl {two})))
          (≤S-trans (sum-near N (λ i → at s fin (xs i) θ) (λ i → T (xs i) j) ε (λ i → proj₁ (near (xs i))))
          (+S-mono-≤ (≤S-resp (≃-sym (eq j)) ≃-refl
            (sum-near N (λ i → T (ys i) j) (λ i → at s fin (ys i) θ) ε (λ i → proj₂ (near (ys i)))))
            (≤S-refl {scaleA N ε})))
          where
            j = proj₁ (cov θ)
            near = proj₂ (cov θ)
            two = scaleA N ε +S scaleA N ε

      cover-sufficient : CoverSufficient s fin pt ε
      cover-sufficient cov {N} c cb xs ys eq μ pos bnd =
        quadratic-KL μ (loglik s fin xs) (loglik s fin ys) (finL xs) (finL ys) (scaleA N ε +S scaleA N ε) c cb
          (λ θ → half cov xs ys eq θ , half cov ys xs (λ j → ≃-sym (eq j)) θ) pos bnd

      choice-separated : ChoiceSeparated s fin pt ε
      choice-separated w fw a fa a0 choose x θ =
        ≤S-resp ≃-refl (+S-cong (≃-sym value) (≃-refl {ε})) (proj₁ (near x)) ,
        ≤S-resp (≃-sym value) ≃-refl (proj₂ (near x))
        where
          j = proj₁ (choose θ)
          near = proj₁ (proj₂ (choose θ))
          one = proj₁ (proj₂ (proj₂ (choose θ)))
          zeros = proj₂ (proj₂ (proj₂ (choose θ)))
          W : Vec k
          W i = atSg (w i) (fw i) θ
          dot : W · T x ≃ T x j
          dot = ≃-trans (Σ-single k (λ i → W i *S T x i) j
              (λ i ne → ≃-trans (CommutativeRing.*-cong signedRing (zeros i ne) ≃-refl) (*S-zeroˡ (T x i))))
            (≃-trans (CommutativeRing.*-cong signedRing one ≃-refl) (*S-identityˡ (T x j)))
          value : (atSg a fa θ +S 0S) +S (W · T x) ≃ at s fin x (pt j)
          value = ≃-trans (+S-cong (≃-trans (+S-identityʳ (atSg a fa θ)) (a0 θ)) dot) (+S-identityˡ (T x j))
