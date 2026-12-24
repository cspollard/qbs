# Draft reply to `agda-hep` (not sent)

Your requests 1–5 are proved on the branch `dev/for-hep` of `qbs`; request 6 is deferred.  All modules are `--safe`,
have no postulates, and take excluded middle as a parameter (`lem₁`, or `lem` where noted).  `qbs` sets
`--lossy-unification`.  Module names below are under `QBS.`.  `QBS.Example.PoissonModel` runs one counting experiment
through the interfaces, unbinned and binned.

**One import.**  `open import QBS.Poisson`, then `open Poisson lem₁`, brings every name below into scope, with the
vocabulary of `qbs` they need (`QBS`, `Hom`, `_×Q_`, `∫ᴹ`, `_≈ᴹ_`, `reweightPre`, `fixH`, …).  `Measureˢ X` is the type of
s-finite measures on `X`, `Prob X` that of probability measures.  Arithmetic is not opened, because its names clash with
the standard library's: `open Values using (_≈_; _*_; refl; …)` for `[0,∞]`, `open Signed using (…)` for signed values.
The module names below say where each proof is; you need not import them, except `Analysis.SignedOrder` and `LogRat`
(section 5).

## 1. The Poisson process and its density

As in your prototype, in three modules.  We restated every public name of the prototype with its own type and proved it
from the library; that module typechecks.  To port:

| Yours | Here |
|---|---|
| `Pow`, `ListQ`, `inj`, `prodL`, `mapL` | `Continuous.ListQ` |
| `fact⁻¹`, `layer`, `layer-∫`, `∏-const`, `ExpM`, `∫-ExpM`, `pow-density`, `ExpM-density`, `ExpM-map` | `Continuous.ExpMeasure` |
| `PPP`, `L`, `PPP-prob`, `PPP-likelihood` | `Continuous.PoissonProcess` |
| `powH h n` | `IID.fⁿ h n` (`Continuous.IID`) |
| `pow-map h μ n` | `IID.mapM-prodⁿ h μ n`, the equation the other way round |
| `mass μ` | `SFiniteNorm.massP μ`, still `∫ 1 dμ` by computation |
| `prodT-1 n xs` | `ListQ.prodL-1 (lift n , xs)` |

All other names and types are unchanged.  New: `ExpM-cong`, `PPP-map`, `PPPᵖ` (the process as a probability measure,
for `μ` of bounded mass), `nilH`, `consH`, `_++_`.

Data as points of `ListQ X` (`Continuous.ListEntries`): `fromList` from a list, `tupleL n x` from `x : Fin n → ∣ X ∣`,
with `prodL-fromList` and `prodL-tupleL` for the product over the entries; `lengthL`, `entryL`, and `tupleL-entryL`
(every sequence is the tuple of its entries).

## 2. Kernels and the likelihood as a function of `θ`

- `Continuous.PoissonKernel`: `ExpK K`, `PPPK K : Θ ⇒ T (ListQ X)` for `K : Θ ⇒ T X`, with `ExpK-at`, `PPPK-at`.
- `Continuous.KernelScale`: `g ⊙ ρ : Θ ⇒ T X`, the kernel with density `g : Θ × X ⇒ WQ`.
- `Inference.PoissonLikelihood`: `LK g ρ : Θ × ListQ X ⇒ WQ` (your `L`, under another name because it is jointly a
  morphism), with `LK-at`, `PPP-likelihoodK` at each `θ`, `PPP-joint` for an s-finite prior, and `likAt`,
  `posteriorPPP`, `bayesPPP` for a probability prior and a normaliser `n` with `(∫ likAt dp) · n ≈ 1`.

`LK` is abstract (comparing its unfolding does not finish): rewrite with `LK-at`, or with `LK-value`, which writes the
value out as `negExp (∫ g(θ , ·) dρ) * prodL (g(θ , ·)) xs`.

## 3. Superposition, restriction, counts

- `PoissonSplit.PPP-split`: for measures on `X` and `Y`, separating by side gives `PPP μ ⊗ PPP ν`, for every test.
- `PoissonSuper.ExpM-super`, `PPP-super`: your statement, for `F` with `SymT F` (invariance under swaps of adjacent
  entries).  It is false without symmetry.
- `PoissonRestrict.PPP-restrict`: the points in `A : X ⇒ BoolQ` and outside it are independent, at any mass.
  `PPP-filter`, one side alone, needs the other side to have bounded mass.
- `PoissonDist.count-law`, `count-mean`, `count-var`: the number of points.
- `PoissonBinned`: a partition is a map `c : X ⇒ FinQ k` (not `Fin k`; `FinQ k` is the coproduct of `k` points).
  `counts-joint-bins c μ ns` is the binned likelihood, `∏ᵢ e^{−lᵢ} lᵢ^{nᵢ}/nᵢ!` with `lᵢ = binMean c μ i`;
  `counts-law-bins` is the law of the vector of counts; `counts-Indep-bins` needs bounded mass.  Your
  `landing : X → Maybe (Fin n)` is the case `k = n + 1`, after numbering `nothing`; we have not written that
  conversion.

## 4. Campbell's formulas

`Continuous.Campbell`, with `μ` s-finite, `massP μ ⊑ natE N`, under `PPPᵖ μ N b`:

- `campbell₁`: `E Σf ≃ ∫ f dμ`, for `μ`-integrable `f`;
- `campbell₂`: `Cov (Σf) (Σg) ≃ ∫ f g dμ`, assuming only that `f²` and `g²` are integrable; `campbell-var`;
- `compound-mean`, `compound-cov` for `X = RQ × Y` and `f(w , y) = w · h(y)`, weights of either sign, with `w² h²`
  integrable.

`f`, `g` are signed tests (`SgT X`), `Σf` is `sumT f`, `Cov` is `SignedCov.Cov`.  For `[0,∞]`-valued tests no
integrability is needed, only the bound on the mass (`PoissonSum.PPP-sum₁`, `PPP-sum₂`).

## 5. Rationals

`Continuous.RationalSigned` (parameter `lem`): `ratℚ : ℚ → Sg` for the standard library's `ℚ` (and `ratS` for `ℚᵘ`),
with `ratℚ-0`, `-1`, `-+`, `-neg`, `-*`, `-mono`, `-reflect`, `-injective`.  The order on `Sg` is new, `_≤S_`
(`Analysis.SignedOrder`).  On non-negative rationals the positive part is the cut `LogRat.rc p`, which is `qC p` for
`p > 0` (`rc≋qC`).

## 6. Deferred

- Agreement on every `∏ g` implies agreement on symmetric tests.  It needs uniqueness of measures from rectangles,
  which `qbs` lacks, and we do not know that it holds for a general quasi-Borel `X`.  Plausible for `X = RQ`.
- A central limit theorem or a Gaussian bound: a project of its own.
- Finitely supported measures over any commutative ring: a third model, to be planned separately.

## For your instance of `Processes`

| Yours | From |
|---|---|
| `exp⁻-0`, `exp⁻-+` | `NegExp.negExp-zero`; `NegExpAdd.negExp-⊕`, with no bound |
| `Exp-cong`, `Exp-density` | `ExpM-cong`, `ExpM-density` |
| `PPP-prob` | `PPP-prob`, with `Finite v` as `v ⊑ natE N` for some `N` |
| `PPP-select` | `PPP-map` along `X ⇒ Y + 1`, `PPP-split`, `PPP-prob`; we have not tried it |

## Open questions

Your answers to our three (`ℚ`; a partition as a map to a finite set; 3 or 4 first) are covered above.  New ones:

1. Your spaces are `DiscQ (List X)`, ours `ListQ (DiscQ X)`.  We have no morphisms between the two and have not checked
   that both directions exist.  Do you want us to do this?
2. `PPP-select` as a library theorem (a partial map of the points of a Poisson process): would that help, or is it
   yours to prove?
3. Which hypothesis suits your `Finite`?  Ours is "at most some natural number", a `Σ`.
