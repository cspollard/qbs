# Plan 09: lemmas for the BH-weight note

Goal: the library lemmas requested in the "Draft report" of `bh-weight-note/Formalize.md` (items M1–M5), which
formalising that note needs.  Branch: `dev/bh-needs`.

Status (2026-12-31): M1–M5 are done; every module is `--safe` and type-checks on its own under the 2 GB cap.

## Items

| Item | Lemma | Modules (`Continuous/` unless said) |
|---|---|---|
| M3 | the reciprocal `WQ ⇒ WQ` | `Reciprocal` |
| M2 | symmetric integrands against exchangeable laws | `SymmetricInt`, `FinSum` |
| M4 | Cauchy–Schwarz and AM–HM in [0,∞] | `CauchySchwarz`, `Analysis/CauchySchwarzAlg` |
| M5 | law of total variance for a probability kernel | `TotalVar`, `AlmostFinite` |
| M1 | conditional expectation along a map into a retract of Cantor space | `CondExp` and below |

Not included: M6 (order statistics, only for the toy of the note) and the note's own theorems.

## M1: design

Radon–Nikodym on Cantor space for `q ≤ p` (both s-finite, `p` of finite mass), then conditional expectation as a
quotient of two densities.

1. `TestSeries`: the pointwise series of tests and its integral (monotone convergence).
2. `CantorCyl`: cylinder tests, and step functions of depth n (`stepH n c x = c (first n bits of x)`).
3. `CantorUnique`: two measures of finite mass that agree on every cylinder are equal (`UniquenessCantor.uniqR`).
4. `RadonNikodymStep`: `g n = q(cyl u) / p(cyl u)` on the cylinders u of depth n; `g n ≤ 1`,
   `∫ g n over cyl u = q(cyl u)` for `|u| ≤ n`, and `∫ g m · g n = ∫ (g m)²` for m ≤ n.
5. `RadonNikodym`: `∫ (g n)²` is increasing and bounded; along a subsequence with
   `∫ |Δ|² ≤ 4⁻ʲ` the differences are summable, so `g = g k₀ + Σ Δ⁺ − Σ Δ⁻` is finite almost everywhere and
   `∫ g over cyl u = q(cyl u)`.
6. `BorelRetract`: `Y` with `code : Y ⇒ ℛ`, `decode : ℛ ⇒ Y`; `WQ`, products and finite powers.
7. `CondExp`: with `p = code∘T` image of `(1 + w) · P`, `a` and `b` the densities of the images of `P` and `w · P`,
   `g = b / a`; `b = 0` where `a = 0`.

The limit is taken with series and `monus`, not with `limsup`, so that only monotone convergence is used.

## Outcome

- M1–M5 as above.  `RadonNikodym` needed two modules more than one: `RadonNikodymStep` (the densities at depth n) and
  `RadonNikodymLim` (the subsequence and the tails).
- The top theorems are `RadonNikodym.radon-nikodym`, `CondExp.cond-exp` / `cond-expⁿ` and `TotalVar.total-var`.
- M3 turned out to need only `LogRecip.recC`; `recC-bndQ` moved there from `ExpFamilyRate`.
- `cond-exp` asks for an s-finite `P` of finite mass and `∫ w dP` finite.  No independence or densities are assumed.

## Left open

- `g` is not shown unique `P`-almost everywhere, and nothing connects `cond-exp` with `TotalVar.condMean` or with
  signed `w` (apply it to the two parts).
- The note's own theorems: see `NEXT.md`.
