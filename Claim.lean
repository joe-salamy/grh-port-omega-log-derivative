module

public import Mathlib

@[expose] public section

/-! Statement of record (Palomar's Challenge): the paper's theorems WITHOUT its RH/GRH hypothesis.
Mathlib imports only; theorems end in `:= by sorry`.

Zhonghua Li and Shengbo Zhao, *Omega Theorems for Logarithmic Derivatives of Zeta and
$L$-Functions Near the $1$-Line*, arXiv:2404.17250.

- Theorem 1.2: assuming RH, for every `A > 0`, `β ∈ (0, 1)`, `x > 0` and `ε > 0`, the
  measure of the set of heights `t ∈ [T^β, T]` where `-Re(ζ'/ζ(σ_A(T) + it))` is at least
  `(log_2 T / log_3 T) * ((e^A - 1) / A * log_3 T - x)` is at least
  `T ^ (1 - (1 - β) * exp(-x) - ε)` for all sufficiently large `T`.
- Theorem 1.4: assuming GRH, for every `A > 0`, `x > 0` and `ε > 0`, the number of Dirichlet
  characters `χ` modulo a prime `q` whose logarithmic derivative at `σ_A(q)` satisfies the
  analogous lower bound is at least `q ^ (1 - exp(-x) - ε)` for all sufficiently large
  primes `q`.

The paper states these with `T ^ (1 - (1 - β) * exp(-x) + o(1))` and
`q ^ (1 - exp(-x) + o(1))`; the `ε` formulation is the standard equivalent form. The
Riemann Hypothesis and the Generalized Riemann Hypothesis are discharged unconditionally in
`ClaimProof.lean`. -/

open Complex MeasureTheory

namespace Papers.arxiv_2404_17250

/-- Doubly iterated natural logarithm $\log_2 x := \log(\log x)$ on $\mathbb{R}$. -/
noncomputable def iterLog2 (x : ℝ) : ℝ :=
  Real.log (Real.log x)

/-- Triply iterated natural logarithm $\log_3 x := \log(\log(\log x))$ on $\mathbb{R}$. -/
noncomputable def iterLog3 (x : ℝ) : ℝ :=
  Real.log (Real.log (Real.log x))

/-- Near-$1$-line abscissa $\sigma_A(T) := 1 - A / \log_2 T$ for the Riemann zeta function. -/
noncomputable def sigmaNearOneZeta (A T : ℝ) : ℝ :=
  1 - A / iterLog2 T

/-- Near-$1$-line abscissa $\sigma_A(q) := 1 - A / \log_2 q$ for Dirichlet $L$-functions modulo
$q$. -/
noncomputable def sigmaNearOneDirichlet (A : ℝ) (q : ℕ) : ℝ :=
  1 - A / iterLog2 (q : ℝ)

/-- The set $\mathcal{M}(T, x)$ of heights $t \in [T^\beta, T]$ where
$-\mathrm{Re}(\zeta'/\zeta(\sigma_A(T) + it))$ exceeds
$(\log_2 T / \log_3 T)(((e^A - 1)/A) \log_3 T - x)$. -/
noncomputable def largeLogDerivSet (A β T x : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc (T ^ β) T ∧
    (iterLog2 T / iterLog3 T) * ((Real.exp A - 1) / A * iterLog3 T - x) ≤
      -(logDeriv riemannZeta ((sigmaNearOneZeta A T : ℂ) + (t : ℂ) * Complex.I)).re}

/-- The finite set $\mathcal{N}(q, x)$ of Dirichlet characters $\chi$ modulo $q$ for which
$-\mathrm{Re}(L'/L(\sigma_A(q), \chi))$ exceeds
$(\log_2 q / \log_3 q)(((e^A - 1)/A) \log_3 q - x)$. -/
noncomputable def largeLogDerivFinset (A : ℝ) (q : ℕ) [NeZero q] (x : ℝ) :
    Finset (DirichletCharacter ℂ q) :=
  @Finset.filter (DirichletCharacter ℂ q)
    (fun χ ↦ (iterLog2 (q : ℝ) / iterLog3 (q : ℝ)) *
      ((Real.exp A - 1) / A * iterLog3 (q : ℝ) - x) ≤
      -(logDeriv χ.LFunction (sigmaNearOneDirichlet A q : ℂ)).re)
    (Classical.decPred _) Finset.univ

/-- Theorem 1.2 of Li–Zhao (arXiv:2404.17250), unconditional form. -/
theorem volume_largeLogDerivSet_ge {A β x ε : ℝ}
    (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (T ^ (1 - (1 - β) * Real.exp (-x) - ε)) ≤
          MeasureTheory.volume (largeLogDerivSet A β T x) := by
  sorry

/-- Theorem 1.4 of Li–Zhao (arXiv:2404.17250), unconditional form. -/
theorem card_largeLogDerivFinset_ge {A x ε : ℝ}
    (hA : 0 < A) (hx : 0 < x) (hε : 0 < ε) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧
      ∀ {q : ℕ} [NeZero q], q₀ ≤ q → q.Prime →
        (q : ℝ) ^ (1 - Real.exp (-x) - ε) ≤ ((largeLogDerivFinset A q x).card : ℝ) := by
  sorry

end Papers.arxiv_2404_17250
