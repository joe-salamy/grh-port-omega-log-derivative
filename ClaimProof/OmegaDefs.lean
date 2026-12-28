module

public import Mathlib

@[expose] public section

/-! Shared definitions for the port of Li–Zhao, arXiv:2404.17250. -/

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

end Papers.arxiv_2404_17250
