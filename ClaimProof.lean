module

public import Mathlib
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
public import OAI.NumberTheory.ExtendedRiemannHypothesis.FormalConjectures
public import ClaimProof.PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import ClaimProof.Papers.arxiv_2404_17250.ZetaExtremeMeasure
public import ClaimProof.Papers.arxiv_2404_17250.DirichletExtremeCount

@[expose] public section

/-! Proofs: the same declarations as Claim.lean (same names, same types), proved.

The conditional Lean proofs of Theorems 1.2 and 1.4 of Li–Zhao, arXiv:2404.17250, are ported
from `google-deepmind/formal-papers-2024` (Apache-2.0), commit
`386f845dce130a8604f86e8df99303918c544a9f`, package `arxiv/2404.17250`, together with its
dependency closure from `google-deepmind/formal-papers` (PaperLib, commit
`73c76b4ba5589d4214cc55baeacc7d3984d29c86`) and `TauCetiProject/TauCeti` (commit
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`).

The Riemann Hypothesis and the Generalized Riemann Hypothesis are discharged by
`OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` and by
`OAI.NumberTheory.GRH.generalized_riemann_hypothesis` transported to PaperLib's
`GeneralizedRiemannHypothesis` in `generalizedRiemannHypothesis_of_oai`. -/

namespace OAI.NumberTheory.GRH

/-- Every trivial zero of a Dirichlet L-function is a non-positive integer. -/
private lemma trivialZeros_le_zero {q : ℕ} (χ : DirichletCharacter ℂ q) {k : ℤ}
    (hk : k ∈ trivialZeros χ) : k ≤ 0 := by
  unfold trivialZeros at hk
  split_ifs at hk with hq hodd
  · rcases hk with ⟨n, rfl⟩
    omega
  · rcases hk with ⟨n, rfl⟩
    omega
  · rcases hk with ⟨n, rfl⟩
    omega

end OAI.NumberTheory.GRH

/-- PaperLib's Dirichlet GRH, proved from the OAI theorem. -/
theorem generalizedRiemannHypothesis_of_oai : _root_.GeneralizedRiemannHypothesis := by
  rw [generalizedRiemannHypothesis_iff_isPrimitive]
  intro N _ χ hχ s hs0 hs1 hL
  have hnt : s ∉ Int.cast '' OAI.NumberTheory.GRH.trivialZeros χ := by
    rintro ⟨k, hk, hks⟩
    have hk0 : k ≤ 0 := OAI.NumberTheory.GRH.trivialZeros_le_zero χ hk
    have hk0r : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    have hre : s.re = (k : ℝ) := by
      rw [← hks]
      simp
    linarith
  exact OAI.NumberTheory.GRH.generalized_riemann_hypothesis N χ hχ s hL hnt

namespace Papers.arxiv_2404_17250

/-- Theorem 1.2 of Li–Zhao, unconditional form. -/
theorem volume_largeLogDerivSet_ge {A β x ε : ℝ}
    (hA : 0 < A) (hβ0 : 0 < β) (hβ1 : β < 1) (hx : 0 < x) (hε : 0 < ε) :
    ∃ T₀ : ℝ, Real.exp (Real.exp (Real.exp 1)) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ENNReal.ofReal (T ^ (1 - (1 - β) * Real.exp (-x) - ε)) ≤
          MeasureTheory.volume (largeLogDerivSet A β T x) :=
  volume_largeLogDerivSet_ge_of_riemannHypothesis
    OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis hA hβ0 hβ1 hx hε

/-- Theorem 1.4 of Li–Zhao, unconditional form. -/
theorem card_largeLogDerivFinset_ge {A x ε : ℝ}
    (hA : 0 < A) (hx : 0 < x) (hε : 0 < ε) :
    ∃ q₀ : ℕ, 3 ≤ q₀ ∧
      ∀ {q : ℕ} [NeZero q], q₀ ≤ q → q.Prime →
        (q : ℝ) ^ (1 - Real.exp (-x) - ε) ≤ ((largeLogDerivFinset A q x).card : ℝ) :=
  card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis
    generalizedRiemannHypothesis_of_oai hA hx hε

end Papers.arxiv_2404_17250
