# Omega Theorems for Logarithmic Derivatives of Zeta and L-functions Near the 1-line

Unit `port-omega-log-derivative`, paper arXiv:2404.17250 by Zhonghua Li and Shengbo Zhao:
*Omega Theorems for Logarithmic Derivatives of Zeta and $L$-Functions Near the $1$-Line*.

## What is proved

`Claim.lean` states, without the Riemann Hypothesis or the Generalized Riemann Hypothesis:

- `volume_largeLogDerivSet_ge` — **Theorem 1.2** of the paper. For every real `A > 0`,
  `β ∈ (0, 1)`, `x > 0`, and `ε > 0`, for all sufficiently large `T`,
  ```
  volume { t ∈ [T^β, T] :
    (log₂ T / log₃ T) * ((exp A - 1) / A * log₃ T - x)
      ≤ -Re(ζ'/ζ(σ_A(T) + i t)) }
    ≥ T ^ (1 - (1 - β) * exp(-x) - ε),
  ```
  where `σ_A(T) = 1 - A / log₂ T`, `log₂ = log ∘ log`, `log₃ = log ∘ log ∘ log`. In the
  paper the right-hand side is `T ^ (1 - (1 - β) * exp(-x) + o(1))`.

- `card_largeLogDerivFinset_ge` — **Theorem 1.4** of the paper (the Dirichlet-character
  analogue). For every real `A > 0`, `x > 0`, and `ε > 0`, for every sufficiently large prime
  `q`,
  ```
  #{ χ (mod q) :
    (log₂ q / log₃ q) * ((exp A - 1) / A * log₃ q - x)
      ≤ -Re((L'/L)(σ_A(q), χ)) }
    ≥ q ^ (1 - exp(-x) - ε),
  ```
  where `σ_A(q) = 1 - A / log₂ q`. In the paper the right-hand side is
  `q ^ (1 - exp(-x) + o(1))` as prime `q → ∞`.

Both statements are the full theorem of the paper: no range, parameter, or character family is
weakened (the set in Theorem 1.4 is over all characters modulo `q`, exactly as in the paper).

### Package discrepancy settled in the statement

The `google-deepmind/formal-papers-2024` README records typographical slips in Section 6 of the
compiled source: the threshold in `Z_x` is printed with `(log T)^{-E}` instead of
`(log q)^{-E}`, and an intermediate bound keeps a spurious `(1 - β)` factor although
`κ = (1/(2A)) exp(-x + (log q)^{-E} + f(q))` has none. The formalized statement in
`largeLogDerivFinset` and Theorem 1.4 uses the modulus `q` and the exponent
`1 - exp(-x) - ε`, which is what Theorem 1.4 of the paper states.

## How the hypotheses are discharged

The conditional proofs are ported from `google-deepmind/formal-papers-2024` (package
`arxiv/2404.17250`, commit `386f845dce130a8604f86e8df99303918c544a9f`), which proves
`volume_largeLogDerivSet_ge_of_riemannHypothesis` and
`card_largeLogDerivFinset_ge_of_generalizedRiemannHypothesis` under explicit
`RiemannHypothesis` / `GeneralizedRiemannHypothesis` hypotheses.

- The Riemann Hypothesis is supplied by
  `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis` (type `_root_.RiemannHypothesis`).
- The Dirichlet Generalized Riemann Hypothesis is supplied by
  `OAI.NumberTheory.GRH.generalized_riemann_hypothesis` (primitive characters). The short bridge
  `generalizedRiemannHypothesis_of_oai` in `ClaimProof.lean` transports it to the
  `GeneralizedRiemannHypothesis` predicate used by the package, using the package's reduction to
  primitive characters and the fact that all trivial zeros are non-positive integers.

## Provenance and licences

- Paper: Zhonghua Li and Shengbo Zhao, arXiv:2404.17250 (CC BY 4.0).
- Conditional Lean proof ported from `google-deepmind/formal-papers-2024` (Apache-2.0), commit
  `386f845dce130a8604f86e8df99303918c544a9f`, package `arxiv/2404.17250`; vendored under
  `ClaimProof/Papers/arxiv_2404_17250/` with `ClaimProof/LICENSE-formal-papers-2024` and
  `ClaimProof/NOTICE-formal-papers-2024`.
- Dependency closure from `google-deepmind/formal-papers` (PaperLib, Apache-2.0), commit
  `73c76b4ba5589d4214cc55baeacc7d3984d29c86`, and `TauCetiProject/TauCeti` (Apache-2.0), commit
  `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`; vendored under `ClaimProof/PaperLib/` and
  `ClaimProof/TauCeti/` with their licences and notices.

## Provenance

The conditional argument is ported from https://github.com/google-deepmind/formal-papers-2024 at commit 386f845dce130a8604f86e8df99303918c544a9f. The whole conditional proof is taken from package arxiv/2404.17250 (13 Lean files, Apache-2.0). Its imported modules are vendored from google-deepmind/formal-papers (PaperLib, 34 files, commit 73c76b4ba5589d4214cc55baeacc7d3984d29c86) and TauCetiProject/TauCeti (741 files, commit d91980bdc255e6e50506be147ad9bcb88eb9fcc0), both Apache-2.0. Compared with those commits, imports and module headers were rewritten, set_option lines were added to many PaperLib and TauCeti files, and the statement's definitions were moved from Defs.lean to ClaimProof/OmegaDefs.lean. New here: ClaimProof.lean, which discharges the RH and GRH hypotheses from the OAI.NumberTheory theorems through a short bridge lemma. Its licence and notices are in `ClaimProof/`.
