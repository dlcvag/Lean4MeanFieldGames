# FP-ENTROPY-CONTRACT Report

## Files written

### Challenge and configuration
- `Challenges/PDEBase/FokkerPlanck/EntropyDissipation.lean`: imports only `Mathlib` and `AnalysisBase.Spec.Domains.Torus`, declares all three proved theorems in `namespace PDEBase.FokkerPlanck` with character-for-character identical signatures and `sorry` proofs, and uses no file-level `variable` or `universe` lines.
- `Challenges/PDEBase/FokkerPlanck/EntropyDissipation.json`: configures `Challenges.PDEBase.FokkerPlanck.EntropyDissipation` against solution module `PDEBase.FokkerPlanck.EntropyDissipation` with all three theorem names and standard permitted axioms.

### Vault notes
- `vault/PDEBase/FokkerPlanck/Fokker-Planck-Entropy-Dissipation.md` → `PDEBase.FokkerPlanck.fokker_planck_entropy_dissipation`
- `vault/PDEBase/FokkerPlanck/Fokker-Planck-Log-Entropy-Dissipation.md` → `PDEBase.FokkerPlanck.fokker_planck_log_entropy_dissipation`
- `vault/PDEBase/FokkerPlanck/Fokker-Planck-Grad-Log-L2-Bound.md` → `PDEBase.FokkerPlanck.fokker_planck_grad_log_l2_bound`

All three notes use canonical bibliography key `GPV` (verified in `bibliography/mfgv10_nn.bib`), link `[[Smooth-Periodic-Function]]` and `[[Torus-Measure]]` in `## Statement` for the project definitions `AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`, and `AnalysisBase.Domains.euclideanCell`, and omit any generated section or `task` field.

## Unmatched items and blocking definitions

- **Results left out:** None. All three note names in `packet.toml` matched the three public theorems proved in `lean/PDEBase/FokkerPlanck/EntropyDissipation.lean`.
- **Headline results with no note name:** None. All other declarations in `lean/PDEBase/FokkerPlanck/EntropyDissipation.lean` are `private` helper lemmas, and no new public definitions were introduced.
- **Definitions blocking a challenge:** None. Every non-Mathlib constant in the three theorem signatures (`AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.euclideanCell`) lives in `AnalysisBase.Spec.Domains.Torus`.

## Build and validation

- Built `lake build Challenges.PDEBase.FokkerPlanck.EntropyDissipation` — succeeded with exit code 0 (only expected `sorry` and Mathlib-module warnings).
- Ran read-only Python validation via `tools/project.py` (`load_notes`, `load_challenges`, `bibliography_keys`) and `tools/book.py` (`check_statement`, `fragment`) — all three notes passed with zero errors, valid bibliography key `GPV`, and clean LaTeX fragments.
- Verified character-for-character equality of all three theorem signatures between `lean/PDEBase/FokkerPlanck/EntropyDissipation.lean` and `Challenges/PDEBase/FokkerPlanck/EntropyDissipation.lean`.

## Vacuity, fidelity, and notes for review

1. **Vacuous regime $\gamma \ge 1$ in `fokker_planck_grad_log_l2_bound`:** The theorem quantifies over all $\gamma > 0$, while assuming $\int_{(0,1]^d} m_0(x)\,dx = 1$ and $m_0(x) > \gamma$ for all $x$. For $\gamma \ge 1$, these hypotheses are incompatible for continuous $m_0$ (since the unit cell has measure $1$), so the inner universal statement is vacuously true for $\gamma \ge 1$. This mirrors `GPV` Corollary 4.6 (printed p. 37), which also states $m_0 > \gamma > 0$ and $\int_{\mathbb{T}^d} m_0 = 1$ without writing $\gamma < 1$. For every $0 < \gamma < 1$, the hypotheses are satisfiable (e.g., $m \equiv 1$, $m_0 \equiv 1$, $b \equiv 0$).
2. **Quantification of $C$ in `fokker_planck_grad_log_l2_bound`:** Both `C > 0` and `Cγ > 0` are quantified inside `{γ : ℝ} (hγ : 0 < γ)`, so the Lean signature formally allows $C$ to depend on $\gamma$ (though the proof gives the universal $C = 2$). In `GPV` Corollary 4.6, $C$ is implicitly independent of $\gamma$.
3. **Domain of $\phi$ in `fokker_planck_entropy_dissipation`:** `GPV` Proposition 4.4 (printed p. 36) writes $\phi \in C^2(\mathbb{R})$ while assuming $m > 0$; Lean uses `ContDiffOn ℝ 2 φ (Set.Ioi 0)`, which strictly generalizes $\phi \in C^2(\mathbb{R})$ and directly covers $1/z$, $\ln z$, and $z \ln z$.
4. **Typo in `GPV` proof prose (p. 36):** `GPV`'s prose proof of Proposition 4.5 prints $\phi(z) = 1/z^2$ and $\phi(z) = 1/z$, whereas displayed inequalities (4.7) and (4.8) correspond to $\phi(z) = 1/z$ and $\phi(z) = \ln z$, which are what Lean proves.
5. **Non-vacuity of derivatives, divisions, logarithms, and integrals:** Across all three theorems, $0 < T$ ensures `UniqueDiffOn ℝ (Set.Icc 0 T)` so `derivWithin` is a genuine derivative (and `ContDiffOn ℝ 1` is explicitly concluded for the entropy functionals in the first two theorems); `ContDiff ℝ 2` in space for $m$ and `ContDiffOn ℝ 1` for $b$ ensure genuine `partialDeriv` and `gradient` values; $m > 0$ prevents division by zero and keeps `Real.log (m (x, t))` in the smooth domain $(0, \infty)$; and continuity on $\mathbb{R}^d$ (and on $[0, T]$ for the time integrands in `fokker_planck_grad_log_l2_bound`) ensures genuine Bochner and interval integrability. Dimension $d = 0$ is allowed and holds trivially.
6. **Uncertainties:** None.
