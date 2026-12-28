# Fidelity audit: `Maximal-Subsolution-On-Set`

Rechecked on 13 December 2026 against fingerprint `0e7f6394a0053b90c00639a524025cf4a504493c66560ee4aeba0d51a9cad55f` (since `aacbe1cb`): the Lean bodies and types of `constrainedSubsolutions`, `criticalSubsolutionLevelOn`, and `maximalSubsolutionOn` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:71–95`) are unchanged. Commit `de41855ec` updated only the docstrings and vault prose to cite misprint row 46 (`paper_registry/misprints/Tran2021.md`, justified against `appendix-HJ-notions.tex:186–223`), fix the line references (`1914–1919`, `1928–1931`), and expand the junk-value discussion (`TRAN-THM-2-52-ATTAINED`). Every binder row and separate definition verdict remains PASS.

- **Note:** `vault/PDEBase/HamiltonJacobi/Maximal-Subsolution-On-Set.md`
- **Declarations:** `PDEBase.HamiltonJacobi.constrainedSubsolutions`, `PDEBase.HamiltonJacobi.criticalSubsolutionLevelOn`, `PDEBase.HamiltonJacobi.maximalSubsolutionOn` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:71–95`)
- **Challenge:** none (library specification definitions in `Spec/`)
- **Source:** Hung V. Tran, *Hamilton–Jacobi Equations: Theory and Applications* (`tranHamiltonJacobiEquationsTheory2021`), `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 "Generalizations": problem `eq:max sub K` (lines 1914–1919), critical level $\mu_*(K)$ (lines 1928–1931), and Definition 2.51 (lines 1934–1941)
- **Misprints checked:** `paper_registry/misprints/Tran2021.md` row 46 ($C^{0,1}(\mathbb{R}^n \setminus K)$ reading, verified against `appendix-HJ-notions.tex:186–223`)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `0e7f6394a0053b90c00639a524025cf4a504493c66560ee4aeba0d51a9cad55f` (earlier audit at `aacbe1cb`: `f341793b7be3ea4f7168d4ba612d722aca52f70393a1de18380ad51234cffab4`)
- **Date:** 2026-12-13

Verdict: PASS

## Source premises (reconstructed before reading Lean)

In `literature/books/Tran2021/chapter2-HJ.tex`, Section 2.7 "Generalizations" (lines 1913–1946):
- Given a Hamiltonian $H : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{R}$, a constant $\mu \in \mathbb{R}$, and a closed constraint set $K \subset \mathbb{R}^n$, consider the problem `\eqref{eq:max sub K}`:
  $$H(x, Du) = \mu \quad \text{in } \mathbb{R}^n \setminus K, \qquad u \le 0 \quad \text{on } K.$$
- Critical level (lines 1929–1931):
  $$\mu_*(K) = \inf \bigl\{ \mu \in \mathbb{R} : \text{there is a subsolution } u \in \mathrm{Lip}(\mathbb{R}^n) \text{ to } \eqref{eq:max sub K} \bigr\}.$$
- Definition 2.51 (lines 1934–1941): for $\mu \ge \mu_*(K)$ and $x \in \mathbb{R}^n$,
  $$m_\mu(x, K) = \sup \bigl\{ u(x) : u \in C(\mathbb{R}^n) \cap C^{0,1}(\mathbb{R}^n \setminus K) \text{ is a viscosity subsolution to } \eqref{eq:max sub K} \bigr\}.$$

## Binder and hypothesis table

Every binder of `constrainedSubsolutions`, `criticalSubsolutionLevelOn`, and `maximalSubsolutionOn` (`lean/PDEBase/Spec/HamiltonJacobi/MaximalSubsolutionFormulas.lean:71–95`; no project-defined structures appear in the binders):

| Binder or hypothesis | Lean signature | Classification | Notes |
| --- | --- | --- | --- |
| `n` | `{n : ℕ}` | source | Spatial dimension $n$ of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `H` | `(H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)` | source | Static Hamiltonian $H(x, p)$ (lines 1916–1941). |
| `μ` | `(μ : ℝ)` (`constrainedSubsolutions`, `maximalSubsolutionOn`) | source | Energy level $\mu \in \mathbb{R}$ (totalized beyond $\mu \ge \mu_*(K)$, disclosed in `## Fidelity`). |
| `K` | `(K : Set (EuclideanSpace ℝ (Fin n)))` | source | Constraint set $K \subseteq \mathbb{R}^n$ (totalized beyond closed sets; downstream theorems assume `IsClosed K` and `K.Nonempty`). |
| `x` | `(x : EuclideanSpace ℝ (Fin n))` (`maximalSubsolutionOn`) | source | Evaluation point $x \in \mathbb{R}^n$ (line 1936). |

No `excess` hypotheses appear.

## Separate definition verdicts

1. **Body — PASS:**
   - `constrainedSubsolutions H μ K`: `{u | Continuous u ∧ LocallyLipschitzOn Kᶜ u ∧ IsStaticViscositySubsolution Kᶜ (fun x _ p => H x p - μ) u ∧ ∀ x ∈ K, u x ≤ 0}`. Matches Tran's $C(\mathbb{R}^n) \cap C^{0,1}(\mathbb{R}^n \setminus K)$ viscosity subsolutions of `\eqref{eq:max sub K}` with $C^{0,1}(\mathbb{R}^n \setminus K)$ read as `LocallyLipschitzOn Kᶜ` (explicitly disclosed and justified in `## Fidelity` item 2). When $K$ is closed, $K^c$ is open, so `frechetSuperdiffWithin Kᶜ` coincides with the ambient Fréchet superdifferential of Tran Definition 1.9.
   - `criticalSubsolutionLevelOn H K`: `sInf {μ | ∃ u, (∃ C : NNReal, LipschitzWith C u) ∧ IsStaticViscositySubsolution Kᶜ (fun x _ p => H x p - μ) u ∧ ∀ x ∈ K, u x ≤ 0}`. Since global Lipschitzness implies continuity on $\mathbb{R}^n$ and local Lipschitzness on $K^c$, this matches Tran's $\mu_*(K)$ (line 1930) and `## Statement` item 2 identically.
   - `maximalSubsolutionOn H μ K x`: `sSup ((fun u => u x) '' constrainedSubsolutions H μ K)`. Matches Tran's Definition 2.51 (lines 1937–1940) verbatim.
2. **Carrier / type — PASS:**
   - `constrainedSubsolutions : Set (EuclideanSpace ℝ (Fin n) → ℝ)`, `criticalSubsolutionLevelOn : ℝ`, and `maximalSubsolutionOn : ℝ`, matching the source's set of functions and real-valued quantities.
3. **Well-defined independently of representatives — PASS:**
   - All three definitions operate directly on functions `EuclideanSpace ℝ (Fin n) → ℝ`, sets `Set (EuclideanSpace ℝ (Fin n))`, and real numbers, with no quotient representatives involved.
4. **Characterizes what the source means — PASS:**
   - Exact characterization of Tran's constrained subsolution class, critical level $\mu_*(K)$, and maximal subsolution $m_\mu(x, K)$ of Definition 2.51.
5. **Dependence on arbitrary choice / junk values — PASS:**
   - No `Classical.choose` is used. Both `sInf` (in `criticalSubsolutionLevelOn`) and `sSup` (in `maximalSubsolutionOn`) evaluate to Lean's fallback `0` on empty or unbounded sets; this is explicitly disclosed in `## Statement` (items 2 and 3), `## Fidelity` (item 2), and the Lean docstrings (`MaximalSubsolutionFormulas.lean:79, 89–90`).
   - Note for downstream theorems: for unbounded closed $K$ at the critical level $\mu = \mu_*(K)$, `constrainedSubsolutions H μ K` can be empty so `maximalSubsolutionOn H μ K` falls back to `0`; the definition itself is sound and accurately discloses the fallback, while the downstream Theorem 2.52 (`Maximal-Subsolution-On-Set-Solution`) now guards nonemptiness (`TRAN-THM-2-52-ATTAINED`).

## Vault note and mechanical `mfg.py coherence` check

- `vault/PDEBase/HamiltonJacobi/Maximal-Subsolution-On-Set.md` matches the three Lean definitions accurately and discloses local Lipschitzness on $K^c$, totalization in $\mu$, and the `sInf`/`sSup` fallback values. The line references in `## Fidelity` item 1 are now corrected (`1914–1919`, `1928–1931`), and `## Fidelity` item 2 documents row 46 and `TRAN-THM-2-52-ATTAINED`.
- `python3 tools/mfg.py coherence` reports `coherence: 1517 notes, 0 problems` with zero mechanical warnings on `Maximal-Subsolution-On-Set`.
