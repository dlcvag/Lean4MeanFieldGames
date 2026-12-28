# Audit comparison: `Lagrangian-Of-Perturbed-Problem`

Verdict: PASS

## Source reconstruction

- **Source:** I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter III, §3.1, Definition 3.1 (printed pp. 54–55).
- **Premises in source:**
  - Two real locally convex topological vector spaces $V$ and $Y$, with continuous dual $Y^*$ and duality pairing $\langle \cdot, \cdot \rangle$.
  - A perturbation function $\Phi : V \times Y \to \overline{\mathbb{R}} = [-\infty, +\infty]$.
  - Points $u \in V$ and $p^* \in Y^*$.
- **Definition in source:** The Lagrangian $L : V \times Y^* \to \overline{\mathbb{R}}$ associated with $\Phi$ is defined by
  $$L(u, p^*) = -\sup_{p \in Y} \bigl(\langle p^*, p \rangle - \Phi(u, p)\bigr) = -\Phi_u^*(p^*).$$

## Binder table

Target declaration: `AnalysisBase.Convex.lagrangian` in `AnalysisBase.Spec.Convex.Lagrangian`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{V : Type u_1}` | source | Primal space $V$ in Ekeland–Témam Chapter III, Definition 3.1. |
| `{Y : Type u_2}` | source | Perturbation space $Y$ in Ekeland–Témam Chapter III, Definition 3.1. |
| `[NormedAddCommGroup V]`, `[NormedSpace ℝ V]` | ruled | Real normed-space specialization of Ekeland–Témam's locally convex space $V$, matching the functional-analysis setting in plan.md section 14 (and stated explicitly in the note's Statement; note that the norm on `V` is not used in the body of `lagrangian` itself, only in downstream theorems). |
| `[NormedAddCommGroup Y]`, `[NormedSpace ℝ Y]` | ruled | Real normed-space specialization of Ekeland–Témam's locally convex space $Y$, matching the functional-analysis setting in plan.md section 14 and required to form `StrongDual ℝ Y`. |
| `(Φ : V × Y → EReal)` | source | Perturbation function $\Phi : V \times Y \to \overline{\mathbb{R}}$ in Definition 3.1. |
| `(u : V)` | source | Primal variable $u \in V$ in Definition 3.1. |
| `(pstar : StrongDual ℝ Y)` | source | Dual variable $p^* \in Y^*$ in Definition 3.1. |

## Definition verdicts

- **Body:** `-(⨆ p : Y, ((pstar p : EReal) - Φ (u, p)))`. Pass. Matches $L(u, p^*) = -\sup_{p \in Y}(\langle p^*, p \rangle - \Phi(u, p))$ exactly. Since `pstar p : ℝ` is finite, `(pstar p : EReal) - Φ (u, p)` never hits an indeterminate form in `EReal`: it yields `⊥` where `Φ (u, p) = ⊤` and `⊤` where `Φ (u, p) = ⊥`. Since `Y` is a normed group it is nonempty, so `⨆` is taken over a nonempty index type and agrees with Ekeland–Témam's extended-real supremum in all edge cases (e.g., identically `⊤` gives `L = ⊤`; any `⊥` value gives `L = ⊥`).
- **Carrier or type:** `EReal` (for inputs `Φ : V × Y → EReal`, `u : V`, `pstar : StrongDual ℝ Y`). Pass. Matches $\overline{\mathbb{R}} = [-\infty, +\infty]$ and the functional-analysis setting of plan.md section 14.
- **Well-defined independently of representatives:** Pass. No quotient or representative choice is involved; `lagrangian` operates directly on `Φ`, `u`, and `pstar`.
- **Characterizes what the source means:** Pass. The body is the literal defining equation (3.2) of Definition 3.1 in Ekeland–Témam (pp. 54–55).
- **Dependence on arbitrary choices or junk values:** Pass. Uses only the complete-lattice supremum `⨆` and negation in `EReal`, with no `Classical.choose`, no division by zero, and no junk default values.

## Note vs. Lean

The note's Statement and Fidelity section match `AnalysisBase.Convex.lagrangian` accurately (and the Statement explicitly specifies real normed spaces $V$ and $Y$).

## Coherence warnings

None reported by `mfg.py coherence` for `Lagrangian-Of-Perturbed-Problem`.
