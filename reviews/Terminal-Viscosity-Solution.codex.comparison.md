# Fidelity comparison: Terminal-Viscosity-Solution

## Source premises reconstructed before opening the note or Lean

Source: `literature/books/Tran2021/chapter3-HJ.tex`, Chapter 3, with bibliography key `tranHamiltonJacobiEquationsTheory2021` (Tran, AMS GSM 213, 2021). The source was read from the main checkout's literature directory because this worktree has no literature directory. All statements use finite-dimensional Euclidean space R^n, the Euclidean norm and inner product.

Definition `def_viscosity_terminal` in Section 3.1 fixes T>0, continuous H:R^n×R^n→R, bounded Lipschitz g, and u∈BUC(R^n×[0,T]). For every C1 test function and every interior contact point, a strict upper contact gives phi_t+H(x,Dphi)≥0 and a strict lower contact gives ≤0; subsolutions satisfy u(x,T)≤g(x), supersolutions ≥g(x), and solutions satisfy both. The display prints H(Du), omitting x and using Du despite u only being BUC: its intended test-gradient reading is confirmed by the proof of `thm:value functions games`, which uses H(x0,Dphi). Contact equality can be imposed by shifting the test by a constant. Strict and non-strict local tests are equivalent by a small positive/negative squared-distance perturbation with zero derivative at the point.

## Binder and hypothesis inventory

| Binder or hypothesis | Classification |
|---|---|
| `d : ℕ` | standing |
| `I : Set ℝ` | ruled (plan.md section 14; reusable concrete time domains, equivalence on open strips proved below) |
| `H : ℝ → ℝᵈ → (ℝᵈ →L[ℝ] ℝ) → ℝ` | ruled (plan.md section 14; Euclidean time-dependent PDE predicate, source recovered by ignoring time) |
| `u : ℝ × ℝᵈ → ℝ` | source |
| Test function `φ` (or ψ for the supersolution) | source |
| `ContDiff ℝ 1 φ` | source |
| Contact time `t₀` | source |
| `t₀ ∈ I` | source |
| Contact location `x₀` | source |
| `IsLocalMax (u-φ) (t₀,x₀)` | source |
| `IsLocalMin (u-φ) (t₀,x₀)` | source |
| Solution conjunct: subsolution predicate | source |
| Solution conjunct: supersolution predicate | source |
| `ContinuousLinearMap.inr` and covector representation | typing |

Verdict: PASS — the note accurately describes an interior PDE predicate and explicitly separates it from the full BUC terminal-value problem in the source.

## Source against note; note against Lean

Checked `lean/PDEBase/Spec/HamiltonJacobi/TerminalViscosity.lean:43`, `:61`, `:76` against Definition 3.1 and Remark 3.2 (`chapter3-HJ.tex:118`). There is no challenge. The source’s mistaken H(Du) is corrected to the test gradient with spatial argument, as already recorded in `paper_registry/misprints/Tran2021.md`, row 8, `TRAN-DEF-TEST-GRADIENT`; the source’s proof at lines 440–447 independently confirms this reading. The note reports it rather than silently repairing it.

The definition’s subsolution residual is ≥0 at upper contacts and its supersolution residual ≤0 at lower contacts. Time is the first coordinate. `fderiv φ (t₀,x₀) (1,0)` is the time derivative; composition with `ContinuousLinearMap.inr` is the spatial derivative, a genuine linear functional. No derivative of u is used. The conjunction defining a solution adds no hidden assumptions.

The note says explicitly that BUC and terminal inequalities are separate. Recombining the subpredicate with BUC and u(T)≤g, or the superpredicate with BUC and u(T)≥g, gives the source definition on (0,T). This is not approval of the raw predicate as a complete boundary-value problem. The time-dependent Hamiltonian remains in a concrete Euclidean cylinder and accommodates time reversal; `plan.md` section 14 permits this readable reusable setting. On general time sets the note specifies ambient extrema and makes no claim of intrinsic extension-independence at boundary times.

## Equivalence proof sketch and separate verdicts

For an interior point, subtract the contact discrepancy from the test to obtain equality. Add ε times the squared space-time distance to an upper test (subtract for a lower test): contact becomes strict with the same derivative. Conversely strict tests are a subset of local tests. A smooth cutoff equal to one near the contact point extends a locally defined C1 test to all space-time without changing its germ; on an open time strip ambient and relative extrema coincide. These facts verify the changed test-function presentation, without requiring an extra regularity assumption on u.

Body: PASS for all three predicates, including signs. Carrier/type: PASS for the stated interior predicates on functions and covectors. Representative independence: PASS for functions, with no a.e. quotient; on open strips the predicate depends only on the restriction there. Characterization: PASS after reattaching the explicitly separate BUC and terminal conditions; arbitrary I is an explicitly described extension. Arbitrary choice: PASS; no choice, integral or division occurs. `ContDiff ℝ 1 φ` guarantees the derivatives are genuine.

H=0,u=0 is a witness. For H(t,x,p)=-p(e₁), u=x₁+t has zero residual; u=x₁-t gives -2 and fails the subtest φ=u, as the note says. An empty I makes the raw interior predicate vacuous, correctly and explicitly a consequence of the arbitrary-set formulation, while theorems use T>0 and I=(0,T). No hidden nullary proposition, weak target, compact-support convention, L∞ duality or weak-L1 compactness is involved.

## Mechanical check and limits

`mfg.py coherence` completed with 1173 notes, 0 problems, and no mechanical warnings (including no nullary Prop warning for these declarations). It reported 448 upstream declarations lacking notes project-wide, without a statement-specific warning. This is a source/statement audit, not a fresh kernel replay. No other system’s comparison was read. The final comparison is checked with `mfg.py audit-form`.
