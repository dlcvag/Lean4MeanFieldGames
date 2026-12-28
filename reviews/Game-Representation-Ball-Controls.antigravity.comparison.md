# Fidelity comparison: `Game-Representation-Ball-Controls`

- **Note:** `vault/PDEBase/HamiltonJacobi/Game-Representation-Ball-Controls.md`
- **Lean declaration:** `PDEBase.HamiltonJacobi.exists_measurable_ball_control_iff` in `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.lean` (lines 86–90)
- **Challenge config:** `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.json`
- **Source:** `tranHamiltonJacobiEquationsTheory2021` (`literature/books/Tran2021/chapter3-HJ.tex`, Remark 3.12, lines 601–603) — restricted pointwise version (`plan.md` section 7, decision of 22 November 2026)
- **Fingerprint:** `753249968451471d041d2ef55965c16bdf600ab923fe5c8e240b8cbd4963a820`

## Premises reconstructed from the source

From Tran (2021), Chapter 3, Section 3.2.1, Remark 3.12 (`chapter3-HJ.tex`, lines 601–603):

- In the game of Theorem 3.11 with $A = \overline{B}(0, R) \subset \mathbb{R}^n$, Remark 3.12 states that $a(\cdot) \in \mathcal{A}_t$ "means exactly that $a(\cdot) \in L^\infty([t, T], \mathbb{R}^n)$ with $\|a\|_{L^\infty} \le R$" (identifying controls that agree a.e. on $[t, T]$).
- The pointwise restriction characterizes globally defined measurable maps $a : \mathbb{R} \to \mathbb{R}^n$ that lift to measurable maps $\alpha : \mathbb{R} \to \overline{B}(0, R)$ (with the subspace Borel $\sigma$-algebra): such a lift exists if and only if $a$ is measurable and $\|a(s)\| \le R$ for every $s \in \mathbb{R}$.

## Lean statement

```lean
theorem exists_measurable_ball_control_iff {n : ℕ} {R : ℝ} {a : ℝ → EuclideanSpace ℝ (Fin n)} :
    (∃ α : ℝ → closedBall (0 : EuclideanSpace ℝ (Fin n)) R, Measurable α ∧ ∀ s,
        (α s : EuclideanSpace ℝ (Fin n)) = a s) ↔
      Measurable a ∧ ∀ s, ‖a s‖ ≤ R := by
  sorry
```

## Binder and hypothesis table

| Binder or hypothesis | Classification | Source justification |
|---|---|---|
| `{n : ℕ}` | typing | Dimension of $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`). |
| `{R : ℝ}` | typing | Radius of the closed ball $\overline{B}(0, R)$ (Remark 3.12, line 602; valid for all $R \in \mathbb{R}$, with both sides false when $R < 0$). |
| `{a : ℝ → EuclideanSpace ℝ (Fin n)}` | ruled | Pointwise map $\mathbb{R} \to \mathbb{R}^n$ rather than an $L^\infty([t, T]; \mathbb{R}^n)$ a.e. equivalence class; restricted pointwise form of Remark 3.12 allowed as a stepping stone under `plan.md` section 7 (decided 22 November 2026) and documented explicitly in Statement and Fidelity. |

## Stepping-stone criteria, proof sketch, witness dependencies, and edge cases

1. **Stepping-stone criteria (`plan.md` section 7, 22 November 2026).**
   - *Title / Statement names the restriction:* Statement plainly specifies maps $a : \mathbb{R} \to \mathbb{R}^n$, $\alpha : \mathbb{R} \to \overline{B}(0, R)$, $\alpha(s) = a(s)$ for every $s$, and $\|a(s)\| \le R$ for every $s \in \mathbb{R}$.
   - *Statement is true as written (proof sketch):* Since `closedBall (0 : EuclideanSpace ℝ (Fin n)) R` carries `Subtype.instMeasurableSpace`, which coincides with the Borel $\sigma$-algebra of the subspace topology (`Subtype.borelSpace`), `Subtype.val` is measurable and a map into the subtype is measurable iff its composition with `Subtype.val` is measurable (`Measurable.subtype_mk`). Thus `α` yields `a = Subtype.val ∘ α` measurable with `‖a s‖ = dist (α s).val 0 ≤ R`; conversely, measurable `a` with `∀ s, ‖a s‖ ≤ R` defines a measurable `α s := ⟨a s, ...⟩` with `(α s : ℝ^n) = a s`. When $R < 0$, `closedBall 0 R = ∅`, so no map `ℝ → closedBall 0 R` exists (LHS false) and `0 ≤ ‖a 0‖ ≤ R` is impossible (RHS false), so the equivalence holds for all $R \in \mathbb{R}$ and all $n \in \mathbb{N}$ (including $n = 0$).
   - *Fidelity states what the source says and that this note proves less:* Fidelity (item 2, line 28) explicitly quotes Remark 3.12's $L^\infty([t, T], \mathbb{R}^n)$ a.e. characterization and states verbatim that this pointwise version "proves less than the book's sentence", noting that passing from a.e. to everywhere bounded is a null-set change not included in this theorem.
2. **Witness dependencies.** Inside the LHS of `↔`, the witness `α` may depend on `(n, R, a)` and is independent of `s`.
3. **Non-vacuity and junk values.** Both sides hold for $a \equiv 0$ whenever $R \ge 0$ (and both sides are false when $R < 0$). No integrals, derivatives, or partial functions with junk defaults appear.
4. **Challenge configuration and mechanical checks.** `PDEBase.HamiltonJacobi.exists_measurable_ball_control_iff` is listed in `Challenges/PDEBase/HamiltonJacobi/GameRepresentation.json` (line 6) with `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`. `mfg.py coherence` reports 0 problems on this branch and no 0-argument `Prop` declarations are involved.

Verdict: PASS
