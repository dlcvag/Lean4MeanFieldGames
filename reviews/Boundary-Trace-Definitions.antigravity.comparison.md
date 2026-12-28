# Fidelity audit of `Boundary-Trace-Definitions`

Rechecked on 3 December 2026; the statement is unchanged.

## Premises from the source

- **Evans and Gariepy (2015), §2.1, Definition 2.1; §4.3, Theorem 4.6 & Definition 4.5 (pp. 156–157)**:
  - The $s$-dimensional Hausdorff measure $\mathcal{H}^s$ on $\mathbb{R}^m$ uses the normalization $\alpha(s) (\operatorname{diam} C / 2)^s$ with $\alpha(n) = \omega_n = \mathcal{L}^n(B(0, 1))$.
  - For a bounded open set $U \subseteq \mathbb{R}^m$ with Lipschitz boundary and $1 \le p < \infty$, a trace operator is a bounded linear operator $T : W^{1,p}(U) \to L^p(\partial U; \mathcal{H}^{m-1})$ such that $Tf = f|_{\partial U}$ $\mathcal{H}^{m-1}$-a.e. on $\partial U$ for all $f \in W^{1,p}(U) \cap C(\overline{U})$.
- **Evans (2010), §5.5, Theorem 1 (p. 272)**:
  - For a bounded open set $U \subseteq \mathbb{R}^m$ with $C^1$ boundary and $1 \le p < \infty$, a trace operator is a bounded linear operator $T : W^{1,p}(U) \to L^p(\partial U)$ satisfying (i) $Tu = u|_{\partial U}$ if $u \in W^{1,p}(U) \cap C(\overline{U})$ and (ii) $\|Tu\|_{L^p(\partial U)} \le C \|u\|_{W^{1,p}(U)}$.

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `n : ℕ` (ambient dimension $n + 1$) | `source` | Dimension $m = n + 1 \ge 1$ of $\mathbb{R}^{n+1}$ with $n$-dimensional boundary. |
| `Ω : Set (Ambient (n + 1))` in `boundaryMeasure` | `source` | Subset $U \subseteq \mathbb{R}^{n+1}$. |
| `Ω : Opens (Ambient (n + 1))` in `IsBoundaryTrace` | `source` | Open subset $U \subseteq \mathbb{R}^{n+1}$. |
| `p : ℝ≥0∞`, `[Fact (1 ≤ p)]` in `IsBoundaryTrace` | `ruled` | `plan.md` section 14 ("Exponents", "Endpoints"): allows $1 \le p \le \infty$; at $p = \infty$ the predicate remains well-posed and characterizes boundary restriction on bounded Lipschitz domains via continuous (Lipschitz) representatives. |
| `T : W1p volume Ω p →L[ℝ] Lp ℝ p (boundaryMeasure Ω)` in `IsBoundaryTrace` | `source` | Bounded linear operator $T : W^{1,p}(\Omega) \to L^p(\partial\Omega, \sigma)$. |

## Proof sketch for the `plan.md` section 14 generalization ($p = \infty$)

For $p = \infty$, every $u \in W^{1,\infty}(\Omega)$ on a bounded Lipschitz domain has a Lipschitz (hence continuous on $\overline{\Omega}$) representative $f$, which is unique on $\overline{\Omega}$ because $\Omega$ is open and Lebesgue measure gives positive measure to nonempty open sets; thus the condition `(T u : Ambient (n + 1) → ℝ) =ᵐ[boundaryMeasure Ω] f` for every continuous-on-$\overline{\Omega}$ representative $f$ of $u$ uniquely determines $T u$ in $L^\infty(\partial\Omega, \sigma)$ as well.

## Definition verdicts

- **Body:** Accurate. `surfaceHausdorff n = (volume (ball (0 : Ambient n) 1) / 2 ^ n) • μH[(n : ℝ)]` matches Evans–Gariepy's normalization $\frac{\omega_n}{2^n} \mu_H^n$ (including $n = 0$, where it equals counting measure on $\mathbb{R}$). `boundaryMeasure Ω = (surfaceHausdorff n).restrict (frontier Ω)` is $\mathcal{H}^n \llcorner \partial\Omega$. `IsBoundaryTrace Ω p T` states that $T u = f$ $\sigma$-a.e. whenever $f$ is continuous on $\overline{\Omega}$ and $u = f$ a.e. on $\Omega$.
- **Carrier / type:** `Measure (Ambient (n + 1))` for `surfaceHausdorff` and `boundaryMeasure`; `Prop` for `IsBoundaryTrace`.
- **Representative independence:** Completely representative-independent: both `TauCeti.W1p.value u` and `T u` are compared using `=ᵐ`. Moreover, any two functions continuous on $\overline{\Omega}$ that agree a.e. on the open set $\Omega$ agree everywhere on $\overline{\Omega}$, hence everywhere on $\partial\Omega$.
- **Characterization:** Characterizes the exact Hausdorff surface measure of Evans–Gariepy and the defining property of a boundary trace operator in Evans §5.5 Theorem 1 and Evans–Gariepy §4.3 Theorem 4.6 (with boundedness encoded by `→L[ℝ]`).
- **Arbitrary choices:** None. No `Classical.choose` or junk values appear.

## Source vs. note vs. Lean

- Source against note: Matches Evans–Gariepy §2.1 & §4.3 and Evans §5.5 accurately, with the dimension shift $\mathbb{R}^{n+1}$ and class-vs-representative convention explained in Fidelity.
- Note against Lean: All three declarations (`surfaceHausdorff`, `boundaryMeasure`, `IsBoundaryTrace`) match the note's Statement verbatim.
- Vacuity: Non-vacuous; trace operators exist on bounded Lipschitz domains (`Lipschitz-Domain-Trace`, `Lipschitz-Domain-Trace-Top`).

## Mechanical warnings

`mfg.py coherence` reports no argumentless `Prop` in closure. It reports a missing wikilink: `Boundary-Trace-Definitions: statement depends on Lipschitz-Boundary, but doesn't link to it` (due to `Ambient` being listed under `Lipschitz-Boundary`; the prose writes $\mathbb{R}^{n+1}$ directly, so mathematical fidelity is unaffected).

Verdict: PASS
