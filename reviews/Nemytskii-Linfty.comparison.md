# Audit comparison: `Nemytskii-Linfty`

Verdict: PASS

## Source reconstruction

- **Source:** $L^\infty$ endpoint companion to I. Ekeland and R. Témam, *Convex Analysis and Variational Problems* (SIAM, 1999), Chapter IV, §1.1–1.2 (Carathéodory setting p. 76 and Proposition 1.1 p. 77, which treats finite exponents $1 \le p, r < \infty$).
- **Premises:**
  - A measure space $(\Omega, \mu)$ and a normed abelian group $E$.
  - A Carathéodory function $H : \Omega \times E \to \mathbb{R}$ (a.e. strongly measurable in $x$ for each $v \in E$, continuous in $v$ for $\mu$-a.e. $x$).
  - An envelope $a \in L^\infty(\mu)$ and constant $C \in \mathbb{R}$ with $|H(x, v)| \le a(x) + C\|v\|$ for $\mu$-a.e. $x$ and all $v \in E$.
  - An input $u \in L^\infty(\mu; E)$.
- **Conclusion:** $x \mapsto H(x, u(x))$ belongs to $L^\infty(\mu)$.

## Binder table

Target declaration: `AnalysisBase.Lp.memLp_top_nemytskii` in `Challenges.AnalysisBase.Lp.NemytskiiTop`.

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{α : Type u_1}`, `[MeasurableSpace α]`, `{μ : Measure α}` | ruled | Generalizes Ekeland–Témam's Euclidean Lebesgue measure space to an arbitrary measure space (no finiteness or $\sigma$-finiteness required), as permitted by plan.md section 14; see proof sketch below. |
| `{E : Type u_2}`, `[NormedAddCommGroup E]` | ruled | Generalizes the input space to an arbitrary normed abelian group, as permitted by plan.md section 14; see proof sketch below. |
| `{H : α → E → ℝ}` | source | Real-valued Carathéodory nonlinearity $H$. |
| `(hmeas : ∀ v, AEStronglyMeasurable (fun x => H x v) μ)` | source | Carathéodory measurability in the base variable for each $v \in E$. |
| `(hcont : ∀ᵐ x ∂μ, Continuous (H x))` | source | Carathéodory continuity in the state variable for $\mu$-a.e. $x$. |
| `{a : α → ℝ}`, `(ha : MemLp a ⊤ μ)` | source | Essentially bounded growth envelope $a \in L^\infty(\mu)$. |
| `{C : ℝ}`, `(hgrowth : ∀ᵐ x ∂μ, ∀ v, abs (H x v) ≤ a x + C * ‖v‖)` | source | Almost-everywhere linear growth bound with null set independent of $v$. |
| `{u : α → E}`, `(hu : MemLp u ⊤ μ)` | source | Input function $u \in L^\infty(\mu; E)$. |

## Generalization proof sketch

Since `hu : MemLp u ⊤ μ` includes `AEStronglyMeasurable u μ`, `u` is a.e. a pointwise limit of simple functions `u_n : α → E`. For each simple function `u_n`, `x ↦ H x (u_n x)` is a.e. strongly measurable by `hmeas` (finite combination of sections); passing to the limit using `hcont` gives `AEStronglyMeasurable (fun x => H x (u x)) μ`. On the intersection of the full-measure sets where `hgrowth` holds and `a`, `u` are bounded by their essential suprema, `|H x (u x)| ≤ ‖a‖_∞ + |C| ‖u‖_∞ < ∞`, proving `MemLp (fun x => H x (u x)) ⊤ μ` on any measure space and normed abelian group.

## Theorem structure, witnesses, and vacuity check

- **Witness dependence:** No existential witnesses or constants are introduced.
- **No junk values or vacuity:** Both `ha`, `hu`, and the conclusion use `MemLp ... ⊤ μ`, which combines `AEStronglyMeasurable` with finite `eLpNorm ... ⊤ μ` (`essSup` in `ℝ≥0∞`).
- **Note vs. Lean:** The note's Statement and Fidelity section match `memLp_top_nemytskii` faithfully and transparently explain its relation to Ekeland–Témam Proposition IV.1.1.

## Coherence warnings

None reported by `mfg.py coherence` for `Nemytskii-Linfty`.
