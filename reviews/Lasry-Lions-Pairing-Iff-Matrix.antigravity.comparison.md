# Fidelity audit: `Lasry-Lions-Pairing-Iff-Matrix`

- **Note:** `vault/MFG/Uniqueness/Lasry-Lions-Pairing-Iff-Matrix.md`
- **Declaration:** `MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg` (`lean/MFG/Uniqueness/LasryLionsMatrix.lean:35-41`)
- **Challenge:** `Challenges/MFG/Uniqueness/LasryLionsMatrix.lean:21-28`, config `Challenges/MFG/Uniqueness/LasryLionsMatrix.json`
- **Source:** None printed (`sources: []`, tagged `project-lemma` under `plan.md` section 7, line 550; generalizes the $d = 2$ instance of a private paper formalization to any real normed space $E$ under `plan.md` section 14)
- **System / worker:** `antigravity` / `antigravity-audit-1`
- **Fingerprint:** `a626ace6ca42e844234e57fdbc5732972e2b05cc61a9b9ce93cd6e6c467f5eba`
- **Date:** `2026-12-15`

Verdict: PASS

## 1. Premises (before reading Lean)

This note is a `project-lemma` with no printed source (`sources: []`). For a fixed spatial point $x$, write $G(m, p) = H(x, p, m)$ on an open convex set $S \subseteq \mathbb{R} \times E$, where $E$ is a real normed space (in the mean-field game application, $E = \mathbb{R}^d$), and assume $G$ is of class $C^2$ on $S$. Then the Lasry–Lions pairing
$$\mathcal{D}(z_1, z_2) = -(G(z_1) - G(z_2))(m_1 - m_2) + \bigl(m_1\,\partial_p G(z_1) - m_2\,\partial_p G(z_2)\bigr)(p_1 - p_2), \qquad z_i = (m_i, p_i),$$
is nonnegative for all $z_1, z_2 \in S$ if and only if, for every $z = (m, p) \in S$, $\mu \in \mathbb{R}$, and $\pi \in E$,
$$-\partial_m G(z)\,\mu^2 + m\,\mu\,\partial_m \partial_p G(z)(\pi) + m\,\partial_{pp}^2 G(z)(\pi, \pi) \ge 0.$$
When $E = \mathbb{R}^d$, this pointwise quadratic-form condition is positive semidefiniteness at every point of $S$ of the symmetric $(d+1)\times(d+1)$ matrix
$$M_H = \begin{pmatrix} -\partial_m H & \tfrac{m}{2}\,\partial_m D_p H^\top \\ \tfrac{m}{2}\,\partial_m D_p H & m\,D^2_{pp} H \end{pmatrix}.$$

## 2. Binder and hypothesis table

Every binder and hypothesis of `MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg` (`Challenges/MFG/Uniqueness/LasryLionsMatrix.lean:16, 21-28`):

| Binder or hypothesis | Classification | Notes |
| --- | --- | --- |
| `{E : Type*}` | `ruled (plan.md, section 7, line 550; plan.md, section 14)` | Real normed space generalizing $\mathbb{R}^d$ (no geometry or completeness enters; proved in the proof sketch below). |
| `[NormedAddCommGroup E]` | `typing` | Normed additive group structure on `E` needed to form `fderiv ℝ G` on `ℝ × E`. |
| `[NormedSpace ℝ E]` | `typing` | Real normed vector space structure on `E` needed for `fderiv ℝ G` and `Convex ℝ S`. |
| `{S : Set (ℝ × E)}` | `ruled (plan.md, section 7, line 550)` | Domain of `(m, p)` pairs in the project lemma (not restricted to `m > 0`). |
| `(hSo : IsOpen S)` | `ruled (plan.md, section 7, line 550)` | Openness of `S` (necessary for the forward direction and so first and second Fréchet derivatives at points of `S` are genuine). |
| `(hSc : Convex ℝ S)` | `ruled (plan.md, section 7, line 550)` | Convexity of `S` (necessary for the converse direction, keeping line segments inside `S`). |
| `{G : ℝ × E → ℝ}` | `ruled (plan.md, section 7, line 550)` | Hamiltonian slice $G(m, p) = H(x, p, m)$ at fixed $x$. |
| `(hG : ContDiffOn ℝ 2 G S)` | `ruled (plan.md, section 7, line 550)` | $C^2$ regularity of `G` on `S`, ensuring genuine first and second Fréchet derivatives at every `z ∈ S`. |

## 3. Constants and witness dependencies

None; the conclusion is an equivalence (`↔`) between two universally quantified inequalities, with no existential constants or witnesses.

## 4. Proof sketch (project-lemma and section-14 generalization check)

1. For $z = (z_1, z_2) \in S$ and $w = (\mu, \pi) \in \mathbb{R} \times E$, set
   $$P(z, w) = -G(z)\,\mu + z_1\,DG(z)(0, \pi).$$
   Then $P(z, s w) = s P(z, w)$ for $s \in \mathbb{R}$, and $P(z_1, z_1 - z_2) - P(z_2, z_1 - z_2) = \mathcal{D}(z_1, z_2)$.
2. Because $S$ is open (`hSo`) and $G \in C^2(S)$ (`hG`), at every $y \in S$, both $G$ and $DG$ are Fréchet differentiable at $y$. Along the affine line $\gamma(s) = x + s w$, whenever $\gamma(t) = y \in S$, the chain and product rules give
   $$\frac{d}{ds}\Big|_{s=t} P(x + s w, w) = -DG(y)(w)\,\mu + \mu\,DG(y)(0, \pi) + y_1\,D(DG)(y)(w)(0, \pi).$$
   Splitting $w = \mu (1, 0) + (0, \pi)$ by linearity gives $DG(y)(w) = \mu\,DG(y)(1, 0) + DG(y)(0, \pi)$, so the $\pm \mu\,DG(y)(0, \pi)$ terms cancel, leaving
   $$Q(y, w) := -DG(y)(1, 0)\,\mu^2 + y_1\,\mu\,D^2 G(y)(1, 0)(0, \pi) + y_1\,D^2 G(y)(0, \pi)(0, \pi).$$
3. **($\Rightarrow$):** Fix $z \in S$ and $w = (\mu, \pi) \in \mathbb{R} \times E$. Since $S$ is open, $z + t w \in S$ for all sufficiently small $t > 0$. The hypothesis gives $0 \le \mathcal{D}(z + t w, z) = t\bigl(P(z + t w, w) - P(z, w)\bigr)$; dividing by $t^2 > 0$ and letting $t \to 0^+$ yields $\frac{d}{ds}\big|_{s=0} P(z + s w, w) = Q(z, w) \ge 0$.
4. **($\Leftarrow$):** Fix $z_1, z_2 \in S$ and let $w = z_1 - z_2$. By convexity of $S$ (`hSc`), $\gamma(t) = z_2 + t w \in S$ for all $t \in [0, 1]$, so $\phi(t) = P(z_2 + t w, w)$ is continuous on $[0, 1]$ and differentiable on $[0, 1]$ with derivative $\phi'(t) = Q(z_2 + t w, w) \ge 0$. The one-dimensional mean value theorem (requiring no completeness of $E$) gives $\mathcal{D}(z_1, z_2) = \phi(1) - \phi(0) \ge 0$.
5. **Matrix identification ($E = \mathbb{R}^d$):** For $\xi = (\mu, \pi)^\top \in \mathbb{R} \times \mathbb{R}^d$ and the symmetric $(d+1)\times(d+1)$ matrix
   $$M_H = \begin{pmatrix} -\partial_m H & \tfrac{m}{2}\,\partial_m D_p H^\top \\ \tfrac{m}{2}\,\partial_m D_p H & m\,D^2_{pp} H \end{pmatrix},$$
   expanding $\xi^\top M_H \xi$ yields $-\partial_m H\,\mu^2 + \tfrac{m}{2}\,\mu\,(\partial_m D_p H \cdot \pi) + \tfrac{m}{2}\,\mu\,(\partial_m D_p H \cdot \pi) + m\,D^2_{pp} H(\pi, \pi)$, matching the right-hand side term by term.
6. **Necessity of hypotheses:** Both `IsOpen S` and `Convex ℝ S` are necessary: on the singleton $S = \{(0, 0)\}$ with $G(m, p) = m$, the pairing vanishes trivially on $S \times S$ while $-\partial_m G(0, 0)\,\mu^2 = -\mu^2 < 0$; on the non-convex disconnected set $S = ((-2, -1) \cup (1, 2)) \times \mathbb{R}$ with $G(m, p) = 1$ for $m > 0$ and $G(m, p) = 0$ for $m < 0$, $G$ is locally constant ($C^2$ on $S$) so the quadratic form vanishes identically, whereas $\mathcal{D}((3/2, 0), (-3/2, 0)) = -(1 - 0)(3/2 - (-3/2)) = -3 < 0$.

## 5. Comparison checks

- **Project-lemma compliance (`plan.md` section 7, line 550):** Passed. `vault/MFG/Uniqueness/Lasry-Lions-Pairing-Iff-Matrix.md` carries `project-lemma` in `tags`, sets `sources: []`, and `## Fidelity` explains clearly that it is a project lemma generalizing a $d = 2$ paper formalization to any dimension (and real normed space $E$ per `plan.md` section 14).
- **Note against Lean:** Exact match between `## Statement` and `Challenges/MFG/Uniqueness/LasryLionsMatrix.lean:21-28` (and identical to `lean/MFG/Uniqueness/LasryLionsMatrix.lean:35-41`). All linked notes (`Lasry-Lions-Monotone-Condition`, `Lasry-Lions-Antitone-In-Density`, `Lasry-Lions-Momentum-Gradient-Monotone`, `Monotone-Derivative-Criterion`) exist in `vault/`.
- **Vacuity and no junk values:** `IsOpen S` and `ContDiffOn ℝ 2 G S` ensure `ContDiffAt ℝ 2 G z` at every `z ∈ S`, so `fderiv ℝ G z` and `fderiv ℝ (fderiv ℝ G) z` are genuine Fréchet derivatives with no junk values. Non-vacuous and non-tautological:
  1. Separable positive instance: $E = \mathbb{R}$, $S = (0, \infty) \times \mathbb{R}$, $G(m, p) = \frac12 p^2 - m$ gives $\mathcal{D} \ge 0$ and $Q = \mu^2 + m \pi^2 \ge 0$.
  2. Non-separable congestion instance with nonzero mixed term: $E = \mathbb{R}$, $S = (0, \infty) \times \mathbb{R}$, $G(m, p) = \frac{p^2}{2 m}$ gives $\partial_m G = -\frac{p^2}{2 m^2}$, $\partial_p G = \frac{p}{m}$, $\partial_m \partial_p G = -\frac{p}{m^2}$, $\partial_{pp}^2 G = \frac{1}{m}$, so $Q = \frac{p^2}{2 m^2}\mu^2 - \frac{p}{m}\mu\pi + \pi^2 = (\pi - \frac{p}{2 m}\mu)^2 + \frac{p^2}{4 m^2}\mu^2 \ge 0$, confirming both the sign and the factor $m$ vs $\frac{m}{2}$ against $\mathcal{D} = \frac{m_1 m_2}{2}(\frac{p_1}{m_1} - \frac{p_2}{m_2})^2 \ge 0$.
  3. Negative instance: $E = \mathbb{R}$, $S = \mathbb{R} \times \mathbb{R}$, $G(m, p) = m$ fails both sides.
- **Readability and challenge configuration:** Clean, readable statement; `Challenges/MFG/Uniqueness/LasryLionsMatrix.json` lists `MFG.Uniqueness.lasryLions_pairing_nonneg_iff_form_nonneg` with standard `permitted_axioms` (`propext`, `Quot.sound`, `Classical.choice`).
- **Mechanical warnings (`mfg.py coherence`):** Zero statement-level mechanical warnings (no zero-argument `Prop` in the declaration or its closure). Branch-level `mfg.py coherence` currently flags `tasks/LASRY-LIONS-MONOTONICITY-MATRIX.toml` having empty `note = ""` and `challenge = ""` (and status `claimed`), a branch task-metadata bookkeeping gap outside the mathematical statement.
