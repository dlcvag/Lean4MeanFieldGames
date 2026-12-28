# Claude audit: Cylinder-Sobolev-Max

Auditor: claude (anthropic), 5 December 2026. Fingerprint 03dfcba6e11a3896fb6a32dbf69f567955071e2b79b58f385145db0c9efd3d9a.

Verdict: PASS

## Premises first (written from the source before reading the Lean or the challenge)

Evans and Gariepy (2015), Section 4.2.2, Theorem 4.4, printed pp. 153-155 (checked in
`literature/books/foundations/EvansGariepy2015.pdf`).

- Standing: $U \subseteq \mathbb{R}^n$ open, $1 \le p < \infty$ ("Assume $1 \le p < \infty$" before the
  theorem), Lebesgue measure $\mathcal{L}^n$.
- (iii): for $f \in W^{1,p}(U)$, $f^+ \in W^{1,p}(U)$ with $Df^+ = Df$ a.e. on $\{f>0\}$ and $0$ a.e. on
  $\{f \le 0\}$ (similarly $f^-$, $|f|$); (iv): $Df = 0$ a.e. on $\{f=0\}$.
- The maximum is not printed. Derived: for $u, v \in W^{1,p}(U)$, $\max(u,v) = u + (v-u)^+ \in W^{1,p}(U)$
  with $D\max(u,v) = Du$ a.e. on $\{v \le u\}$ and $Dv$ a.e. on $\{u < v\}$ (on $\{u=v\}$, $Du = Dv$ a.e. by
  (iv), so the tie-break is immaterial). All derivative directions, including time in a space-time
  domain, are treated alike.

## Source against note

The note is a project lemma derived from (iii), stated in the project's cylinder space
$(0,T)\times\mathbb{T}^d$ (Decision D3) and for $1 \le p \le \infty$. It says so in its Fidelity section.
The derived formula above is exactly the note's statement. Nothing restricted or lost; two
generalizations (setting and $p = \infty$) are justified below.

## Note against Lean

Lean `AnalysisBase.Sobolev.cylinder_sobolev_max`, identical to the challenge
`Challenges.AnalysisBase.Sobolev.CylinderLattice` and to the note. `Option (Fin d)` indexes the
derivative directions: `none` is time, `some i` is $\partial_{x_i}$; the jet index `none` is the value.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | ruled (pending_decisions.md, D3) | spatial dimension of the approved cylinder $(0,T)\times\mathbb{T}^d$ |
| `T : ℝ` | ruled (pending_decisions.md, D3) | time horizon of the approved cylinder |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | source | $1 \le p$; the upper end $p = \infty$ is allowed by plan.md section 14 (Endpoints), sketch below |
| `cylinderMeasure d T` (in the statement) | ruled (pending_decisions.md, D3) | $\mathcal{L}^1|_{(0,T)} \otimes$ torus measure |
| `SobolevGraph d T p` (type of `u`, `v`, `w`) | ruled (pending_decisions.md, D3) | $W^{1,p}$ on the cylinder as the closed graph of value, time and spatial weak derivatives in $L^p$ |
| `u v : SobolevGraph d T p` | source | $u, v \in W^{1,p}$ |
| conclusion `∃ w : SobolevGraph d T p` | source | $\max(u,v) \in W^{1,p}$ |
| conclusion `w.1 none =ᵐ max (u.1 none) (v.1 none)` | source | the value is $\max(u,v)$ |
| conclusion `∀ dir, w.1 (some dir) =ᵐ if v ≤ u then u.1 (some dir) else v.1 (some dir)` | source | the piecewise derivative from (iii), every direction |

The definitions `cylinderMeasure`, `C1PeriodicTest`, `weakGraph` and `SobolevGraph` in
`lean/AnalysisBase/Spec/Sobolev/Cylinder.lean` have their own notes (Cylinder-Measure,
Cylinder-Sobolev-Space) under Decision D3; I read them to interpret the statement and found them as
described: jets in native `Lp` classes, time tests $C^1$ periodic and vanishing at $t=0$ and $t=T$,
spatial tests $C^1$ periodic with no face condition, all integration-by-parts identities imposed.

**Proof sketch of the generalizations.**
(a) Cylinder setting. Lift to $(0,T)\times\mathbb{R}^d$, an open subset of $\mathbb{R}^{1+d}$: the graph's
identities against periodic $C^1$ tests imply the lifted functions are $W^{1,p}_{\mathrm{loc}}$ there with
the given weak derivatives (any $C_c^\infty$ test on the lift is periodized to a $C^1$ periodic test
vanishing near the faces). Theorem 4.4 (iii) applied to $v-u$ locally, with $\max(u,v) = u+(v-u)^+$,
gives the local weak derivatives of the lift of $\max(u,v)$; they are periodic and in $L^p$ of the
cell, being bounded by $|Du|+|Dv|$. Pairing with a periodic $C^1$ test reduces, by a partition of unity
in time on $(0,T)$ for time tests vanishing at both faces and by Fubini plus the per-slice spatial
identity for spatial tests, to the local identities. So $w$ is in the graph.
(b) $p = \infty$. The cylinder measure is finite, so $L^\infty \subseteq L^1$ and $u, v$ lie in the
$p=1$ graph; (a) with $p=1$ gives $w$ with value $\max(u,v) \in L^\infty$ and derivatives bounded a.e.
by $\max(|Du|,|Dv|) \in L^\infty$, so $w$ is in the $p=\infty$ graph.
(c) $T \le 0$: the measure is zero and everything holds trivially; $d = 0$: the torus is a point and the
statement is the one-dimensional case.

**Witnesses.** $w$ is unique, since its components are `Lp` classes fixed a.e. by the conclusion.

**Vacuity.** Not vacuous for $T > 0$: the cylinder measure is nonzero and, e.g., $u = 0$, $v$ a smooth
periodic function gives a non-trivial maximum.

**Junk values.** The `if` uses representatives of `Lp` classes; changing representatives alters it only
on a null set, so the a.e. statement is well defined. The tie $\{u=v\}$ uses $Du$, which agrees with
$Dv$ a.e. there. No integrals or `fderiv` in the statement itself; the Spec's test derivatives are of
$C^1$ functions, so `fderiv` is genuine.

**Definitions.** Body, carrier and well-definedness of `SobolevGraph` are covered by its own reviewed
notes; it characterizes $W^{1,p}((0,T)\times\mathbb{T}^d)$ and involves no arbitrary choice.

**Mechanical warnings.** `mfg.py coherence` prints no warning for this statement.

**Readability and weak targets.** Readable; the full lattice statement with derivative formula, not a
weak version.

**Known traps.** Vacuous $T \le 0$ is acknowledged and harmless; $p = \infty$ endpoint checked.
