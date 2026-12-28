# Claude audit: Torus-Sobolev-Max

Auditor: claude (anthropic), 15 December 2026. Fingerprint 69ada594f6f06365cd3c09400715fbd1a1c62222b7099e2b8bd0c44a5ae584fa.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the source first, as if
the statement were new.

## Premises first (from the source)

Evans and Gariepy (2015), §4.2.2, printed p. 153. Standing: $U \subset \mathbb R^n$ open; "Assume
$1 \le p < \infty$". Theorem 4.4(iii): if $f \in W^{1,p}(U)$ then $f^+, f^-, |f| \in W^{1,p}(U)$ and
$Df^+ = Df$ a.e. on $\{f > 0\}$, $Df^+ = 0$ a.e. on $\{f \le 0\}$ (and the analogous formulas for
$f^-$, $|f|$). Theorem 4.4(iv): $Df = 0$ a.e. on $\{f = 0\}$. The source prints no maximum theorem; the
maximum is the corollary $\max(u,v) = u + (v-u)^+$ with linearity: $\max(u,v) \in W^{1,p}$ and
$D\max(u,v) = Du + D(v-u)\mathbf 1_{\{v>u\}}$, i.e. $Dv$ a.e. on $\{u < v\}$ and $Du$ a.e. on
$\{v \le u\}$. Quantifiers: every pair $u, v \in W^{1,p}$; no boundedness; no constants.

## Source against note

The note states exactly this corollary, on the normalized torus, for $1 \le p \le \infty$, and its
Fidelity section says that the source prints only the positive-part rule and that the maximum is a
corollary. The tie convention ($\partial_i u$ on $\{u = v\}$) is one representative of the source's
formula; by Theorem 4.4(iv) applied to $u - v$ the two gradients agree a.e. on the tie set, so the
convention loses nothing. Changes: the domain (torus, allowed by plan.md section 14) and the endpoint
$p = \infty$ (plan.md section 14, Endpoints).

**Proof sketch on the torus with $p = \infty$ (my own).** On the torus, $\mu = 1$, so
$W^{1,p} \subset W^{1,1}$ for all $p \in [1,\infty]$. The positive-part rule in $W^{1,1}$ (as in the source's
proof, via $F_\varepsilon(r) = (r^2+\varepsilon^2)^{1/2} - \varepsilon$ on $r \ge 0$, with periodic
tests) gives $(v-u)^+ \in W^{1,1}$ with $D(v-u)^+ = D(v-u)\mathbf 1_{\{v>u\}}$. Then
$\max(u,v) = u + (v-u)^+$ has the stated derivative, and $|\max(u,v)| \le |u| + |v|$,
$|D\max(u,v)| \le |Du| + |Dv|$ put it in $L^p$ for every $p \le \infty$. True.

## Note against Lean

Lean `AnalysisBase.Sobolev.torus_sobolev_max`, challenge `Challenges.AnalysisBase.Sobolev.TorusProducts`:
the same signature as the note's generated block. `Torus.W1p`, `value`, `gradient`, `torusMeasure`
as in `lean/AnalysisBase/Spec/Sobolev/Torus.lean` (closed weak-gradient graph in $L^p \times (L^p)^d$,
tested against smooth periodic functions with the integration-by-parts sign).

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `d : ℕ` | source | the dimension $n$; $d = 0$ leaves only the value identity |
| `p : ℝ≥0∞` | source | the exponent |
| `[Fact (1 ≤ p)]` | ruled (plan.md section 14, Endpoints) | source has $1 \le p < \infty$; $p = \infty$ added, proved in the sketch above |
| `u v : Torus.W1p d p` | ruled (plan.md section 14, Sobolev spaces on the torus) | $u, v \in W^{1,p}(U)$ with $U$ replaced by the torus |
| `Torus.W1p` membership: value and gradient classes in $L^p$ | source | definition of $W^{1,p}$ |
| `Torus.W1p` membership: weak identity against every `SmoothPeriodic d` test | ruled (plan.md section 14, Sobolev spaces on the torus) | periodic smooth tests replace $C_c^1$ tests |
| conclusion `∃ w : Torus.W1p d p` | source | $\max(u,v) \in W^{1,p}$ (corollary of 4.4(iii)) |
| conclusion `Torus.value w =ᵐ max (value u) (value v)` | source | $w = \max(u,v)$ a.e. |
| conclusion `∀ i, gradient i w =ᵐ if value v ≤ value u then gradient i u else gradient i v` | source | $D\max = Du$ on $\{v \le u\}$, $Dv$ on $\{u < v\}$ (corollary of 4.4(iii)) |

The `if` matches the note's cases exactly, including the tie branch.

**Constants and witnesses.** None; $w$ is unique by `Torus.value_injective`.

## Vacuity, junk values, definitions

- Vacuity: no hypotheses beyond membership; satisfiable by any $u, v$ (e.g. constants).
- Junk values: none. The `if` is on representatives, a.e.; changing representatives changes the
  branch only on a null set or on the tie set, where the two gradients agree a.e.
- Definitions: as their docstrings and notes say.
- Readability: standard.
- Weak target: no; it is the full corollary, with no boundedness assumption.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
