# Claude audit: Sobolev-One-Variable-Absolutely-Continuous

Auditor: claude (anthropic), 15 December 2026. Fingerprint 104ee0b53d37a6b5a6cae202fa3c06fc623bb559209626db31dfc428782e3d0e.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the source first, as if
the statement were new. Any earlier Claude comparison of this note was not read; this one replaces it.

## Premises first (from the source)

Evans and Gariepy, *Measure Theory and Fine Properties of Functions*, revised ed. (2015), §4.9.1,
Theorem 4.20, printed p. 188. Standing: "Let $1 \le p < \infty$." Weak derivatives in $W^{1,p}_{loc}$ are
tested against $C^1_c$ (as in the proof, "for each $\varphi \in C^1_c(\mathbb R)$"). Notation: for $h$
absolutely continuous on each compact subinterval, $h'$ is its derivative, which exists a.e.

- (i) If $f \in W^{1,p}_{loc}(\mathbb R)$, its precise representative $f^*$ is absolutely continuous on
  each compact subinterval and $(f^*)' \in L^p_{loc}(\mathbb R)$. The proof shows $g = f^*$ with
  $g' = f'$ (the weak derivative) a.e.
- (ii) Conversely, if $f \in L^p_{loc}(\mathbb R)$, $f = g$ a.e., $g$ absolutely continuous on each compact
  subinterval and $g' \in L^p_{loc}$, then $f \in W^{1,p}_{loc}(\mathbb R)$; the proof shows $g'$ is the
  weak derivative of $f$.

Quantifiers: for every $f$; the representative is existential (and in (i) identified as $f^*$).

## Source against note

The note fixes $u$ and a candidate derivative $g$, both in $L^p_{loc}$, and states the equivalence
"$g$ is the weak derivative of $u$" $\iff$ "some a.e. representative $v$ is absolutely continuous on every
compact interval with $v' = g$ a.e.". That is Theorem 4.20 (i) and (ii) together, with the derivative
identification that the source's proof establishes made explicit. What is lost, and the Fidelity
section says so plainly: the witness is not identified with the precise representative $f^*$. That is
an omission of part of (i), named in the note; the remaining content is exactly what the source proves.
The endpoint $p = \infty$ is added with reason.

**Proof sketch (my own) for $p = \infty$ and the whole statement.** For $1 \le p \le \infty$,
$L^p_{loc} \subset L^1_{loc}$, and neither side of the equivalence mentions $p$ except through the
hypotheses. ($\Rightarrow$) $P(t) = \int_0^t g$ is absolutely continuous on compacts with $P' = g$ a.e.
(Lebesgue differentiation); $u - P$ has zero weak derivative, hence equals a constant $c$ a.e. (du
Bois-Reymond); $v = c + P$. ($\Leftarrow$) For $\varphi \in C^1_c$, integration by parts for the absolutely
continuous $v\varphi$ gives $\int v\varphi' = -\int v'\varphi = -\int g\varphi$, and $u = v$ a.e. So the
statement holds with only $p \ge 1$ used, in particular at $p = \infty$.

## Note against Lean

Lean `AnalysisBase.Sobolev.sobolev_one_variable_absolutelyContinuous`, challenge
`Challenges.AnalysisBase.Sobolev.SobolevLines` (`Challenges/AnalysisBase/Sobolev/SobolevLines.lean`),
the same signature as the note's generated block. Only Mathlib definitions occur.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 ≤ p` | ruled (plan.md section 14, Exponents) | source has $1 \le p < \infty$; $p = \infty$ added with reason, proved in the sketch |
| `u g : ℝ → ℝ` | source | $f$ and its (candidate) weak derivative $f'$ |
| `hu : ∀ K, IsCompact K → MemLp u p (volume.restrict K)` | source | $f \in L^p_{loc}(\mathbb R)$ |
| `hg : ∀ K, IsCompact K → MemLp g p (volume.restrict K)` | source | $f' \in L^p_{loc}$, part of $W^{1,p}_{loc}$ in (i) and of $g' \in L^p_{loc}$ in (ii) |
| left side: `∀ φ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∫ u φ' = -∫ g φ` | source | $g$ is the weak derivative of $f$, tested on $C^1_c(\mathbb R)$ |
| right side: `∃ v, u =ᵐ v` | source | an a.e. representative |
| right side: `∀ a b, a ≤ b → AbsolutelyContinuousOnInterval v a b` | source | absolutely continuous on each compact subinterval |
| right side: `∀ᵐ t, HasDerivAt v (g t) t` | source | $v' = f'$ a.e. (source proof of (i); hypothesis of (ii) with $g'$ named) |

**Note against Lean, in detail.** `AbsolutelyContinuousOnInterval v a b` is Mathlib's absolute
continuity on `uIcc a b`; with `a ≤ b` and all pairs, this is absolute continuity on every compact
interval. `HasDerivAt` asserts existence and value. `deriv φ` of a $C^1$ test is the true derivative.
Both pairings are integrable (locally integrable times a bounded compactly supported function), so the
Bochner integrals are the true ones. Quantifiers and the exponent range match the Statement.

**Constants and witnesses.** No constants. The witness $v$ is existential, as the Statement and the
Fidelity section say; not identified with $f^*$.

## Vacuity, junk values, definitions

- Vacuity: satisfiable ($u = g = 0$; or $u = \sin$, $g = \cos$).
- Junk values: discussed above; none of the integrals or derivatives fall back to $0$ on the
  hypotheses.
- Definitions: only Mathlib's.
- Readability: standard ("locally $L^p$", "absolutely continuous on every compact interval").
- Weak target: no; both directions of the theorem, with the derivative identified.
- Known traps: none apply.

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
