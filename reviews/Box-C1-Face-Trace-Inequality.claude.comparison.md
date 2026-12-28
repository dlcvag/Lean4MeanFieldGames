# Claude audit: Box-C1-Face-Trace-Inequality

Auditor: claude (anthropic), 15 December 2026. Fingerprint 002cf20398a686f038f61fd258256fa697ec4b80de8f884f082acb42f8ab2351.
Claude is among the note's authors; this audit is made under the owner's rule of 15 December 2026
(every family audits a note written by every family) and was written from the sources first, as if
the statement were new.

## Premises first (from the sources)

Evans, *Partial Differential Equations*, 2nd ed. (2010), §5.5, printed pp. 271–272. Standing for the
section: "For this section we take $1 \le p < \infty$." Theorem 1 (Trace Theorem): $U$ bounded with
$\partial U$ of class $C^1$; there is a bounded linear $T : W^{1,p}(U) \to L^p(\partial U)$ with
$Tu = u|_{\partial U}$ for $u \in W^{1,p}(U) \cap C(\bar U)$ and $\|Tu\|_{L^p(\partial U)} \le C\|u\|_{W^{1,p}(U)}$,
$C$ depending only on $p$ and $U$. Step 1 of the proof: for $u \in C^1(\bar U)$ and a flat boundary
piece $\Gamma \subset \{x_n = 0\}$, a cutoff $\zeta$ and the fundamental theorem of calculus in $x_n$
give $\int_\Gamma |u|^p\,dx' \le C\int_{B^+} |u|^p + |Du|^p\,dx$. Quantifiers: for every $u$; the
constant is unspecified and depends on $p, U$.

Brezis (2011), Comments on Chapter 9, 7, Lemma 9.9, printed p. 315: $1 \le p < \infty$,
$\Omega = \mathbb R^N_+$; there is $C$ with
$(\int_{\mathbb R^{N-1}} |u(x',0)|^p dx')^{1/p} \le C\|u\|_{W^{1,p}(\Omega)}$ for every $u \in C^1_c(\mathbb R^N)$.
Proof: FTC in $x_N$ for $G(u) = |u|^{p-1}u$, then Young and integration in $x'$.

Neither source prints a box-slice estimate with explicit constants.

## Source against note

The note is tagged `project-lemma` and its Fidelity section says plainly that it is a local
coordinate-box estimate for real $C^1$ functions, not Evans's trace theorem, with no extension to
Sobolev classes and no integral over the whole boundary; it names both printed results as related,
not as the statement. So plan.md section 7 (Restricted statements and project lemmas) applies: a
project lemma with an explicit statement, for which I give my own proof sketch below. The $p = \infty$
endpoint is the project's extension, with reason given (ruling R12, plan.md section 14 Exponents).
The box replaces a $C^1$ domain (a stepping stone named in the title) and the conclusion is stronger
in form: explicit constants, only the normal derivative, every interior slice, no compact support.

**Proof sketch (my own).** Write $\ell = b_i - a_i > 0$, $y \in Q_i$, $c, r \in [a_i, b_i]$. The map
$r \mapsto u(\iota_i(r,y))$ is $C^1$ on $[a_i,b_i]$ (ambient $C^1$ near each box point), so
$u(\iota_i(c,y)) = u(\iota_i(r,y)) - \int_c^r \partial_i u(\iota_i(s,y))\,ds$. Averaging in $r$ over
$[a_i,b_i]$:
$|u(\iota_i(c,y))| \le \ell^{-1}\int_{a_i}^{b_i}|u(\iota_i(r,y))|dr + \int_{a_i}^{b_i}|\partial_i u(\iota_i(s,y))|ds$.
Take the $L^p(Q_i)$ norm and use Minkowski. By Hölder on an interval of length $\ell$,
$(\int_{a_i}^{b_i}|h|)^p \le \ell^{p-1}\int_{a_i}^{b_i}|h|^p$, and Tonelli with the measure-preserving
splitting $Q \cong [a_i,b_i] \times Q_i$ (`Fin.insertNth`) gives
$\|\ell^{-1}\int|u|dr\|_{L^p(Q_i)} \le \ell^{-1}\ell^{1-1/p}\|u\|_{L^p(Q)} = \ell^{-1/p}\|u\|_{L^p(Q)}$ and
$\|\int|\partial_i u|\|_{L^p(Q_i)} \le \ell^{1-1/p}\|\partial_i u\|_{L^p(Q)}$. For $p = \infty$ the
pointwise bound gives $|u(\iota_i(c,y))| \le \sup_Q|u| + \ell\sup_Q|\partial_i u|$; if every transverse
side is positive, continuity and positivity of the measure of relatively open subsets of $Q$ turn the
suprema into essential suprema; if some transverse side is $0$ then $Q_i$ is null and the left side is
$0$. When $n = 0$, $Q_i$ is the one-point space with mass one and the bound is the interval bound. So
the statement is true for every $1 \le p \le \infty$, with the stated constants.

## Note against Lean

Lean `AnalysisBase.Sobolev.box_c1_face_trace_le`, challenge
`Challenges.AnalysisBase.Sobolev.BoxTrace` (`Challenges/AnalysisBase/Sobolev/BoxTrace.lean`): the
challenge signature is the note's generated signature. Only Mathlib definitions occur.

| Binder or hypothesis | Classification | Comment |
|---|---|---|
| `n : ℕ` | ruled (plan.md section 7, Restricted statements and project lemmas) | dimension $n+1$ of the coordinate box; $n = 0$ allowed |
| `a b : Fin (n + 1) → ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) | box corners; a coordinate box in place of a $C^1$ domain (stepping stone, named in the title) |
| `hab : a ≤ b` | ruled (plan.md section 7, Restricted statements and project lemmas) | the box is a product of intervals; degenerate transverse sides allowed and harmless |
| `i : Fin (n + 1)` | source | the normal direction ($x_n$ in Evans step 1, $x_N$ in Lemma 9.9) |
| `hi : a i < b i` | ruled (plan.md section 7, Restricted statements and project lemmas) | positive thickness in the normal direction, needed for $\ell^{-1/p}$ to be finite; the source's domain is open, hence thick |
| `p : ℝ≥0∞` | source | the exponent |
| `hp : 1 ≤ p` | ruled (pending_decisions.md, R12; plan.md section 14, Exponents) | source has $1 \le p < \infty$; $p = \infty$ added with reason, proved in the sketch |
| `u : (Fin (n + 1) → ℝ) → ℝ` | source | real-valued function |
| `hu : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 u x` | source | $u \in C^1(\bar U)$ (Evans step 1), here $C^1$ near the closed box |
| `c : ℝ` | ruled (plan.md section 7, Restricted statements and project lemmas) | slice height; the source's face is the case $c = a_i$ |
| `hc : c ∈ Icc (a i) (b i)` | ruled (plan.md section 7, Restricted statements and project lemmas) | faces and interior slices |

**Note against Lean, in detail.** `fun y => u (i.insertNth c y)` is $y \mapsto u(\iota_i(c,y))$, on
`Icc (a ∘ i.succAbove) (b ∘ i.succAbove)` $= Q_i$ with `volume` on `Fin n → ℝ` (product Lebesgue,
the Dirac mass when $n = 0$). `ENNReal.ofReal (b i - a i)⁻¹ ^ p.toReal⁻¹` parses as
$\mathrm{ofReal}(\ell^{-1})^{1/p} = \ell^{-1/p}$, and at $p = \top$ `p.toReal⁻¹ = 0`, so the factor is
$1$; `ENNReal.ofReal (b i - a i) ^ (1 - p.toReal⁻¹)` is $\ell^{1-1/p}$, equal to $\ell$ at $p = \top$.
`fderiv ℝ u x (Pi.single i 1)` is $\partial_i u(x)$. Norms are `eLpNorm` on `volume.restrict (Icc a b)`.
Quantifiers, exponents, endpoints and boundary cases agree with the Statement.

**Constants and witnesses.** None existential: the constants are explicit powers of $\ell$ only,
independent of $u$, $c$, $n$ and the other sides. This is stronger than the sources' $C(p,U)$, and
the sketch shows it is true.

## Vacuity, junk values, definitions

- Vacuity: hypotheses are satisfiable, e.g. $n = 0$, $a = 0 < b = 1$, $p = 1$, $u = 0$, $c = 0$.
- Junk values: `fderiv` is evaluated only on the box, where `hu` makes it the true derivative. No
  Bochner integral or division by zero occurs ($\ell > 0$); `eLpNorm` is defined for every function,
  and both sides are finite by compactness and continuity, so the inequality is not trivial.
- Definitions: only Mathlib's `eLpNorm`, `Fin.insertNth`, `Fin.succAbove`, `Set.Icc`, `fderiv`.
- Readability: each hypothesis is standard ("$u$ is $C^1$ near the closed box").
- Weak target: not a stand-in. It is a stated project lemma, not presented as Evans's theorem.
- Known traps: none apply (no density, duality or vector-valued target).

## Mechanical warnings

`mfg.py coherence` prints no warning for this statement.

Verdict: PASS
