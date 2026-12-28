---
type: "theorem"
title: "Strongly convergent subsequences of $C^1$ functions on a box"
summary: "A sequence of globally C1 functions with uniformly bounded function and coordinate derivative Lp norms on a box has a strongly convergent Lp subsequence."
tags: ["analysis", "sobolev-spaces"]
aliases: []
lean: ["AnalysisBase.Sobolev.box_c1_rellich_subsequence"]
challenge: "Challenges.AnalysisBase.Sobolev.BoxRellich"
sources: ["evansPartialDifferentialEquations2010", "brezisFunctionalAnalysisSobolev2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n\in\mathbb N$, let $a,b\in\mathbb R^n$, and let $1\le p\le\infty$. Put
$$
Q=\prod_{i=1}^n[a_i,b_i],
$$
with restricted Lebesgue measure. No ordering of $a$ and $b$ is assumed; $n=0$ is
included, with the empty-product and empty-sum conventions. Let
$(u_k)_{k\in\mathbb N}$ be a sequence of functions in $C^1(\mathbb R^n;\mathbb R)$
whose restrictions belong to $L^p(Q)$, and let $C\in\mathbb R$. Set $C_+=\max\{C,0\}$.
Suppose that, for every $k\in\mathbb N$,
$$
\Vert u_k\Vert_{L^p(Q)}+
\sum_{i=1}^n\Vert\partial_i u_k\Vert_{L^p(Q)}\le C_+.
$$
Then there exist $f\in L^p(Q)$ and a strictly increasing map
$\varphi:\mathbb N\to\mathbb N$ such that
$$
\lim_{k\to\infty}\Vert [u_{\varphi(k)}]-f\Vert_{L^p(Q)}=0,
$$
where $[u_j]$ is the almost-everywhere equivalence class of $u_j$ on $Q$.

## Why it matters

This is the form of [[Box-Rellich-Totally-Bounded]] used to pass to a strong $L^p$
limit in a sequence of classical approximations. The convergence holds at both
endpoints $p=1$ and $p=\infty$.

## Proof idea

Divide the functions by $M=\max\{C,1\}>0$ to place their classes in the set of
[[Box-Rellich-Totally-Bounded]]. Its closure is compact because $L^p(Q)$ is complete.
Sequential compactness gives a convergent subsequence with strictly increasing
indices. Multiply the limit and the subsequence by $M$ to recover the original scale.

## Fidelity

The finite-exponent source is Evans, *Partial Differential Equations*, second edition
(2010), Section 5.7, Definition and Theorem 1, printed p. 286. The definition gives the
convergent-subsequence formulation, and the theorem covers $1\le p<n$ with subcritical
target exponent. The remark on p. 289 gives the same-exponent compact embedding for
$1\le p\le\infty$.

Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*
(2011), Theorem 9.16, printed p. 285, includes $p=\infty$ in the $p>N$ case. Its
compactness proof uses Corollary 9.14 and Arzelà–Ascoli. For globally $C^1$ functions,
the mean value theorem gives the needed uniform Lipschitz bound on the box, as in
[[Box-Rellich-Totally-Bounded]].

The numbered source theorems treat the full $W^{1,p}$ space on bounded open domains
with $C^1$ boundary. This result uses globally $C^1$ real-valued inputs and a limit in
$L^p(Q)$ at the same exponent $1\le p\le\infty$. The box has corners in dimensions
at least two, and its compactness follows from the box arguments in
[[Box-Rellich-Totally-Bounded]]. In positive dimension with positive side lengths, the
open and closed boxes agree up to a null boundary. The coordinate-sum bound uses
Brezis's $W^{1,p}$ norm from printed p. 263.

Lean uses `Fin n → ℝ`, `Set.Icc a b`, and restricted Lebesgue `volume`. It explicitly
assumes each `MemLp` membership and constructs the classes with `MemLp.toLp`.
Global `ContDiff ℝ 1` makes the `fderiv` coordinate evaluations actual classical
partial derivatives; continuity on the compact box makes their norms finite. The
signature uses only Mathlib definitions, so no project-definition links are needed.
There is no order assumption on the corners or positivity assumption on the
dimension. If some side has nonpositive length, the measure is zero and $L^p(Q)$
is a singleton. For $n=0$, the box instead has mass one and the derivative sum is
empty.

The bound in Lean is `ENNReal.ofReal C`, which truncates negative $C$ to zero.
Accordingly, the Statement uses $C_+=\max\{C,0\}$ without adding $C\ge0$.
The proposal's readable statement and the production theorem's docstring write
the bound as $C$; that wording does not describe a fixed negative $C$ correctly.
In that case Lean's hypothesis forces zero $L^p$ classes, so its conclusion remains
valid. `StrictMono` and `Tendsto` express precisely the increasing subsequence and
norm convergence stated above.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Sobolev.BoxRellich`

**Lean:** `AnalysisBase.Sobolev.box_c1_rellich_subsequence`, in `AnalysisBase.Sobolev.BoxRellich`

```lean
AnalysisBase.Sobolev.box_c1_rellich_subsequence {n : ℕ} (a b : Fin n → ℝ) {p : ENNReal}
  [Fact (1 ≤ p)] {u : ℕ → (Fin n → ℝ) → ℝ} (hu_c1 : ∀ (k : ℕ), ContDiff ℝ 1 (u k))
  (hu_lp : ∀ (k : ℕ), MeasureTheory.MemLp (u k) p (MeasureTheory.volume.restrict (Set.Icc a b)))
  {C : ℝ}
  (hC :
    ∀ (k : ℕ),
      MeasureTheory.eLpNorm (u k) p (MeasureTheory.volume.restrict (Set.Icc a b)) +
          ∑ i,
            MeasureTheory.eLpNorm (fun x => (fderiv ℝ (u k) x) (Pi.single i 1)) p
              (MeasureTheory.volume.restrict (Set.Icc a b)) ≤
        ENNReal.ofReal C) :
  ∃ f φ,
    StrictMono φ ∧
      Filter.Tendsto (fun k => MeasureTheory.MemLp.toLp (u (φ k)) ⋯) Filter.atTop (nhds f)
```

**Proof record:** [[Box-Rellich-Subsequence.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
