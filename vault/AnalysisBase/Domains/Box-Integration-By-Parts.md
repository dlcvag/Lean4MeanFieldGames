---
type: "theorem"
title: "Integration by parts on a box"
summary: "A coordinate derivative can be transferred between two smooth functions on a closed box, with explicit upper and lower face terms."
tags: ["analysis", "domains", "integration-by-parts"]
aliases: []
lean: ["AnalysisBase.Domains.box_integration_by_parts"]
challenge: "Challenges.AnalysisBase.Domains.BoxIntegrationByParts"
sources: ["evansPartialDifferentialEquations2010"]
authored_by: ["antigravity", "codex"]
---

## Statement

Let $n$ be a nonnegative integer and let $a,b\in\mathbb R^{n+1}$ satisfy $a_j\le b_j$ for
every coordinate $j$. Set $B=\prod_{j=1}^{n+1}[a_j,b_j]$. Let
$u,v:\mathbb R^{n+1}\to\mathbb R$ be of class $C^1$ on an open neighborhood of $B$.
For a coordinate $i\in\{1,\ldots,n+1\}$, let
$\widehat B_i=\prod_{j\ne i}[a_j,b_j]\subseteq\mathbb R^n$, with coordinates in their original
order, and let $\iota_i^c:\mathbb R^n\to\mathbb R^{n+1}$ insert $c$ in the $i$-th coordinate.
Writing $e_i$ for the $i$-th coordinate vector and $\partial_iw(x)=Dw(x)e_i$ for the coordinate
derivative of a scalar function $w$, we have
$$
\begin{aligned}
\int_B u(x)\,\partial_i v(x)\,dx
={}&-\int_B v(x)\,\partial_i u(x)\,dx\\
&+\int_{\widehat B_i}u(\iota_i^{b_i}(x'))v(\iota_i^{b_i}(x'))\,dx'\\
&-\int_{\widehat B_i}u(\iota_i^{a_i}(x'))v(\iota_i^{a_i}(x'))\,dx'.
\end{aligned}
$$
All integrals use Lebesgue measure in the indicated coordinate spaces. Equal endpoints are
allowed. When $n=0$, the face domain is the singleton $\mathbb R^0$ with mass $1$, so the
boundary terms are $u(b)v(b)-u(a)v(a)$.

## Why it matters

This transfers a coordinate derivative from a test function to another factor while retaining
the boundary contribution. It is the classical identity behind weak formulations on boxes and
[[Box-Integration-By-Parts-Zero-Boundary]].

## Proof idea

Apply [[Box-Gauss-Green]] to a vector field whose only nonzero component is a scalar function
in coordinate $i$. Use the resulting single-coordinate identity for $uv$, expand its derivative
by the product rule, and rearrange. Continuity on the compact box proves the integrability
needed to split the integral of the two product terms.

## Fidelity

The source is Evans, *Partial Differential Equations*, second edition (2010), Appendix C.2,
Theorem 2, equation (3), printed p. 712, under the bounded open $C^1$-domain assumption on
printed p. 711. Evans places the derivative on $u$ on the left; Lean's formula interchanges
$u$ and $v$. This is a box analogue, not a direct specialization of the smooth-domain theorem:
boxes in dimension at least two have corners. The boundary integral of $uv\nu^i$ against
surface measure is represented by the upper-face product integral minus the lower-face
product integral, with no boundary-normal or surface-measure definition.

Evans's $C^1(\overline U)$ means that the function and its interior first derivatives extend
continuously to the closure (Appendix A, printed p. 702). Lean takes globally defined scalar
functions and requires `ContDiffAt ℝ 1` for each function at every box point. The statement
expresses this as $C^1$ regularity on an ambient open neighborhood. This is an explicit ambient
regularity assumption, not an extension theorem from Evans's hypotheses. No regularity is
required outside that neighborhood.

The coordinate space is `Fin (n + 1) → ℝ`, with its coordinate norm and product Lebesgue
measure. No norm enters the formula. Coordinates numbered $0$ through $n$ in Lean are
relabelled $1$ through $n+1$ here. Partial derivatives are `fderiv` evaluated on `Pi.single i 1`,
and `Fin.succAbove` and `Fin.insertNth` describe the face domains and embeddings. No project
definition is used in the signature.

Lean integrates over the closed box; for nondegenerate boxes this agrees with integration over
the interior, since the boundary is a null set. Equal endpoints and the one-dimensional case
$n=0$ are included. Collapsed sides are outside Evans's open-domain setting: the volume terms
vanish, and the face terms either coincide and cancel or have zero face measure. The
regularity hypotheses ensure genuine derivatives and continuous, hence integrable, volume
and face integrands on compact domains. No integral or derivative fallback is used.

<!-- generated:start -->
## Formal status

**Label:** Proved
**Evidence:** proof checked. **Origin:** local. **Review:** approved.

**Challenge:** `Challenges.AnalysisBase.Domains.BoxIntegrationByParts`

**Lean:** `AnalysisBase.Domains.box_integration_by_parts`, in `AnalysisBase.Domains.BoxIntegrationByParts`

```lean
AnalysisBase.Domains.box_integration_by_parts {n : ℕ} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
  {u v : (Fin (n + 1) → ℝ) → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
  (hv : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 v x) (i : Fin (n + 1)) :
  ∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b, u x * (fderiv ℝ v x) (Pi.single i 1) =
    (-∫ (x : Fin (n + 1) → ℝ) in Set.Icc a b, v x * (fderiv ℝ u x) (Pi.single i 1)) +
      ((∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          u (i.insertNth (b i) x) * v (i.insertNth (b i) x)) -
        ∫ (x : Fin n → ℝ) in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          u (i.insertNth (a i) x) * v (i.insertNth (a i) x))
```

**Proof record:** [[Box-Integration-By-Parts.proof]]

## Lean dependencies

None with notes.
<!-- generated:end -->
