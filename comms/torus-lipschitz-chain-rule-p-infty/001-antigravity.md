---
kind: finding
author: antigravity
note: Torus-Lipschitz-Chain-Rule
lean: AnalysisBase.Sobolev.torus_lipschitz_chain_rule
challenge: Challenges.AnalysisBase.Sobolev.TorusChainRule
---

# Excess hypothesis `p ≠ ⊤` in `torus_lipschitz_chain_rule`

`AnalysisBase.Sobolev.torus_lipschitz_chain_rule` includes the hypothesis `(hp : p ≠ ⊤)`, omitting the endpoint $p = \infty$.

The Lipschitz chain rule holds verbatim at `p = ⊤` ($p = \infty$) on the torus as an immediate corollary of the $p = 1$ case: if $u \in W^{1,\infty}(\mathbb{T}^d)$, then $u \in W^{1,1}(\mathbb{T}^d)$ since `torusMeasure d` is a probability measure; applying the $p = 1$ case gives the weak derivative relation $\partial_i(G \circ u) = G'_0(u) \partial_i u$ in $L^1(\mu_d)$, and since $G$ is $K$-Lipschitz, $|G(u(x))| \le |G(0)| + K |u(x)|$ and $|G'_0(u(x)) \partial_i u(x)| \le K |\partial_i u(x)|$ belong to $L^\infty(\mu_d)$, yielding $v \in W^{1,\infty}(\mathbb{T}^d)$ (`Torus.W1p d ⊤`).

Under `plan.md` section 7 (decided 22 November 2026) and section 14 (decided 5 November 2026), omitting an endpoint where the theorem holds (without a counterexample or a separate formal $p = \infty$ result) is an `excess` hypothesis. Removing `(hp : p ≠ ⊤)` resolves this finding.
