# Fidelity comparison: Gibbs-Boltzmann-Stationary-Fokker-Planck

Auditor: claude (Anthropic family), 2026-11-27.

Verdict: PASS. The Lean states that for $\nu > 0$, $c \in \mathbb{R}$ and $u \in C^2(\mathbb{R}^d)$, the function $m = ce^{-u/\nu}$ is $C^2$, satisfies $\nu\nabla m + m\nabla u = 0$, and satisfies $-\nu\Delta m - \operatorname{div}(m\nabla u) = 0$ everywhere, with $\Delta$ and $\operatorname{div}$ written as traces of genuine derivatives. This is GPV's remark in §2.3 that the ansatz $m = \mu e^{-u}$ makes the second equation of (2.8) "hold trivially", generalized to a viscosity $\nu$ and an arbitrary constant. I checked that it is true. No `excess` hypothesis.

## Source premises (read before the Lean)

Gomes, Pimentel and Voskanyan 2016, `literature/books/GomesPimentelVoskanyan2016.pdf`, §2.3 "Gaussian-quadratic solutions", (2.8), printed p. 16.

- Setting: $\mathbb{R}^d$, $d \ge 1$; system (2.8): $-\Delta u + \tfrac12|Du|^2 + \beta|x|^2 = \ln m + \overline H$, $-\Delta m - \operatorname{div}(mDu) = 0$.
- "We set $m = \mu e^{-u}$ so that the second equation holds trivially." This is said before $u$ is chosen ($u = \alpha|x|^2$ comes next), so the claim is for general (smooth) $u$ and a constant $\mu$; viscosity is 1.

## Note against source

The note discloses the generalizations: viscosity $\nu > 0$ (the source has $\nu = 1$), any real $c$, any $d \ge 0$, and $C^2$ instead of smooth. It also adds the zero-flux identity, which is the reason the source's claim holds. Citation (§2.3, p. 16) correct.

## Lean against note

The Lean equals the challenge (`gaussian_boltzmann_stationary_fp` in `Challenges.MFG.LinearQuadratic.StationaryIsotropic`; normalized texts identical). $m$ is a `let`, not a hypothesis. The Laplacian of $m$ is `trace (fderiv (gradient m) x)` and the divergence of $m\nabla u$ is `trace (fderiv (fun y => m y • gradient u y) x)`.

**My verification.** $m$ is $C^2$ as a composition. $\nabla m = -(m/\nu)\nabla u$, so $\nu\nabla m + m\nabla u = 0$ everywhere. Hence $m\nabla u = -\nu\nabla m$ as functions, both $C^1$, so the traces of their derivatives satisfy $\operatorname{div}(m\nabla u) = -\nu\Delta m$, i.e. $-\nu\Delta m - \operatorname{div}(m\nabla u) = 0$. With $\nu = 1$ and $c = \mu$ this is the source's claim. True for every $d$ and every $c$ (for $c = 0$ everything vanishes).

**Junk values.** $\nabla u$ and $\nabla m$ are $C^1$, so both `fderiv`s are genuine; division only by $\nu > 0$; no integrals.

## Binder table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `d : ℕ` | ruled | plan.md section 14 (Euclidean setting); $d = 0$ added, covered by my sketch |
| `ν`, `hν : 0 < ν` | ruled | plan.md section 14: generalization of the source's unit viscosity, with identified use in Stationary-Gaussian-Quadratic-MFG-Exists and Ergodic-LQG-MFG-Isotropic-Exists (which carry $\nu$); sketch above |
| `c : ℝ` | ruled | plan.md section 14: the source's normalizing constant $\mu$, allowed to be any real; sketch above shows the identities hold for every $c$ |
| `u : EuclideanSpace ℝ (Fin d) → ℝ` | source | the potential $u$ in the ansatz |
| `hu : ContDiff ℝ 2 u` | standing | classical (smooth) functions in §2.3, weakened to $C^2$, the least needed for $\operatorname{div}(m\nabla u)$; covered by the sketch |

## Constants and witnesses

None; identities.

## Readability

Readable.
