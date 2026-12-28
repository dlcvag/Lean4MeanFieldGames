# Fidelity Audit: `AG-Zero-Trace-Kernel`

Verdict: PASS

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.3 (`eq:dense_zero_trace_kernel`, lines 836–839).

- On a planar domain $\Omega \subset \mathbb{R}^2$,
  $$\mathcal{K}_0 := \{q \in W^{1,1}_0(\Omega) : TD^2 q = 0\}.$$

## 2. Table of binders and hypotheses

The definition `CrowdCollision.zeroTraceKernel` has one parameter:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(Ω : Set (ℝ × ℝ))` | `standing` | Planar domain $\Omega \subset \mathbb{R}^2$ (§2, line 362). |

## 3. Definition verdicts

- **Body:** `{q | MemW110 Ω q ∧ TD2VanishesOn Ω q}` matches `eq:dense_zero_trace_kernel` verbatim.
- **Carrier / type:** Returns `Set (ℝ × ℝ → ℝ)` (a set of representative functions rather than a.e. equivalence classes; theorems compare elements up to a.e. equality on $\Omega$).
- **Well-definedness independently of representatives:** Modifying `q` on a Lebesgue-null subset of `Ω` leaves both `MemW110 Ω q` and `TD2VanishesOn Ω q` unchanged.
- **Characterization vs. consistency:** Exact characterization of $\mathcal{K}_0(\Omega)$ (with $W^{1,1}_0(\Omega)$ as the closure of $C_c^\infty(\Omega)$, per the owner's ruling of 29 November 2026).
- **Arbitrary choice / junk values:** No `Classical.choose` and no junk values (`MemW110` ensures `IntegrableOn q Ω`, so all integrals in `TD2VanishesOn` are genuine).

## 4. Source against note and note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Zero-Trace-Kernel.md` and `CrowdCollision.zeroTraceKernel` match `eq:dense_zero_trace_kernel` verbatim.

## 5. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Zero-Trace-Kernel`.
