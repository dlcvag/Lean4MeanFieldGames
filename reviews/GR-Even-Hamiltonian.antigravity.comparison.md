# Fidelity audit: `GR-Even-Hamiltonian`

- **Note:** `vault/Papers/GomesRicciardi2026/GR-Even-Hamiltonian.md`
- **Lean:** `GomesRicciardiChallenge.HypothesisEven`
- **Source:** Gomes and Ricciardi, *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions*, `literature/papers/GomesRicciardi2026/final_version.tex` (Assumption `hprect`, item `item11`, lines 2343–2346).
- **Fingerprint:** `ec4ba1b4d923be1637944a0c85bc509dc00c814c628e5008d1f29c54c5543519`

## Premises first

From `final_version.tex`, Assumption `hprect`, item `item11` (lines 2343–2346):
- $H : \Omega \times \mathbb{R}^N \to \mathbb{R}$ is even in every momentum coordinate $p_i$: for all $x \in \Omega$, all $p = (p_1, \dots, p_N) \in \mathbb{R}^N$, and all $1 \le i \le N$,
  $$H(x, p_1, \dots, p_{i-1}, p_i, p_{i+1}, \dots, p_N) = H(x, p_1, \dots, p_{i-1}, -p_i, p_{i+1}, \dots, p_N).$$

## Table of binders and hypotheses

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `{N : ℕ}` | standing | Ambient spatial dimension |
| `(a b : Point N)` | source | Box endpoints defining $\Omega = \mathrm{boxOpen}\ a\ b$ (`item10`, l. 2342) |
| `(H : Point N → Point N → ℝ)` | source | Hamiltonian $H(x, p)$ (`item11`, l. 2343) |

## Definition checks

- **Body:** `∀ x ∈ boxOpen a b, ∀ (i : Fin N) (p : Point N), H x (Function.update p i (-p i)) = H x p`. This is a literal transcription of item `item11`.
- **Carrier / type:** `Prop` on `Point N → Point N → ℝ`.
- **Representative independence:** Pointwise predicate on $H$; no quotient representatives.
- **Characterization:** Exact equivalence to item `item11` of Assumption `hprect`.
- **Arbitrary choice / junk values:** None.

## Source vs note and note vs Lean

- Source vs note: Word-for-word match.
- Note vs Lean: Exact match.
- Non-vacuity: Satisfied by $H(x, p) = |p|^2$ (and verified in `Papers.GomesRicciardi2026.NonVacuity`).

## Mechanical warnings

`mfg.py coherence` reports no warnings or problems for `GR-Even-Hamiltonian`.

Verdict: PASS
