# Fidelity Audit: `AG-Normalization-Invariance`

Verdict: PASS
Rechecked on 20 December 2026; the statement is unchanged (Fidelity now points to `[[AG-Normalization-Invariance-Domains]]` for general domains).
Rechecked on 15 December 2026; the statement is unchanged.

## 1. Premises from the source (reconstructed before reading Lean)

**Source listed:** Y. Ashrafyan and D. A. Gomes, *Quantifying and Minimizing Collision Intensity in Stationary Crowd Flow* (`main_lipschitz_final.tex`, 2026), §4.4, equation `eq:dense_normalization_invariance` (lines 1035–1053), together with `eq:unrelaxed_class_A` (line 746) and `eq:relaxed_class_B` (line 1126).

- **Explicit premises:**
  - $\Omega = B_R(c)$ is an open disk of center $c \in \mathbb{R}^2$ and radius $R > 0$ (off disks $P_0 = 0$ and the normalization is trivial).
  - $\psi \in W^{1,1}(\Omega)$ with $\psi - \psi_b \in W^{1,1}_0(\Omega)$ (prescribed boundary trace).
  - $\widehat\psi := \psi - P_0\psi$.
- **Conclusions (lines 1041–1050):**
  1. $\widehat\psi - \psi_b \in W^{1,1}_0(\Omega)$, $TD^2\widehat\psi = TD^2\psi$ (in distributions), and $P_0\widehat\psi = 0$.
  2. If $\psi \in \mathcal{A}$, then $\widehat\psi \in \mathcal{A}$ and $J[\widehat\psi] = J[\psi]$; likewise if $\psi \in \mathcal{B}$, then $\widehat\psi \in \mathcal{B}$ and $\mathcal{J}[\widehat\psi] = \mathcal{J}[\psi]$.

## 2. Table of binders and hypotheses

The note covers two theorems (`CrowdCollision.diskNormalization_invariance` and `CrowdCollision.diskNormalization_energy`), using `euclDisk`, `diskProj`, `MemW11`, `MemW110`, `IsTestFn`, `TD2Pairing`, `classA`, `energyA`, `classB`, `energyB`. Every binder and hypothesis is classified below:

| Binder or hypothesis | Classification | Notes |
|---|---|---|
| `(c : ℝ × ℝ)` (both theorems) | `source` | Center of the disk $\Omega = B_R(c)$ (§4.4, lines 1035–1052). |
| `{R : ℝ}` (both theorems) | `source` | Radius of the disk $\Omega = B_R(c)$ (§4.4, lines 1035–1052). |
| `(hR : 0 < R)` (both theorems) | `source` | Positivity $R > 0$ of the disk radius (Proposition 4.2, line 852). |
| `{ψb : ℝ × ℝ → ℝ}` (both theorems) | `source` | Boundary lifting $\psi_b$ (`eq:dense_normalization_invariance`, line 1042; no Assumption A3 needed). |
| `{ψ : ℝ × ℝ → ℝ}` (both theorems) | `source` | Stream function $\psi$ (§4.4, line 1035). |
| `(hψ : MemW11 (euclDisk c R) ψ)` (`diskNormalization_invariance`) | `source` | $\psi \in W^{1,1}(\Omega)$ (prescribed-trace hypotheses of Proposition 4.4, line 1035). |
| `(htr : MemW110 (euclDisk c R) (fun p => ψ p - ψb p))` (`diskNormalization_invariance`) | `source` | $\psi - \psi_b \in W^{1,1}_0(\Omega)$ (line 1035). |

## 3. Constants and witnesses in the conclusion

Both theorems assert exact equalities and set memberships with no unspecified constants or existential witnesses.

## 4. Source against note

- Stating the normalization on the disk $B_R(c)$ captures the nontrivial case (the paper notes at line 1051 that off disks the normalization is the identity).
- Both `eq:dense_normalization_invariance` and its consequence for $\mathcal{A}, J$ and $\mathcal{B}, \mathcal{J}$ match lines 1041–1050 verbatim, with no unnecessary Assumption A3 hypothesis on $\psi_b$.

## 5. Note against Lean

The prose Statement in `vault/Papers/AshrafyanGomes2026/AG-Normalization-Invariance.md`, the challenge signatures in `examples/AshrafyanGomes2026/Challenges/Papers/AshrafyanGomes2026/MainTheorems.lean`, and the proved theorem signatures in `examples/AshrafyanGomes2026/lean/Papers/AshrafyanGomes2026/Normalization.lean` agree completely.

## 6. Checks: vacuity, junk values, definitions, readability, weak targets, known traps

- **Vacuity:** Non-vacuous (e.g., $c = (0, 0), R = 1, \psi_b \equiv 0, \psi = q_0 \in \mathcal{A} \subset \mathcal{B}$).
- **Junk values:** `hR : 0 < R` ensures $\int_{B_R(c)} q_0^2 > 0$, so `diskProj` never divides by zero. In `diskNormalization_energy`, `ψ ∈ classA` provides a genuine `HasTD2Density` (unique a.e.), so `energyA` never hits its `else 0` branch.
- **Definitions:** Faithful to the paper.
- **Readability:** Clear and concise.
- **Weak targets / known traps:** None.

## 7. Mechanical warnings

`python3 tools/mfg.py coherence` reported `coherence: 1116 notes, 0 problems` and no warnings for `AG-Normalization-Invariance`.
