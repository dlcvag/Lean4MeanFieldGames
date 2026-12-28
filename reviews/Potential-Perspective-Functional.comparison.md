Verdict: PASS

# Audit Comparison: Potential-Perspective-Functional

- **Note:** `vault/MFG/Potential/Potential-Perspective-Functional.md`
- **Lean declaration:** `MFG.Potential.perspective` (in `lean/MFG/Spec/Potential/Basic.lean`)
- **Challenge:** none (definition)
- **Fingerprint:** `1889f7c1b1c13890817bb3f7748142963b65eebf29b8833fb8eea69b20c4dc17`
- **Source:** Gomes and Ricciardi (2026), *Time Dependent First-Order Mean Field Games with Neumann Boundary Conditions* (`gomesTimeDependentFirstOrder2024`), §2.2, Definition 2.4, p. 7.

## Source Reconstruction

In Gomes and Ricciardi (2026), §2.2, Definition 2.4 (p. 7), given a Lagrangian $L_H : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$, the perspective functional $\Psi_H : \mathbb{R} \times \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ is defined with the MFG momentum-flux sign convention by
$$
\Psi_H(m, w) = \begin{cases} m\,L_H(-w/m) & \text{if } m > 0, \\ 0 & \text{if } m = 0 \text{ and } w = 0, \\ +\infty & \text{otherwise.} \end{cases}
$$
This formula requires only scalar multiplication and negation, so it extends verbatim to any real normed space $E$ and any $L : E \to \overline{\mathbb{R}}$.

## Definition Verdicts

1. **Body:** `if 0 < m then (m : EReal) * L (-m⁻¹ • w) else if m = 0 ∧ w = 0 then 0 else ⊤` — exact three-branch definition matching Definition 2.4 including the `-m⁻¹ • w` sign convention. **PASS.**
2. **Carrier / type:** `{E : Type u_1} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E → EReal) (m : ℝ) (w : E) : EReal` — natural `EReal` codomain accommodating $+\infty$ on $\{m < 0\} \cup \{m = 0, w \neq 0\}$ and wherever $L$ takes $\pm\infty$. **PASS.**
3. **Well-definedness independent of representatives:** Operates directly on `(L, m, w)`; no quotient or representative choice is involved. **PASS.**
4. **Characterization vs. mere consistency:** Exactly defines and characterizes the perspective functional $\Psi_H$ of Definition 2.4. **PASS.**
5. **Arbitrary choice / junk values:** None. In the first branch `0 < m`, `m⁻¹` is never division by zero and `(m : EReal) * L (-m⁻¹ • w)` never hits `0 * ⊤`. **PASS.**

## Comparison & Coherence

- **Note vs. Lean:** Exact match. Statement and Fidelity accurately describe the definition, the sign convention, and the generalization from $L_H$ on $\mathbb{R}^d$ to arbitrary $L : E \to \overline{\mathbb{R}}$ on a real normed space.
- **Coherence:** No coherence warnings for `Potential-Perspective-Functional`.

## Binder Table

| Binder or hypothesis | Classification | Reason |
|---|---|---|
| `{E : Type u_1}` | ruled | Generalization from $\mathbb{R}^d$ to a real normed space where no geometry enters (plan.md section 14; scalar multiplication and negation suffice). |
| `[NormedAddCommGroup E]` | typing | Typeclass prerequisite for `NormedSpace ℝ E`. |
| `[NormedSpace ℝ E]` | ruled | Real vector/normed space structure providing `-m⁻¹ • w` (plan.md section 14). |
| `(L : E → EReal)` | source | Extended-real Lagrangian (generalizing $L_H$ in Gomes–Ricciardi §2.2 Definition 2.4). |
| `(m : ℝ)` | source | Density argument $m \in \mathbb{R}$ in Definition 2.4. |
| `(w : E)` | source | Momentum flux argument $w \in E$ in Definition 2.4. |
