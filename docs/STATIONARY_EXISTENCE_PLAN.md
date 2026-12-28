# Plan: Existence and Regularity for Stationary Second-Order Mean-Field Games on the Torus

Date: 5 November 2026. Agent: Antigravity. Branch: `work/STATIONARY-EXISTENCE-PLAN`.
Task: `STATIONARY-EXISTENCE-PLAN` (`MFG/StationaryExistence`).
Sources examined:
- Diogo A. Gomes, Edgard A. Pimentel, and Vardan Voskanyan, *Regularity Theory for Mean-Field Game Systems* (`literature/books/GomesPimentelVoskanyan2016.pdf`, citekey `GPV`), Chapters 1, 3, 4, 6, 7, 10, and 11.
- Rita Ferreira, Diogo Gomes, and Terézia Üçer, *Solving mean-field games with monotone operators* (`paper_registry/FerreiraGomesUcer2025.toml`, citekey `ferreiraSolvingMeanFieldGames2025`), together with `paper_registry/analysis/FerreiraGomesUcer2025.md`, `paper_registry/analysis/FerreiraGomesUcer2025-port-plan.md`, `Challenges/Papers/FerreiraGomesUcer2025/MainTheorems.lean`, and `lean/Papers/FerreiraGomesUcer2025/Spec/`.
- Sibling repositories (read-only): `<sibling folders>/stationary MFG/StationaryMFG` and `<sibling folders>/WeakStrongUniqueness/WeakStrongMFG`.

---

## 1. What the Book (`GPV`) and Papers Need

### 1.1 The Stationary Second-Order Systems in `GPV`

In `GPV`, stationary second-order mean-field games on the $d$-dimensional torus $\mathbb{T}^d$ are studied in three closely related formulations:

1. **Ergodic (effective-Hamiltonian) stationary problem with separable quadratic Hamiltonian** (`GPV` eq. `(6.1)`, p. 61, L21–L27; eq. `(7.1)`, p. 73, L08–L13; eq. `(7.7)`, p. 75, L37–L42; eq. `(11.4)`, p. 97, L44–L49; general form in eq. `(1.21)`, p. 12, L55–L61):
   $$
   \begin{cases}
   -\Delta u + \frac{1}{2}|Du|^2 + V(x) = F(m) + \overline{H} & \text{in } \mathbb{T}^d, \\
   -\Delta m - \operatorname{div}(m Du) = 0 & \text{in } \mathbb{T}^d, \\
   \int_{\mathbb{T}^d} u\,dx = 0, \quad \int_{\mathbb{T}^d} m\,dx = 1, \quad m > 0,
   \end{cases}
   $$
   where $(u, m, \overline{H}) \in C^\infty(\mathbb{T}^d) \times C^\infty(\mathbb{T}^d) \times \mathbb{R}$ (or $H^k(\mathbb{T}^d)$), $V \in C^\infty(\mathbb{T}^d)$ is the spatial potential, and $F : \mathbb{R}^+ \to \mathbb{R}$ (denoted $g(m)$ in Chapter 11) is the local mean-field coupling, with primary model cases $F(m) = m^\alpha$ ($\alpha > 0$) and $F(m) = \ln m$.

2. **Discounted stationary congestion problem** (`GPV` eq. `(7.2)`, p. 73, L56–L61):
   $$
   \begin{cases}
   u - \Delta u + \frac{|Du|^2}{2 m^\alpha} + V(x) = 0 & \text{in } \mathbb{T}^d, \\
   m - \Delta m - \operatorname{div}(m^{1-\alpha} Du) = 1 & \text{in } \mathbb{T}^d,
   \end{cases}
   $$
   with congestion exponent $0 < \alpha < 1$ and smooth periodic potential $V : \mathbb{T}^d \to \mathbb{R}$.

3. **One-parameter homotopy family for the continuation method** (`GPV` eq. `(11.5)`, p. 97, L76–L81):
   $$
   \begin{cases}
   -\Delta u_\lambda + \lambda\left(\frac{1}{2}|Du_\lambda|^2 + V(x)\right) - \lambda g(m_\lambda) - (1 - \lambda) g(m_\lambda) = H^\lambda, \\
   \Delta m_\lambda + \lambda \operatorname{div}(m_\lambda Du_\lambda) = 0,
   \end{cases}
   $$
   for $\lambda \in [0, 1]$, where $\lambda g(m_\lambda) + (1 - \lambda) g(m_\lambda) = g(m_\lambda)$ keeps the monotone coupling active at all $\lambda \in [0, 1]$ while scaling the drift and potential by $\lambda$.

---

### 1.2 Chain of A Priori Estimates in `GPV` (Chapters 3, 4, 6, 7)

| Step | `GPV` Reference | Mathematical Content | Analytical Ingredients Needed |
|---|---|---|---|
| **E1. Upper bound on $\overline{H}$** | Prop. 6.1 (p. 62, L09–L20) | If $F \ge 0$, then $\overline{H} \le \sup_{\mathbb{T}^d} V$. | Attainment of minimum of $u$ on $\mathbb{T}^d$ at $x_0$, $Du(x_0) = 0$, $\Delta u(x_0) \ge 0$, and $F(m(x_0)) \ge 0$. |
| **E2. First-order multiplier identity & energy bound** | Example 6.2, Prop. 6.3, eqs. `(6.4)`–`(6.6)` (p. 62, L21–L68) | Identity: $\int_{\mathbb{T}^d} \bigl(\frac{1}{2}|Du|^2(1+m) + m F(m)\bigr)\,dx = \int_{\mathbb{T}^d} \bigl(V(m-1) + F(m)\bigr)\,dx$. Under `(6.4)` ($\int F(m) \le C + \frac{1}{2}\int m F(m)$), $\int \bigl(\frac{1}{2}|Du|^2(1+m) + \frac{1}{2}m F(m)\bigr)\,dx \le C$. Verified for $F(m) = m^\alpha$ and $F(m) = \ln m$ (Example 6.2). | Periodic integration by parts (`periodic_cell_integration_by_parts`): testing HJ with $m - 1$ and FP with $-u$ cancels $-\int (m-1)\Delta u + \int u \Delta m = 0$ and combines $-\int u \operatorname{div}(m Du) = \int m |Du|^2$ with $\frac{1}{2}\int (m-1)|Du|^2$. |
| **E3. Two-sided bound on $\|\overline{H}\|$** | Cor. 6.4 & Rem. 6.5 (p. 62, L71–p. 63, L20) | $\|\overline{H}\| \le C$ for $F \ge 0$ satisfying `(6.4)`, and for $F(m) = \ln m$. | Integrating HJ over $\mathbb{T}^d$ using $\int_{\mathbb{T}^d} \Delta u = 0$, combined with Prop. 6.1, Prop. 6.3, and (for $F(m) = \ln m$) Jensen's inequality $\int \ln m \le \ln \int m = 0$ plus $s \ln s \ge -1/e$. |
| **E4. Second-order Hessian / density-gradient identity** | Prop. 6.9, eqs. `(6.10)`–`(6.12)` (p. 64, L102–p. 65, L43) | $\int_{\mathbb{T}^d} \bigl(|D^2 u|^2 m + F'(m)|Dm|^2\bigr)\,dx = -\int_{\mathbb{T}^d} \Delta V \, m\,dx \le C$. | Differentiating HJ twice ($\Delta$), multiplying by $m$, integrating by parts, using Schwarz symmetry of mixed partials (`second_derivative_symmetric`), the Bochner identity $\frac{1}{2}\Delta(|Du|^2) = |D^2 u|^2 + Du \cdot D(\Delta u)$, and testing FP with $\Delta u$. |
| **E5. Integral Bernstein estimate for stationary HJ** | Lemma 3.10 & Thm. 3.11 (p. 25, L30–p. 27, L116); applied in Thm. 7.1 (p. 73, L32–L50) | For $-\Delta u + \frac{1}{2}|Du|^2 + W(x) = \overline{H}$, testing $-\Delta v + 2|D^2 u|^2 + Du \cdot Dv + 2 DW \cdot Du = 0$ ($v = |Du|^2$) with $v^p$ and using $\|D^2 u\|^2 \ge \frac{1}{d}|\Delta u|^2$ and Sobolev embedding gives $\|Du\|_{L^{2d(p+1)/(d-2)}} \le C_p(1 + \|W\|_{L^{2d(p+1)/(d+2p)}})$. For $F(m) = m^\alpha$ with $0 < \alpha \le \frac{1}{d-1}$, Prop. 6.9 + Sobolev gives $m^{\alpha + 1/2} \in W^{1,2} \hookrightarrow L^{2^*}$, so $F(m) \in L^r$ ($r > d$) and $\|Du\|_{L^q(\mathbb{T}^d)} \le C_q$ for all $q > 1$. | Bochner identity for $v = |Du|^2$, pointwise trace-Cauchy inequality $|\Delta u|^2 \le d |D^2 u|^2$, Sobolev inequality $W^{1,2}(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ ($d > 2$), Young's inequality with absorption. |
| **E6. Stationary congestion bounds ($0 < \alpha < 1$)** | Lemma 7.2 & Prop. 7.3 (p. 73, L64–p. 75, L30) | Lemma 7.2: $\|u\|_{L^\infty} \le \|V\|_{L^\infty}$, $m \ge 0$, $\int m = 1$. Prop. 7.3: $\|1/m\|_{L^\infty(\mathbb{T}^d)} \le C$. | Maximum principle at extrema of $u$ and $m$; algebraic cancellation identity `(7.4)`–`(7.6)` combining $\frac{1}{r m^r}\Delta u$ and $\frac{1}{(r+1-\alpha)m^{r+1-\alpha}}\operatorname{div}(m^{1-\alpha}Du)$, followed by Moser-type iteration in $r \to \infty$ via Sobolev embedding on $m^{-r/2}$. |
| **E7. Logarithmic coupling $H^1$ bounds ($F = \ln m$)** | Prop. 7.4, Rem. 7.5, Prop. 7.6 (p. 75, L48–p. 76, L214) | Prop. 7.4: $\|\ln m\|_{H^1(\mathbb{T}^d)} \le C$. Prop. 7.6: $\||\ln m|^p\|_{H^1(\mathbb{T}^d)} \le C_p$ for all $1 \le p < \infty$ (hence $\ln m \in L^q(\mathbb{T}^d)$ for all $q < \infty$, and $m, 1/m \in L^\infty$ in $d = 2$). | Testing FP with $1/m$ (or $\ln m$) gives $\int |D\ln m|^2 = -\int m^{-1} Dm \cdot Du \le \int |Du|^2 \le C$ (cf. Prop. 4.5, p. 36, L76–L86); testing HJ with $m^r - 1$ gives $\int m^r |Du|^2 \le C_r$ (`(7.9)`, p. 76, L153); testing FP with $\pm |\ln m|^{2p}$ and splitting $\{m < 1\}$ vs. $\{m \ge 1\}$ bounds $\int |D(|\ln m|^p)|^2$ (`(7.10)`–`(7.11)`, p. 76, L161–L208); Poincaré–Wirtinger on $\ln m$. |

---

### 1.3 Bootstrapping Regularity and Continuation/Fixed-Point Existence in `GPV` (Chapters 10 & 11)

#### A. Bootstrapping Regularity (Chapter 11, Sections 11.1–11.2, pp. 95–96)

1. **Proposition 11.1 (`GPV` p. 95, L26–L69) — $W^{1,q}$ regularity of $\ln m$:**
   - From Proposition 7.6 and Sobolev embedding, $\ln m \in L^q(\mathbb{T}^d)$ for every $1 < q < \infty$.
   - Viewing $-\Delta u + \frac{1}{2}|Du|^2 + (V(x) - \ln m) = \overline{H}$ as a Hamilton–Jacobi equation with right-hand side in $L^q(\mathbb{T}^d)$ for all $q < \infty$, the integral Bernstein estimate (Theorem 3.11) yields $Du \in L^q(\mathbb{T}^d)$ for all $q > 1$.
   - Therefore $-\Delta u = \overline{H} - V + \ln m - \frac{1}{2}|Du|^2 \in L^q(\mathbb{T}^d)$ for all $q > 1$. By periodic elliptic $L^q$ (Calderón–Zygmund) regularity, $u \in W^{2,q}(\mathbb{T}^d)$ for all $q > 1$, and by Morrey's embedding, $u \in C^{1,\beta}(\mathbb{T}^d)$ (in particular $Du \in L^\infty(\mathbb{T}^d)$).
   - Setting $w = -2\ln m$, the Fokker–Planck equation $-\Delta m - \operatorname{div}(m Du) = 0$ transforms into the quadratic Hamilton–Jacobi equation
     $$-\Delta w + \frac{1}{2}|Dw|^2 + 2\bigl(\Delta u - D\ln m \cdot Du\bigr) = 0.$$
   - Since $\Delta u \in L^q$ for all $q > 1$, $Du \in L^\infty$, and $D\ln m \in L^2$ (Proposition 7.4), a finite bootstrap alternating Theorem 3.11 on $w$ with Hölder's inequality on $D\ln m \cdot Du$ upgrades $Dw = -2 D\ln m$ from $L^2(\mathbb{T}^d)$ to $L^q(\mathbb{T}^d)$ for every $q > 1$.
   - For $q > d$, Morrey's embedding $W^{1,q}(\mathbb{T}^d) \hookrightarrow L^\infty(\mathbb{T}^d)$ immediately gives $\|\ln m\|_{L^\infty(\mathbb{T}^d)} \le C$, hence uniform upper and positive lower bounds $0 < c_0 \le m(x) \le C_0$ on $\mathbb{T}^d$.

2. **Proposition 11.2 (`GPV` p. 96, L05–L23) — Higher Sobolev $W^{k,q}$ regularity:**
   - Once $u \in W^{2,q}(\mathbb{T}^d)$ and $m, \ln m \in W^{1,q}(\mathbb{T}^d)$ for all $q > 1$ (with $m$ bounded away from $0$), differentiating the FP equation $-\Delta m = \operatorname{div}(m Du) = Dm \cdot Du + m \Delta u \in L^q(\mathbb{T}^d)$ and applying elliptic $W^{2,q}$ regularity gives $m \in W^{2,q}(\mathbb{T}^d)$ for all $q > 1$.
   - Differentiating the HJ equation shows $-\Delta(\partial_i u) = -\partial_i(\frac{1}{2}|Du|^2 + V - g(m)) \in L^q(\mathbb{T}^d)$, so $u \in W^{3,q}(\mathbb{T}^d)$.
   - By induction on $k \ge 1$, alternating elliptic $W^{2,q}$ regularity on $\partial^\alpha u$ and $\partial^\alpha m$ with Sobolev product/chain rules yields $\|D^k u\|_{L^q(\mathbb{T}^d)} + \|D^k m\|_{L^q(\mathbb{T}^d)} \le C_{k,q}$ for all $k \ge 1$ and $q > 1$, and hence $u, m \in C^\infty(\mathbb{T}^d)$ by Sobolev/Morrey embedding.

#### B. Existence via the Continuation Method (Chapter 11, Sections 11.3–11.4, pp. 96–100)

- **Function spaces (`GPV` p. 97, L50–L75):** Fix an integer $k > d/2 + 1$ so that $H^k(\mathbb{T}^d) \hookrightarrow C^1(\mathbb{T}^d)$ and $H^{k-2}(\mathbb{T}^d)$ is a Banach algebra when $k - 2 > d/2$ (or $H^k$ is an algebra and controls products in $H^{k-2}$). Define:
  - $\dot{H}^j(\mathbb{T}^d) = \{u \in H^j(\mathbb{T}^d) : \int_{\mathbb{T}^d} u\,dx = 0\}$,
  - $H_+^k(\mathbb{T}^d) = \{m \in H^k(\mathbb{T}^d) : m > 0 \text{ on } \mathbb{T}^d\}$,
  - $F^j = \dot{H}^j(\mathbb{T}^d) \times H^j(\mathbb{T}^d) \times \mathbb{R}$, and $F_+^k = \dot{H}^k(\mathbb{T}^d) \times H_+^k(\mathbb{T}^d) \times \mathbb{R} \subset F^k$ (open in $F^k$ because $H^k(\mathbb{T}^d) \hookrightarrow C^0(\mathbb{T}^d)$ for $k > d/2$).
- **Nonlinear operator (`GPV` eq. `(11.6)`, p. 97, L82–L104):** $E : [0, 1] \times F_+^k \to F^{k-2}$,
  $$
  E(\lambda, u, m, H) := \begin{pmatrix}
  -\Delta u + \lambda\bigl(\frac{1}{2}|Du|^2 + V(x)\bigr) - g(m) - H - \int_{\mathbb{T}^d} \bigl(\lambda(\frac{1}{2}|Du|^2 + V) - g(m) - H\bigr)\,dx \\
  \Delta m + \lambda \operatorname{div}(m Du) \\
  \int_{\mathbb{T}^d} m\,dx - 1
  \end{pmatrix}.
  $$
- **Base point $\lambda = 0$ (`GPV` Remark 11.3, p. 97, L113–L124):** $(u_0, m_0, H^0) = (0, 1, -g(1)) \in F_+^k$ is the unique solution of $E(0, v) = 0$.
- **Theorem 11.4 (`GPV` p. 97, L126–p. 100, L13):** Let $\Lambda := \{\lambda \in [0, 1] : \exists v_\lambda \in F_+^k,\; E(\lambda, v_\lambda) = 0\}$.
  1. **Closedness of $\Lambda$ (`GPV` p. 98, L05–L19):** By Propositions 11.1 and 11.2, any solution $(u_{\lambda_n}, m_{\lambda_n}, H^{\lambda_n})$ satisfies $\lambda$-uniform bounds in $W^{k+1, 2}(\mathbb{T}^d)$ and $\|1/m_{\lambda_n}\|_{L^\infty(\mathbb{T}^d)} \le C$. By Rellich–Kondrachov compactness $H^{k+1}(\mathbb{T}^d) \hookrightarrow \hookrightarrow H^k(\mathbb{T}^d)$, a subsequence converges in $F_+^k$ to a solution at the limit $\lambda$.
  2. **Openness of $\Lambda$ (`GPV` p. 98, L20–p. 100, L13):** By the Banach-space Implicit Function Theorem (`ImplicitFunctionData`), it suffices to prove that the partial Fréchet derivative $L_\lambda = D_2 E(\lambda, v_\lambda) : F^k \to F^{k-2}$ (`GPV` eq. `(11.8)`, p. 98, L29–L42),
     $$
     L_\lambda(\psi, f, h) = \begin{pmatrix}
     -\Delta\psi + \lambda Du_\lambda \cdot D\psi - g'(m_\lambda) f - h - \int_{\mathbb{T}^d} \bigl(\lambda Du_\lambda \cdot D\psi - g'(m_\lambda) f - h\bigr)\,dx \\
     \Delta f + \lambda \operatorname{div}(m_\lambda D\psi + f Du_\lambda) \\
     \int_{\mathbb{T}^d} f\,dx
     \end{pmatrix},
     $$
     is a topological isomorphism. `GPV` reduces this to showing that the bounded bilinear form $B_\lambda : F^1 \times F^1 \to \mathbb{R}$ (`GPV` eq. `(11.10)`, p. 98, L71–L80),
     $$
     B_\lambda[w_1, w_2] := \int_{\mathbb{T}^d} \Bigl(\bigl(L_\lambda^1(\psi_1, f_1, h_1) + h_1\bigr) f_2 - L_\lambda^2(\psi_1, f_1) \psi_2\Bigr)\,dx + h_1 \int_{\mathbb{T}^d} f_2\,dx,
     $$
     induces a Riesz operator $A : F^1 \to F^1$ (`⟨A w_1, w_2⟩_{F^1} = B_\lambda[w_1, w_2]`) that is a linear homeomorphism (`Claims 11.5–11.11`, pp. 98–99):
     - Using the stationary FP equation $\Delta m_\lambda + \lambda \operatorname{div}(m_\lambda Du_\lambda) = 0$, the cross terms in $B_\lambda[w, w]$ cancel by integration by parts (`GPV` p. 98, L102–L112), leaving the **Lasry–Lions linearized monotonicity identity** (`GPV` eq. `(11.11)`, p. 98, L101):
       $$B_\lambda[w, w] = \int_{\mathbb{T}^d} \bigl(m_\lambda |D\psi|^2 + g'(m_\lambda) f^2\bigr)\,dx.$$
     - Since $m_\lambda \ge c_0 > 0$ and $g'(m_\lambda) \ge \delta_0 > 0$, $B_\lambda[w, w]$ controls $\|D\psi\|_{L^2}^2 + \|f\|_{L^2}^2$, hence $\|\psi\|_{\dot{H}^1}^2 + \|f\|_{L^2}^2$ by Poincaré's inequality on $\dot{H}^1(\mathbb{T}^d)$.
     - Testing $B_\lambda[w_n, \tilde{w}]$ with $\tilde{w} = (f_n - \int f_n, 0, 0)$ controls $\|Df_n\|_{L^2}$, and testing with $\tilde{w} = (0, 1, 0)$ controls $|h_n|$ (`GPV` Claim 11.8, p. 99, L20–L52), yielding the coercivity / lower-bound estimate $\|A w\|_{F^1} \ge c \|w\|_{F^1}$ (injectivity and closed range of $A$), while the same argument on $A^*$ gives $\ker A^* = \{0\}$ (surjectivity of $A$, `Claims 11.9–11.11`, p. 99, L53–L80), and elliptic regularity lifts $F^1$-solvability to $F^k$ (`Claim 11.12`, p. 99, L81–p. 100, L13).

#### C. Existence via Non-Local Regularization and Fixed Point (Chapter 10, Section 10.2, pp. 92–94, and Chapter 11, p. 95, L05–L20)

- As noted at the beginning of Chapter 11 (`GPV` p. 95, L05–L20), the alternative route to stationary existence is to replace $g(m)$ by the symmetric mollification $g_\epsilon(m) = \eta_\epsilon * g(\eta_\epsilon * m)$ (`GPV` eq. `(11.2)`, p. 95, L14–L19):
  1. For each fixed $\epsilon > 0$, `GPV` Chapter 10 (Section 10.2, Theorem 10.2, pp. 92–94) solves the regularized problem via **Schauder's Fixed-Point Theorem** (`Theorem 10.1`, p. 91, L21–L25): given a probability density $m$, solve the decoupled viscous HJ equation for $u_m$, then solve the linear Fokker–Planck equation (or evaluate the explicit invariant measure / fixed point map $m \mapsto \xi(m)$), and use Rellich–Kondrachov / Arzelà–Ascoli compactness to obtain a fixed point $(u_\epsilon, m_\epsilon)$.
  2. Notice that $\int_{\mathbb{T}^d} (m_1 - m_2)\bigl(g_\epsilon(m_1) - g_\epsilon(m_2)\bigr)\,dx = \int_{\mathbb{T}^d} (\eta_\epsilon * (m_1 - m_2))\bigl(g(\eta_\epsilon * m_1) - g(\eta_\epsilon * m_2)\bigr)\,dx \ge 0$ preserves Lasry–Lions monotonicity and the first- and second-order energy identities uniformly in $\epsilon > 0$.
  3. Passing to the limit $\epsilon \to 0$ via the $\epsilon$-uniform $W^{k,q}$ bounds of Propositions 11.1–11.2 yields a smooth solution of `(11.1)`.

---

### 1.4 Relation to `FerreiraGomesUcer2025` (`ferreiraSolvingMeanFieldGames2025`) and Sibling Formalizations

| Feature | `GPV` (Chapters 6, 7, 10, 11) | `FerreiraGomesUcer2025` (`ferreiraSolvingMeanFieldGames2025`) | `WeakStrongUniqueness` (`Rmfg`, Track 2) |
|---|---|---|---|
| **Order of PDE system** | **Second-order** ($\Delta u, \Delta m$, viscosity $\nu = 1$). | **First-order** (no $\Delta u$ or $\Delta m$; purely hyperbolic/degenerate transport). | **Second-order** ($\operatorname{div}(a(x)Du), \operatorname{div}(a(x)Dm)$) with higher-order regularization $\sigma(\Delta^{2k} u, \Delta^{2k} m)$. |
| **Time / discounting** | Undiscounted ergodic problem with effective Hamiltonian $\overline{H}$ (eq. `(6.1)`), plus discounted congestion problem (eq. `(7.2)`). | Discounted stationary problem ($-u - H(x, Du, m) + V = 0$, $m - \operatorname{div}(m D_p H) - 1 = 0$). | Discounted stationary problem with penalization $\beta_\sigma(m)$. |
| **Solution concept & spaces** | Classical smooth solutions $(u, m, \overline{H}) \in C^\infty(\mathbb{T}^d)^2 \times \mathbb{R}$ via Hilbert Sobolev spaces $H^k(\mathbb{T}^d)$ ($k > d/2 + 1$). | Weak (variational inequality) and strong ($L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$) solutions (`IsWeakSolution`, `IsStrongSolution` in `Spec/Solutions.lean`), with $H(x, Du, m) \le V - u$ a.e. and equality on $\{m > 0\}$. | Classical solutions of `Rmfg` converging weakly in $W^{1,2}(\mathbb{T}^d)$ to strong ($W^{1,2} \times W^{2,2}$) solutions of the second-order quadratic system. |
| **Role of Lasry–Lions monotonicity** | 1. Gives the first-order multiplier cancellation (Prop. 6.3).<br>2. Makes $F'(m)|Dm|^2 \ge 0$ in the second-order Bochner identity (Prop. 6.9).<br>3. Makes the linearized bilinear form $B_\lambda[w, w] = \int (m_\lambda |D\psi|^2 + g'(m_\lambda)f^2) \ge 0$ coercive in the continuation method (Thm. 11.4).<br>4. Gives classical uniqueness (Thm. 1.3, p. 13, and plan.md §14 representative target). | Makes the full nonlinear MFG operator $(m, u) \mapsto (-u - H + V,\; m - \operatorname{div}(m D_p H) - 1)$ monotone on $L^{\bar\beta}(\mathbb{T}^d) \times W^{1,\bar\gamma}(\mathbb{T}^d)$ (`HypothesisMonotone` in `Spec/Hamiltonian.lean`), enabling direct existence via **Minty / Browder–Minty variational inequalities** without any second-order elliptic regularity or compact Sobolev embedding. | Makes the subtracted weak-strong functional coercive (`coercive_identity_Q` in `Quadratic/Coercive.lean`) and makes $\beta'_\sigma(m)|Dm|^2 + |Dm|^2/m \ge 0$ in `Lemma:SOE`. |
| **Existence mechanism** | **Continuation (Implicit Function Theorem)** in $H^k(\mathbb{T}^d)$ (Thm. 11.4) or **Schauder Fixed Point** on mollified system (Ch. 10). Needs $W^{2,q}$ elliptic regularity, Rellich–Kondrachov compactness, and Sobolev embeddings. | **Debrunner–Flor / Browder–Minty Variational Inequality** (`exists_weak_vi`, `exists_strong_vi` in `AnalysisBase/Monotone/VariationalInequality.lean`) applied to an $\varepsilon$-regularized $\gamma$-Laplacian operator $A_\varepsilon$, then weak compactness in reflexive $L^p \times W^{1,\gamma}$ and a Yosida/infimal-convolution limit (`InfimalConvolution`). **Uses no compact embedding and no elliptic regularity.** | Imports existence of classical solutions of `Rmfg` as a hypothesis (`IsClassicalSolution_Rmfg`), proves $\sigma$-uniform `Lemma:FOE` and `Lemma:SOE`, and extracts weak $W^{1,2}$ limits + Rellich compactness (`Quadratic/Compactness.lean`, `Quadratic/Rellich.lean`). |
| **Shared foundations** | Torus model (`UnitAddTorus` / `euclideanCell`), `SmoothPeriodic`, periodic integration by parts (`periodic_cell_integration_by_parts`), `W1p` Sobolev space, Poincaré–Wirtinger (`TorusPoincare.poincare`), reflexivity and weak sequential compactness (`Torus.exists_subseq_weakly_tendsto`), Young/Hölder/Jensen inequalities, and pointwise entropy inequalities ($\ln s \le s - 1$, $s \le C_\delta + \delta s \ln s$). | Same torus model, `SmoothPeriodic`, periodic IBP, `W1p`, Poincaré–Wirtinger, reflexivity, weak sequential compactness, and $L^p$ inequalities, plus `AnalysisBase/Monotone/VariationalInequality.lean` and `BrowderMinty.lean`. | Already formalizes the exact first- and second-order multiplier and Bochner identities (`first_order_identity`, `second_order_identity_sum` in `WeakStrongMFG/Quadratic/Estimates.lean`), $H^1 \hookrightarrow L^{2^*}$ (`SobolevEmbedding.lean`), and $H^1 \hookrightarrow \hookrightarrow L^2$ (`Rellich.lean`). |

**Key takeaway on the relationship:**
- `FerreiraGomesUcer2025` bypasses all second-order PDE regularity (Calderón–Zygmund $W^{2,q}$, Bernstein $L^q$ gradient bounds, Moser-type $\ln m$ iterations, and IFT/Schauder) by working in the monotone variational inequality framework on reflexive $L^p \times W^{1,\gamma}$ spaces.
- Conversely, `GPV`'s second-order theory produces **classical $C^\infty$ solutions with strictly positive density $m > 0$** by combining the Lasry–Lions multiplier structure (shared with `FerreiraGomesUcer2025`) with elliptic regularity ($-\Delta$), the Bochner second-order identity, and the integral Bernstein estimate.
- Crucially, the algebraic core of `GPV` Chapter 6 (the first-order multiplier identity Proposition 6.3 and the second-order Bochner–MFG identity Proposition 6.9) has **already been formalized and proved in Lean 4** in the sibling repository `WeakStrongUniqueness/WeakStrongMFG/Quadratic/Estimates.lean` (`first_order_identity`, `first_order_estimates`, `second_order_identity_fp`, `second_order_identity_hjb`, `second_order_identity_sum`, `second_order_estimates`), and can be ported to `Lean4MFG` with substantial simplification (setting $a \equiv 1$, $b \equiv 0$, $\sigma = 0$).

---

## 2. What Mathlib, `lean/`, and the Read-Only Siblings Already Have

All declaration names below were verified by searching `.lake/packages/mathlib`, `lean/`, `<sibling folders>/stationary MFG/StationaryMFG`, `<sibling folders>/WeakStrongUniqueness/WeakStrongMFG`, and `<sibling folders>/LpSpaces`.

### 2.1 Pinned Mathlib (`.lake/packages/mathlib`)

| Topic | File in `.lake/packages/mathlib/Mathlib/` | Exact Declaration Names |
|---|---|---|
| **Implicit Function Theorem** | `Analysis/Calculus/Implicit.lean` | `ImplicitFunctionData`, `ImplicitFunctionData.implicitFunction`, `ImplicitFunctionData.toOpenPartialHomeomorph`, `ImplicitFunctionData.prodFun_implicitFunction`, `ImplicitFunctionData.hasStrictFDerivAt_implicitFunction`, `HasStrictFDerivAt.implicitFunctionDataOfComplemented`, `HasStrictFDerivAt.implicitFunctionOfComplemented` |
| **Inverse Function Theorem** | `Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean` | `HasStrictFDerivAt.toOpenPartialHomeomorph`, `HasStrictFDerivAt.localInverse` |
| **Banach Open Mapping & Isomorphism** | `Analysis/Normed/Operator/Banach.lean` | `ContinuousLinearMap.isOpenMap`, `ContinuousLinearEquiv.ofBijective`, `ContinuousLinearMap.equivRange`, `ContinuousLinearMap.antilipschitzConstant_of_injective_of_isClosed_range`, `LinearMap.continuous_of_isClosed_graph`, `LinearMap.ofIsClosedGraph` |
| **Lax–Milgram Theorem** | `Analysis/InnerProductSpace/LaxMilgram.lean` | `IsCoercive`, `IsCoercive.bounded_below`, `IsCoercive.antilipschitz`, `IsCoercive.ker_eq_bot`, `IsCoercive.range_eq_top`, `IsCoercive.continuousLinearEquivOfBilin`, `IsCoercive.unique_continuousLinearEquivOfBilin` |
| **Hilbert Riesz Representation** | `Analysis/InnerProductSpace/Dual.lean` | `InnerProductSpace.toDual`, `InnerProductSpace.continuousLinearMapOfBilin` |
| **Schwarz Symmetry of 2nd Derivative** | `Analysis/Calculus/ContDiff/Symmetric.lean` | `second_derivative_symmetric`, `ContDiffAt.isSymmSndFDerivAt` |
| **Extrema & 1st/2nd Derivative Tests** | `Analysis/Calculus/LocalExtr/Basic.lean`, `Topology/ContinuousOn.lean` | `IsLocalMin.hasFDerivAt_eq_zero`, `IsLocalMin.fderiv_eq_zero`, `IsLocalExtr.hasDerivAt_eq_zero`, `IsCompact.exists_isMinOn`, `IsCompact.exists_isMaxOn` |
| **Gagliardo–Nirenberg–Sobolev on $\mathbb{R}^d$** | `Analysis/Calculus/SobolevInequality.lean` | `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`, `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_le` |
| **Torus & Fourier Analysis** | `Analysis/Fourier/AddCircle.lean`, `Analysis/Fourier/UnitAddTorus.lean`, `MeasureTheory/Group/UnitAddTorus.lean` | `UnitAddTorus`, `UnitAddTorus.measurableEquivPiIoc`, `UnitAddTorus.measurePreserving_equivPiIoc`, `UnitAddTorus.mFourier`, `UnitAddTorus.mFourierCoeff`, `UnitAddTorus.hasSum_fourierSeries`, `span_mFourier_closure_eq_top` |
| **Arzelà–Ascoli & Compactness** | `Topology/ContinuousMap/Bounded/ArzelaAscoli.lean` | `BoundedContinuousFunction.arzela_ascoli` |
| **Banach Fixed Point** | `Topology/MetricSpace/Contracting.lean` | `ContractingWith.fixedPoint`, `ContractingWith.exists_fixedPoint`, `efixedPoint` |
| **Convexity & Jensen's Inequality** | `Analysis/Convex/Integral.lean`, `Analysis/SpecialFunctions/Log/Basic.lean` | `ConvexOn.map_integral_le`, `ConcaveOn.le_map_integral`, `Real.log_le_sub_one_of_pos`, `Real.strictConcaveOn_log_Ioi` |

### 2.2 This Repository (`lean/`)

| Topic | File in `lean/` | Exact Declaration Names |
|---|---|---|
| **Torus Measure, Cell Bridge & Smooth Periodic IBP** | `lean/AnalysisBase/Domains/TorusModel.lean` | `AnalysisBase.Domains.torusMeasure`, `AnalysisBase.Domains.IsPeriodic`, `AnalysisBase.Domains.partialDeriv`, `AnalysisBase.Domains.euclideanCell`, `AnalysisBase.Domains.piCell`, `AnalysisBase.Domains.torusQuotient`, `AnalysisBase.Domains.torusQuotient_measurePreserving`, `AnalysisBase.Domains.integral_lift`, `AnalysisBase.Domains.quotient_eLpNorm`, `AnalysisBase.Domains.integral_partialDeriv_eq_zero`, `AnalysisBase.Domains.periodic_cell_integration_by_parts`, `AnalysisBase.Domains.IsPeriodic.partialDeriv` |
| **Weak Derivatives & Smooth Periodic Tests** | `lean/AnalysisBase/Domains/TorusWeakDerivative.lean` | `AnalysisBase.Domains.SmoothPeriodic`, `AnalysisBase.Domains.SmoothPeriodic.toTorus`, `AnalysisBase.Domains.SmoothPeriodic.derivToTorus`, `AnalysisBase.Domains.SmoothPeriodic.gradientToTorus`, `AnalysisBase.Domains.HasWeakDeriv`, `AnalysisBase.Domains.HasWeakDerivLp`, `AnalysisBase.Domains.HasWeakDeriv.unique`, `AnalysisBase.Domains.HasWeakDerivLp.unique`, `AnalysisBase.Domains.SmoothPeriodic.hasWeakDeriv` |
| **Torus Smoothing & Convolution** | `lean/AnalysisBase/Domains/TorusSmoothing.lean`, `PeriodicConvolution.lean` | `AnalysisBase.Domains.cellKernel`, `AnalysisBase.Domains.cellKernel_convolution_lift`, `AnalysisBase.Domains.cellKernel_smoothing`, `AnalysisBase.Domains.torusAverage`, `AnalysisBase.Domains.torusAverage_tendsto`, `AnalysisBase.Domains.young_periodic`, `AnalysisBase.Domains.young_periodic_L1` |
| **Torus Sobolev Space $W^{1,p}(\mathbb{T}^d)$** | `lean/AnalysisBase/Sobolev/Torus.lean` | `AnalysisBase.Sobolev.Torus.W1p`, `AnalysisBase.Sobolev.Torus.value`, `AnalysisBase.Sobolev.Torus.gradient`, `AnalysisBase.Sobolev.Torus.gradientField`, `AnalysisBase.Sobolev.Torus.gradientLp`, `AnalysisBase.Sobolev.Torus.ofWeakGradient`, `AnalysisBase.Sobolev.Torus.ofSmooth`, `AnalysisBase.Sobolev.Torus.integral_gradient_eq_zero`, `AnalysisBase.Sobolev.Torus.reflexive`, `AnalysisBase.Sobolev.Torus.separableSpace_dual`, `AnalysisBase.Sobolev.Torus.exists_subseq_weakly_tendsto`, `AnalysisBase.Sobolev.Torus.hasWeakDeriv_of_weak_limit` |
| **Smooth Density in $W^{1,p}(\mathbb{T}^d)$** | `lean/AnalysisBase/Sobolev/TorusDensity.lean` | `AnalysisBase.Sobolev.TorusDensity.denseRange_ofSmooth`, `AnalysisBase.Sobolev.TorusDensity.exists_smooth_norm_sub_lt` |
| **Poincaré–Wirtinger on $\mathbb{T}^d$** | `lean/AnalysisBase/Sobolev/TorusPoincare.lean` | `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare_power`, `AnalysisBase.Sobolev.TorusPoincare.smooth_poincare`, `AnalysisBase.Sobolev.TorusPoincare.mean`, `AnalysisBase.Sobolev.TorusPoincare.centeredValue`, `AnalysisBase.Sobolev.TorusPoincare.poincare`, `AnalysisBase.Sobolev.TorusPoincare.poincare_gradientLp`, `AnalysisBase.Sobolev.TorusPoincare.poincare_eLpNorm` |
| **Sobolev Lattice & Smooth Chain Rule** | `lean/AnalysisBase/Sobolev/TorusLattice.lean` | `AnalysisBase.Sobolev.TorusLattice.hasWeakDeriv_comp_smooth`, `AnalysisBase.Sobolev.TorusLattice.compSmooth`, `AnalysisBase.Sobolev.TorusLattice.posPart`, `AnalysisBase.Sobolev.TorusLattice.abs`, `AnalysisBase.Sobolev.TorusLattice.inf`, `AnalysisBase.Sobolev.TorusLattice.gradient_eq_zero_ae_on_zero` |
| **Monotone Operators, Stampacchia & Browder–Minty** | `lean/AnalysisBase/Spec/Monotone/Basic.lean`, `lean/AnalysisBase/Monotone/Stampacchia.lean`, `lean/AnalysisBase/Monotone/VariationalInequality.lean` (plus `BrowderMinty.lean` on `work/MONOTONE-BROWDER-MINTY`) | `AnalysisBase.Monotone.IsMonotoneOn`, `AnalysisBase.Monotone.IsStronglyMonotoneOn`, `AnalysisBase.Monotone.IsHemicontinuousOn`, `AnalysisBase.Monotone.IsCoerciveOn`, `AnalysisBase.Monotone.stampacchia`, `AnalysisBase.Monotone.minty_lemma`, `AnalysisBase.Monotone.exists_weak_vi`, `AnalysisBase.Monotone.exists_strong_vi`, `AnalysisBase.Monotone.browder_minty_surjective`, `AnalysisBase.Monotone.strictly_monotone_injective`, `AnalysisBase.Monotone.strongly_monotone_inverse_lipschitz` |
| **$L^p$ Theory & Compactness** | `lean/AnalysisBase/Lp/` | `Holder.lean`, `Young.lean`, `MinkowskiIntegral.lean`, `Lyapunov.lean`, `Duality.lean`, `DualitySigmaFinite.lean`, `Clarkson.lean`, `ClarksonSecond.lean`, `Reflexive.lean`, `KolmogorovRiesz.lean`, `Nemytskii.lean`, `Tails.lean` |
| **First-Order Stationary Paper (`FGU`)** | `lean/Papers/FerreiraGomesUcer2025/` | `Spec/Periodic.lean` (`UnitCube`, `IsPeriodic`, `SmoothPeriodic`, `HasWeakDerivPer`, `MemSobolevPer`), `Spec/Hamiltonian.lean` (`HypothesisMonotone`, `HypothesisSimplePowerGrowth`, `HypothesisCongestionGrowth`, `HypothesisWeakGrowth`), `Spec/Solutions.lean` (`IsStrongSolutionHJB`, `IsStrongSolutionTransport`, `IsStrongSolution`, `IsWeakSolution`), `PilotPort.lean`, `PilotReprove.lean` |

*(Note: Sibling tasks on `work/TORUS-FOURIER-SOBOLEV`, `work/TORUS-DIFFERENCE-QUOTIENTS`, `work/TORUS-SOBOLEV-PRODUCTS`, and `work/TORUS-LIPSCHITZ-CHAIN-RULE` have also built $H^1(\mathbb{T}^d)$ Fourier characterization / Plancherel identity, difference-quotient $W^{1,p}$ characterization, Sobolev product and $1/u$ rules, and Rademacher/Lipschitz chain rules.)*

### 2.3 Read-Only Sibling Repositories

| Sibling Repo & File | Exact Declaration Names | Relevance to `GPV` Stationary Existence |
|---|---|---|
| `WeakStrongUniqueness/WeakStrongMFG/IntegrationByParts.lean` | `periodicLaplacian`, `integral_partialDeriv_mul`, `integral_mul_laplacian_eq_neg_inner`, `periodicIntegral_periodicLaplacian_eq_zero`, `periodicIntegral_mul_divergence_add_inner_eq_zero`, `integral_laplacian_mul_comm`, `periodicIntegral_mul_laplacian_antisymm` | Classical periodic Laplacian $\Delta g$, divergence $\operatorname{div} X$, Green's first and second identities $\int f \Delta g = -\int Df \cdot Dg = \int (\Delta f) g$ on $\mathbb{T}^d$. |
| `WeakStrongUniqueness/WeakStrongMFG/Quadratic/Defs.lean` | `sqNorm`, `divPer`, `iterLaplacian`, `divPer_mul_gradient`, `periodicLaplacian_mul_eq_divPer_add`, `IsClassicalSolution_Rmfg` | Pointwise product rules for $\operatorname{div}(a \nabla v)$ and $\Delta(a \eta)$, iterated Laplacian $\Delta^k$. |
| `WeakStrongUniqueness/WeakStrongMFG/Quadratic/Estimates.lean` | `log_le_sub_one`, `sub_one_le_mul_log`, `neg_one_le_mul_log`, `entropy_pointwise`, `entropy_periodicIntegral_self`, `entropy_periodicIntegral_log`, `entropy_periodicIntegral`, `first_order_identity`, `first_order_estimates`, `pderiv_comm`, `pderiv_periodicLaplacian`, `pderiv_iterLaplacian`, `pderiv2`, `sqNormHess`, `pderiv2_comm`, `pderiv2_mul`, `pderiv2_pderiv_comm`, `pderiv2_divPer`, `periodicIntegral_mul_pderiv2_self`, `second_order_identity_fp`, `second_order_identity_hjb`, `second_order_identity_sum`, `second_order_estimates` | **Directly supplies** the pointwise and integrated entropy inequalities (`GPV` Example 6.2 / Remark 6.5), the first-order multiplier identity and energy bound (`GPV` Proposition 6.3), Schwarz commutation of partials, double Leibniz rule, and the second-order Bochner–MFG identity and bound (`GPV` Proposition 6.9). |
| `WeakStrongUniqueness/WeakStrongMFG/Quadratic/ImprovedRegularity.lean` | `exists_forall_le_of_continuous_periodic`, `exists_bound_of_continuous_periodic`, `pderiv_sqrt_comp`, `sqNorm_grad_sqrt`, `cor1_core_bounds`, `poincare_two_lpNormPer`, `uniform_W12_bounds` | Attainment of extrema on $\mathbb{T}^d$, chain rule $|D(m^{1/2})|^2 = \frac{1}{4}|Dm|^2 / m$, and $W^{1,2}(\mathbb{T}^d)$ bounds from the first- and second-order estimates. |
| `WeakStrongUniqueness/WeakStrongMFG/Quadratic/SobolevEmbedding.lean` | `cut1`, `cutPer`, `exists_const_eLpNormPer_le`, `sobolev_embedding_per_of_two_lt`, `sobolev_embedding_per_two_star` | Periodic Sobolev embedding $W^{1,p}(\mathbb{T}^d) \hookrightarrow L^{p^*}(\mathbb{T}^d)$ ($1 \le p < d$) and $H^1(\mathbb{T}^d) \hookrightarrow L^{2d/(d-2)}(\mathbb{T}^d)$ ($d > 2$), deduced from Mathlib's $\mathbb{R}^d$ Sobolev inequality via a smooth cutoff on $[-1, 2]^d$ covered by $3^d$ period cells. |
| `WeakStrongUniqueness/WeakStrongMFG/Quadratic/Rellich.lean` | `rellichKondrachovPer` | Periodic Rellich–Kondrachov compact embedding $H^1(\mathbb{T}^d) \hookrightarrow \hookrightarrow L^2(\mathbb{T}^d)$ via Kolmogorov–Riesz translation equicontinuity. |
| `WeakStrongUniqueness/WeakStrongMFG/Quadratic/Compactness.lean` | `exists_weak_limit_of_sobolevNormPer_bounded`, `exists_weak_W12_limits_Rmfg` | Extraction of weakly convergent subsequences in $W^{1,2}(\mathbb{T}^d)$ for families of smooth periodic solutions. |
| `stationary MFG/StationaryMFG/Theorems/` | `SimplePower/Main.lean` (`existence_strong_solution`), `SingularCongestion/Main.lean` (`existence_strong_solution_congestion`), `InfimalConvolution/Main.lean` (`existence_weak_solution_general`) | Full formalization of the three main theorems of `FerreiraGomesUcer2025` (first-order stationary MFG via monotone operators and Yosida/infimal-convolution regularization). |

### 2.4 Gaps Not Yet in Mathlib, `lean/`, or Siblings

1. **Second-order necessary condition at an interior/periodic minimum (`GPV` Prop. 6.1, Lemma 7.2):** For $u \in C^2(\mathbb{R}^d)$, if $u$ attains a local minimum at $x_0$, then $\partial_i \partial_i u(x_0) \ge 0$ (and hence $\Delta u(x_0) \ge 0$). Mathlib has the first-order condition `IsLocalMin.hasFDerivAt_eq_zero` and the sufficient condition `isLocalMin_of_deriv_deriv_pos`, but not the 1D necessary condition `IsLocalMin.deriv_deriv_nonneg`. (A 30-line Taylor/mean-value proof along coordinate lines $t \mapsto u(x_0 + t e_i)$ fills this.)
2. **Integral Bernstein estimate on $\mathbb{T}^d$ (`GPV` Lemma 3.10, Theorem 3.11, Theorem 7.1):** Not in Mathlib or siblings. Needs only smooth periodic integration by parts, the Bochner identity for $v = |Du|^2$, the elementary trace inequality $|\Delta u|^2 \le d |D^2 u|^2$, and the periodic Sobolev embedding $H^1(\mathbb{T}^d) \hookrightarrow L^{2^*}(\mathbb{T}^d)$ (ported from `WeakStrongMFG/Quadratic/SobolevEmbedding.lean`).
3. **Stationary congestion $L^\infty$ lower bound on $m$ (`GPV` Proposition 7.3) and logarithmic coupling $H^1$ bounds on $|\ln m|^p$ (`GPV` Propositions 7.4 and 7.6):** Not in siblings (`WeakStrongMFG` proves $W^{1,2}$ bounds for $m^{1/2}$ and $u$, but stops before the Moser-type iteration on $|\ln m|^p$ because its weak-strong uniqueness theorem only needs $W^{1,2}$).
4. **Periodic elliptic regularity ($W^{2,q}$ Calderón–Zygmund vs. Hilbert $H^k$ Fourier regularity):**
   - `GPV` Propositions 11.1–11.2 state bootstrapping in $W^{k,q}(\mathbb{T}^d)$ for arbitrary $q > 1$, invoking $L^q$ Calderón–Zygmund theory for $-\Delta u = f \in L^q(\mathbb{T}^d)$ (`GPV` p. 95, L48: *"From standard regularity results for elliptic equations, it follows that $D^2 u \in L^q(\mathbb{T}^d)$"*). Mathlib and the siblings do **not** have $L^q$ Calderón–Zygmund singular integral theory for $q \ne 2$.
   - **Important simplification for formalization:** In Hilbert Sobolev spaces $H^k(\mathbb{T}^d) = W^{k,2}(\mathbb{T}^d)$ (which are the exact spaces $F^k = \dot{H}^k(\mathbb{T}^d) \times H^k(\mathbb{T}^d) \times \mathbb{R}$ used in the Continuation Theorem 11.4!), elliptic regularity for $(1 - \Delta)$ or $-\Delta$ on $\dot{H}^k(\mathbb{T}^d)$ is an **elementary Fourier multiplier identity** ($\sum_{|n|\neq 0} |n|^{2k} |\hat{u}_n|^2 = \sum_{|n|\neq 0} |n|^{2(k-2)} |\widehat{\Delta u}_n|^2$)! Furthermore, once $Du \in L^q(\mathbb{T}^d)$ for all $q < \infty$ (from Theorem 3.11, which uses only $L^2$ Sobolev embedding applied to $v^{(p+1)/2}$) and $\ln m \in L^q(\mathbb{T}^d)$ for all $q < \infty$ (from Proposition 7.6, which also uses only $H^1$ estimates), one has $-\Delta u \in L^2(\mathbb{T}^d)$ and Differentiated HJ/FP equations in $H^k(\mathbb{T}^d)$ via $H^2(\mathbb{T}^d)$ energy estimates (testing with $\Delta^k u$ and $\Delta^k m$, exactly as in `WeakStrongMFG/Quadratic/Estimates.lean`), completely avoiding $L^q$ ($q \ne 2$) Calderón–Zygmund singular integrals if desired!
5. **Higher-order Hilbert Sobolev spaces $H^k(\mathbb{T}^d)$ ($k > d/2 + 1$) and Banach algebra / Sobolev embedding $H^k(\mathbb{T}^d) \hookrightarrow C^1(\mathbb{T}^d)$:** Needed to state the continuation operator $E : [0, 1] \times F_+^k \to F^{k-2}$ as a $C^1$ map between Banach spaces and apply `ImplicitFunctionData`.
6. **Schauder Fixed-Point Theorem:** If the Chapter 10 non-local fixed-point route is also formalized, `AnalysisBase/FixedPoints` needs Brouwer and Schauder fixed-point theorems (not yet in Mathlib or `lean/`). The Chapter 11 continuation route uses `ImplicitFunctionData` (already in Mathlib) and Lax–Milgram / Riesz isomorphism (`IsCoercive.continuousLinearEquivOfBilin` and `ContinuousLinearEquiv.ofBijective`, both already in Mathlib), so **the continuation route needs no Brouwer or Schauder fixed-point theorem**.

---

## 3. Proposed Exact Lean 4 Statements for the First Useful Group (Group 1)

### 3.1 Choice of Setting and Scope

Following Section 14 of `plan.md`:
- We use the adopted hybrid torus model (`AnalysisBase.Domains.TorusModel` and `AnalysisBase.Domains.TorusWeakDerivative`), where smooth periodic functions are bundled in `SmoothPeriodic d`, partial derivatives are `partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1)` on `EuclideanSpace ℝ (Fin d)`, and integrals over the torus are written over the unit cell `euclideanCell d` (which coincides with `torusMeasure d` via `integral_lift`).
- **Group 1 (`MFG/StationaryExistence` and `MFG/Systems`)** comprises the classical stationary second-order MFG solution specification `IsClassicalStationaryMFGSolution` (1 proposed `Spec/` structure, explicitly flagged below for owner approval) and the 6 foundational stationary second-order a priori identities and bounds from `GPV` Chapter 6 and Section 7.2:
  1. `effectiveHamiltonian_le_of_upperBound` (`GPV` Proposition 6.1, p. 62, L09–L20),
  2. `stationary_first_order_energy_identity` (`GPV` Equation `(6.6)` / Proposition 6.3 Step 1, p. 62, L44–L61),
  3. `stationary_first_order_energy_bound` (`GPV` Proposition 6.3, p. 62, L44–L68),
  4. `abs_effectiveHamiltonian_le` (`GPV` Corollary 6.4, p. 62, L71–p. 63, L12),
  5. `stationary_second_order_hessian_identity` (`GPV` Proposition 6.9, p. 64, L102–p. 65, L43),
  6. `stationary_fokkerPlanck_grad_log_sq_le` (`GPV` Proposition 7.4 Step 1, p. 75, L55–L70).
- Why this group first:
  - It requires **zero unbuilt PDE black boxes**: its proofs need only `periodic_cell_integration_by_parts` (already on `main`), `second_derivative_symmetric` (in Mathlib), and the 1D second-derivative test at a minimum.
  - Five of the six proofs are direct ports/simplifications of `first_order_identity`, `first_order_estimates`, `second_order_identity_fp`, `second_order_identity_hjb`, and `second_order_identity_sum` from `WeakStrongUniqueness/WeakStrongMFG/Quadratic/Estimates.lean`.

### 3.2 Proposed `Spec/` Definition Flagged for Owner Approval

- **`MFG.StationaryExistence.IsClassicalStationaryMFGSolution`** (proposed for `lean/MFG/Spec/StationarySystem.lean` under chapter `MFG/Systems`): packages a classical smooth periodic solution $(u, m, \overline{H})$ of `GPV` equation `(6.1)` (p. 61) with potential $V : \text{SmoothPeriodic } d$ and coupling $F : \mathbb{R} \to \mathbb{R}$. All derivatives and integrals use `partialDeriv` and `euclideanCell d` from `AnalysisBase.Domains` directly, without introducing intermediate wrapper definitions for the Laplacian or divergence.

### 3.3 Compiled Scratch Verification (`StationaryExistencePlanCheck.lean`)

The following file was written to `~/.gemini/antigravity/brain/e54d4dac-5617-4dbf-a8b8-4f281f4ac2a4/scratch/StationaryExistencePlanCheck.lean` and compiled cleanly (`exit code 0`, warnings only for `sorry`) via `lake env lean` against the pinned Mathlib (`v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679`) and `AnalysisBase.Domains.TorusWeakDerivative`:

```lean
/-
Copyright (c) 2026 Diogo Gomes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diogo Gomes
-/
import Mathlib
import AnalysisBase.Domains.TorusWeakDerivative

open MeasureTheory Set
open AnalysisBase.Domains
open scoped ContDiff

namespace MFG.StationaryExistence

variable {d : ℕ}

/-- Classical smooth periodic solution of the stationary second-order mean-field game system
(GPV equation (6.1), p. 61) on the `d`-dimensional torus:
* `-Δu + ½|Du|² + V = F(m) + Hbar` pointwise on `ℝ^d`,
* `-Δm - div(m Du) = 0` pointwise on `ℝ^d`,
* `m > 0` everywhere, `∫_Q m = 1`, and `∫_Q u = 0`.

Flagged as a proposed `Spec/` definition in `MFG/Systems` (requires owner approval). -/
structure IsClassicalStationaryMFGSolution
    (V : SmoothPeriodic d) (F : ℝ → ℝ)
    (u m : SmoothPeriodic d) (Hbar : ℝ) : Prop where
  pos : ∀ x, 0 < m x
  mass_one : (∫ x in euclideanCell d, m x) = 1
  mean_zero : (∫ x in euclideanCell d, u x) = 0
  hjb : ∀ x,
    -(∑ i : Fin d, partialDeriv i (partialDeriv i u) x) +
      (1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) + V x =
      F (m x) + Hbar
  fp : ∀ x,
    -(∑ i : Fin d, partialDeriv i (partialDeriv i m) x) -
      (∑ i : Fin d, partialDeriv i (fun y => m y * partialDeriv i u y) x) = 0

/-- **GPV Proposition 6.1 (p. 62, L09–L20): Effective Hamiltonian upper bound.**
If `(u, m, Hbar)` is a classical stationary solution and `F` is nonnegative on `(0, ∞)`,
then `Hbar ≤ MV` for any uniform upper bound `MV` of `V`. -/
theorem effectiveHamiltonian_le_of_upperBound
    {V u m : SmoothPeriodic d} {F : ℝ → ℝ} {Hbar MV : ℝ}
    (hsol : IsClassicalStationaryMFGSolution V F u m Hbar)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hV_le : ∀ x, V x ≤ MV) :
    Hbar ≤ MV := by
  sorry

/-- **GPV Equation (6.6) / Proposition 6.3 Step 1 (p. 62, L44–L61): Stationary first-order
multiplier identity.**
Testing the Hamilton–Jacobi equation with `m - 1` and the Fokker–Planck equation with `-u`
and integrating by parts over the period cell yields the exact energy identity. -/
theorem stationary_first_order_energy_identity
    {V u m : SmoothPeriodic d} {F : ℝ → ℝ} {Hbar : ℝ}
    (hF_cont : ContinuousOn F (Ioi 0))
    (hsol : IsClassicalStationaryMFGSolution V F u m Hbar) :
    (∫ x in euclideanCell d,
      ((1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) +
        m x * F (m x))) =
    ∫ x in euclideanCell d, (V x * (m x - 1) + F (m x)) := by
  sorry

/-- **GPV Proposition 6.3 (p. 62, L44–L68): Stationary first-order energy bound.**
Under the GPV condition (6.4) (`∫_Q F(m) ≤ CF + ½ ∫_Q m F(m)`) and `|V| ≤ MV`, the weighted
Dirichlet energy and coupling energy are bounded purely in terms of `CF` and `MV`. -/
theorem stationary_first_order_energy_bound
    {V u m : SmoothPeriodic d} {F : ℝ → ℝ} {Hbar CF MV : ℝ}
    (hF_cont : ContinuousOn F (Ioi 0))
    (hsol : IsClassicalStationaryMFGSolution V F u m Hbar)
    (hV_bdd : ∀ x, |V x| ≤ MV)
    (hF_cond : (∫ x in euclideanCell d, F (m x)) ≤
      CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, m x * F (m x)) :
    (∫ x in euclideanCell d,
      ((1 / 2 : ℝ) * (∑ i : Fin d, (partialDeriv i u x) ^ 2) * (1 + m x) +
        (1 / 2 : ℝ) * (m x * F (m x)))) ≤
    CF + 2 * MV := by
  sorry

/-- **GPV Corollary 6.4 (p. 62, L71–p. 63, L12): Two-sided bound on the effective Hamiltonian.**
Integrating the Hamilton–Jacobi equation over the period cell and combining with Proposition 6.1
and Proposition 6.3 bounds `|Hbar|` in terms of `CF` and `MV`. -/
theorem abs_effectiveHamiltonian_le
    {V u m : SmoothPeriodic d} {F : ℝ → ℝ} {Hbar CF MV : ℝ}
    (hF_cont : ContinuousOn F (Ioi 0))
    (hsol : IsClassicalStationaryMFGSolution V F u m Hbar)
    (hF_nonneg : ∀ s > 0, 0 ≤ F s)
    (hV_bdd : ∀ x, |V x| ≤ MV)
    (hF_cond : (∫ x in euclideanCell d, F (m x)) ≤
      CF + (1 / 2 : ℝ) * ∫ x in euclideanCell d, m x * F (m x)) :
    |Hbar| ≤ 3 * CF + 5 * MV := by
  sorry

/-- **GPV Proposition 6.9 (p. 64, L102–p. 65, L43): Stationary second-order Hessian and
density-gradient identity.**
Differentiating the Hamilton–Jacobi equation twice in each coordinate, testing with `m`,
and combining with the Fokker–Planck equation tested against `∂ᵢ∂ᵢu` yields the exact
second-order Bochner–MFG identity. -/
theorem stationary_second_order_hessian_identity
    {V u m : SmoothPeriodic d} {F : ℝ → ℝ} {Hbar : ℝ}
    (hF_smooth : ContDiffOn ℝ ∞ F (Ioi 0))
    (hsol : IsClassicalStationaryMFGSolution V F u m Hbar) :
    (∫ x in euclideanCell d,
      (m x * (∑ i : Fin d, ∑ j : Fin d, (partialDeriv i (partialDeriv j u) x) ^ 2) +
        deriv F (m x) * (∑ i : Fin d, (partialDeriv i m x) ^ 2))) =
    -(∫ x in euclideanCell d,
      m x * (∑ i : Fin d, partialDeriv i (partialDeriv i V) x)) := by
  sorry

/-- **GPV Proposition 7.4 Step 1 (p. 75, L55–L70) / Proposition 4.5 stationary analogue:**
Testing the stationary Fokker–Planck equation `-Δm - div(m Du) = 0` with `1 / m` (or `ln m`)
and integrating by parts yields `∫_Q |Dm|² / m² ≤ ∫_Q |Du|²`. -/
theorem stationary_fokkerPlanck_grad_log_sq_le
    {V u m : SmoothPeriodic d} {F : ℝ → ℝ} {Hbar : ℝ}
    (hsol : IsClassicalStationaryMFGSolution V F u m Hbar) :
    (∫ x in euclideanCell d,
      (∑ i : Fin d, (partialDeriv i m x) ^ 2) / (m x) ^ 2) ≤
    ∫ x in euclideanCell d, (∑ i : Fin d, (partialDeriv i u x) ^ 2) := by
  sorry

end MFG.StationaryExistence
```

---

## 4. Deliverable Groups (Smallest Useful First)

Each group below contains 2 to 6 results and is assigned to its target chapter in `book/structure.toml`.

### Group 1: Classical Stationary System and Core First- and Second-Order Estimates (`MFG/Systems`, `MFG/StationaryExistence`)
- **Scope (6 results + 1 `Spec/` structure, compiled in Section 3):**
  1. `IsClassicalStationaryMFGSolution` (`MFG/Systems`, `Spec/`): classical solution predicate for `GPV` `(6.1)`.
  2. `effectiveHamiltonian_le_of_upperBound` (`MFG/StationaryExistence`): `GPV` Proposition 6.1 ($\overline{H} \le M_V$).
  3. `stationary_first_order_energy_identity` (`MFG/StationaryExistence`): `GPV` equation `(6.6)` / Proposition 6.3 Step 1.
  4. `stationary_first_order_energy_bound` (`MFG/StationaryExistence`): `GPV` Proposition 6.3 under `(6.4)`.
  5. `abs_effectiveHamiltonian_le` (`MFG/StationaryExistence`): `GPV` Corollary 6.4 ($|\overline{H}| \le 3 C_F + 5 M_V$).
  6. `stationary_second_order_hessian_identity` (`MFG/StationaryExistence`): `GPV` Proposition 6.9 Bochner–MFG identity.
  7. `stationary_fokkerPlanck_grad_log_sq_le` (`MFG/StationaryExistence`): `GPV` Proposition 7.4 Step 1 ($\int_Q |Dm|^2/m^2 \le \int_Q |Du|^2$).
- **Foundations needed:** `AnalysisBase.Domains.TorusModel` (`periodic_cell_integration_by_parts`), `AnalysisBase.Domains.TorusWeakDerivative` (`SmoothPeriodic`), Mathlib's `second_derivative_symmetric`. Ported from `WeakStrongUniqueness/WeakStrongMFG/Quadratic/Estimates.lean`.

### Group 2: Power and Logarithmic Coupling Instances of the First- and Second-Order Bounds (`MFG/StationaryExistence`)
- **Scope (5 results):**
  1. `power_coupling_satisfies_energy_condition`: `GPV` Example 6.2(1) (p. 62, L21–L27) — $F(s) = s^\alpha$ ($\alpha > 0$) satisfies $s^\alpha \le C_\alpha + \frac{1}{2} s^{\alpha + 1}$ on $(0, \infty)$ and hence `(6.4)`.
  2. `entropy_pointwise_and_integral_bounds`: `GPV` Example 6.2(2) (p. 62, L28–L43; ported from `WeakStrongMFG/Quadratic/Estimates.lean:45–165`) — $\ln s \le s - 1$, $s - 1 \le s \ln s$, $-1 \le s \ln s$, and $s \le C_\delta + \delta s \ln s$ for $s > 0$.
  3. `abs_effectiveHamiltonian_le_log`: `GPV` Remark 6.5 (p. 63, L13–L20) — two-sided bound on $|\overline{H}|$ and $\int_Q (|Du|^2(1+m) + m |\ln m|)\,dx \le C$ for $F(m) = \ln m$ using Jensen's inequality $\int_Q \ln m \le 0$.
  4. `stationary_log_h1_bound`: `GPV` Proposition 7.4 (p. 75, L48–L117) — $\|\ln m\|_{H^1(\mathbb{T}^d)} \le C$ by combining `stationary_fokkerPlanck_grad_log_sq_le`, `stationary_second_order_hessian_identity` ($\int_Q |Dm|^2/m \le C$), and `TorusPoincare.smooth_poincare`.
  5. `stationary_power_second_order_bound`: `GPV` Proposition 6.9 corollary for $F(m) = m^\alpha$ ($\alpha > 0$) — $\int_Q m |D^2 u|^2 + \frac{4\alpha}{(\alpha+1)^2} \int_Q |D(m^{(\alpha+1)/2})|^2 \le C$.
- **Foundations needed:** Group 1 + `AnalysisBase.Sobolev.TorusPoincare` (`smooth_poincare`).

### Group 3: Periodic Sobolev Embedding $W^{1,p}(\mathbb{T}^d) \hookrightarrow L^{p^*}(\mathbb{T}^d)$ and Rellich Compactness (`AnalysisBase/Sobolev`)
- **Scope (4 results):**
  1. `smooth_sobolev_embedding_torus`: `GPV` Chapter 3/4/7 prerequisite (ported from `WeakStrongUniqueness/WeakStrongMFG/Quadratic/SobolevEmbedding.lean:401` `exists_const_eLpNormPer_le`) — for $1 \le p < d$ and $p^* = dp/(d-p)$, $\|\varphi\|_{L^{p^*}(\mathbb{T}^d)} \le C_{d,p}\bigl(\|\varphi\|_{L^p(\mathbb{T}^d)} + \|D\varphi\|_{L^p(\mathbb{T}^d)}\bigr)$ for $\varphi \in \text{SmoothPeriodic } d$.
  2. `w1p_sobolev_embedding_torus`: density extension of (1) to `Torus.W1p d p` (`SobolevEmbedding.lean:617` `sobolev_embedding_per_of_two_lt` and `:722` `sobolev_embedding_per_two_star`).
  3. `gagliardo_nirenberg_poincare_torus`: `GPV` Proposition 4.10 (p. 38, L71–p. 39, L26) — $\|f\|_{L^{2^*}(\mathbb{T}^d)} \le C_r \bigl(\|Df\|_{L^2(\mathbb{T}^d)} + \|f\|_{L^r(\mathbb{T}^d)}\bigr)$ for $0 < r < 2$.
  4. `rellich_kondrachov_torus_w1p`: compact embedding $W^{1,p}(\mathbb{T}^d) \hookrightarrow \hookrightarrow L^p(\mathbb{T}^d)$ (extending `WeakStrongMFG/Quadratic/Rellich.lean:1074` `rellichKondrachovPer` via `AnalysisBase/Lp/KolmogorovRiesz.lean`).
- **Foundations needed:** Mathlib's `MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq` (`SobolevInequality.lean`), `AnalysisBase.Sobolev.TorusDensity`, `AnalysisBase.Lp.KolmogorovRiesz`.

### Group 4: Integral Bernstein Estimate for Stationary Hamilton–Jacobi Equations (`PDEBase/HamiltonJacobi`, `MFG/StationaryExistence`)
- **Scope (4 results):**
  1. `bernstein_auxiliary_laplacian_lower`: `GPV` Lemma 3.10 first inequality (p. 25, L30–L51) — for $v = |Du|^2$ and $p > 1$, $-\int_Q v^p \Delta v\,dx = \frac{4p}{(p+1)^2}\int_Q |D(v^{(p+1)/2})|^2\,dx \ge \frac{4pc}{(p+1)^2}\bigl(\|v\|_{L^{(p+1)d/(d-2)}(Q)}^{p+1} - C \|v\|_{L^{p+2}(Q)}^{p+1}\bigr)$ ($d > 2$).
  2. `bernstein_auxiliary_potential_grad`: `GPV` Lemma 3.10 second inequality (p. 25, L52–p. 26, L19) — $-2\int_Q DV \cdot Du \, v^p\,dx \le \frac{1}{2}\int_Q |D^2 u|^2 v^p\,dx + C_p \int_Q |V|^2 v^p\,dx$.
  3. `integral_bernstein_stationary_hj`: `GPV` Theorem 3.11 (p. 26, L20–p. 27, L116) — for a smooth periodic solution of $-\Delta u + \frac{1}{2}|Du|^2 + W(x) = \overline{H}$ and any $p > 1$, $\|Du\|_{L^{2d(p+1)/(d-2)}(\mathbb{T}^d)} \le C_p \bigl(1 + \|W\|_{L^{2d(p+1)/(d+2p)}(\mathbb{T}^d)} + |\overline{H}|\bigr)$.
  4. `stationary_power_mfg_gradient_lq_bound`: `GPV` Theorem 7.1 (p. 73, L32–L50) — for $F(m) = m^\alpha$ with $0 < \alpha \le \frac{1}{d-1}$, $\|Du\|_{L^q(\mathbb{T}^d)} \le C_q$ for all $q > 1$.
- **Foundations needed:** Group 1, Group 2, Group 3.

### Group 5: Logarithmic Higher Integrability and Stationary Congestion Lower Bound (`MFG/StationaryExistence`)
- **Scope (4 results):**
  1. `stationary_log_power_gradient_bound`: `GPV` Equation `(7.9)` in Proposition 7.6 (p. 76, L150–L160) — testing HJ with $m^r - 1$ ($r > 0$) and FP with $-u$ bounds $\int_Q m^r |Du|^2\,dx \le C_r$.
  2. `stationary_log_power_h1_bound`: `GPV` Proposition 7.6 (p. 75, L123–p. 76, L214) — $\||\ln m|^p\|_{H^1(\mathbb{T}^d)} \le C_p$ for all $1 \le p < \infty$, hence $\ln m \in L^q(\mathbb{T}^d)$ for all $1 \le q < \infty$.
  3. `stationary_congestion_linfty_and_mass`: `GPV` Lemma 7.2 (p. 73, L64–p. 74, L10) — for a smooth periodic solution of `(7.2)` ($0 < \alpha < 1$), $\|u\|_{L^\infty(\mathbb{T}^d)} \le \|V\|_{L^\infty(\mathbb{T}^d)}$, $m > 0$, and $\int_Q m\,dx = 1$.
  4. `stationary_congestion_inverse_density_linfty`: `GPV` Proposition 7.3 (p. 74, L13–p. 75, L30) — algebraic cancellation identity `(7.4)`–`(7.6)` and Moser iteration yielding $\|1/m\|_{L^\infty(\mathbb{T}^d)} \le C$.
- **Foundations needed:** Group 1, Group 2, Group 3.

### Group 6: Periodic Elliptic Regularity and Bootstrapping (`PDEBase/Elliptic`, `MFG/StationaryExistence`)
- **Scope (4 results):**
  1. `periodic_poisson_hilbert_regularity`: Fourier multiplier isomorphism $(1 - \Delta) : H^k(\mathbb{T}^d) \simeq H^{k-2}(\mathbb{T}^d)$ and $-\Delta : \dot{H}^k(\mathbb{T}^d) \simeq \dot{H}^{k-2}(\mathbb{T}^d)$ using the Fourier Sobolev infrastructure from `TORUS-FOURIER-SOBOLEV`.
  2. `morrey_embedding_torus`: Morrey embedding $W^{1,q}(\mathbb{T}^d) \hookrightarrow C^{0, 1-d/q}(\mathbb{T}^d)$ ($q > d$) and $H^k(\mathbb{T}^d) \hookrightarrow C^{m}(\mathbb{T}^d)$ ($k > d/2 + m$).
  3. `stationary_log_w1q_and_linfty_bootstrap`: `GPV` Proposition 11.1 (p. 95, L26–L69) — $\|\ln m\|_{W^{1,q}(\mathbb{T}^d)} \le C_q$ and $\|\ln m\|_{L^\infty(\mathbb{T}^d)} \le C$ (giving $0 < c_0 \le m(x) \le C_0$).
  4. `stationary_higher_sobolev_bootstrap`: `GPV` Proposition 11.2 (p. 96, L05–L23) — uniform a priori bounds $\|D^k u\|_{H^m(\mathbb{T}^d)} + \|D^k m\|_{H^m(\mathbb{T}^d)} \le C_{k,m}$ for all $k \ge 1$.
- **Foundations needed:** Group 3, Group 4, Group 5, plus `TORUS-FOURIER-SOBOLEV` and `TORUS-SOBOLEV-PRODUCTS`. *(Note: If the book's intermediate $W^{2,q}$ statement in Proposition 11.1 is formalized literally for $q \ne 2$, periodic $L^q$ Calderón–Zygmund theory in `PDEBase/Elliptic` is also required; if bootstrapped in the Hilbert scale $H^k(\mathbb{T}^d)$ using Proposition 7.6 + Theorem 3.11 + differentiated $L^2$ energy estimates, Fourier $H^k$ regularity suffices.)*

### Group 7: Linearized MFG Operator Isomorphism (`MFG/StationaryExistence`)
- **Scope (5 results):**
  1. `linearized_mfg_bilinear_coercivity_identity`: `GPV` Claim 11.5 / Equation `(11.11)` (p. 98, L85–L113) — for a solution $(u_\lambda, m_\lambda, H^\lambda)$ of `(11.5)` and $w = (\psi, f, h) \in F^1$, $B_\lambda[w, w] = \int_Q \bigl(m_\lambda |D\psi|^2 + g'(m_\lambda) f^2\bigr)\,dx$.
  2. `linearized_mfg_bilinear_bounded`: `GPV` Claim 11.6 (p. 98, L114–p. 99, L09) — $|B_\lambda[w_1, w_2]| \le C \|w_1\|_{F^1} \|w_2\|_{F^1}$.
  3. `linearized_mfg_operator_lower_bound`: `GPV` Claim 11.8 (p. 99, L20–L52) — $\|A w\|_{F^1} \ge c \|w\|_{F^1}$ (via `B_\lambda[w, w]` + cross-testing with $(f - \int f, 0, 0)$ and $(0, 1, 0)$), implying injectivity (`Claim 11.7`) and closed range (`Claim 11.9`) via Mathlib's `ContinuousLinearMap.antilipschitzConstant_of_injective_of_isClosed_range`.
  4. `linearized_mfg_adjoint_injective_and_f1_isomorphism`: `GPV` Claims 11.10–11.11 (p. 99, L58–L80) — $\ker A^* = \{0\}$ and $A : F^1 \simeqL[\mathbb{R}] F^1$ via `ContinuousLinearEquiv.ofBijective`.
  5. `linearized_mfg_fk_isomorphism`: `GPV` Claim 11.12 (p. 99, L81–p. 100, L13) — elliptic regularity lift showing $L_\lambda : F^k \simeqL[\mathbb{R}] F^{k-2}$ is a continuous linear equivalence for $k > d/2 + 1$.
- **Foundations needed:** Group 6, Mathlib's `InnerProductSpace.continuousLinearMapOfBilin` (`Dual.lean`) and `ContinuousLinearEquiv.ofBijective` (`Banach.lean`).

### Group 8: Continuation Existence Theorem and Classical Uniqueness (`MFG/StationaryExistence`, `MFG/Uniqueness`)
- **Scope (4 results):**
  1. `continuation_operator_smooth_and_zero_unique`: `GPV` Remark 11.3 (p. 97, L113–L124) — $E : [0, 1] \times F_+^k \to F^{k-2}$ is $C^1$ (strictly differentiable), and at $\lambda = 0$, $E(0, u, m, H) = 0 \iff (u, m, H) = (0, 1, -g(1))$.
  2. `continuation_set_closed`: `GPV` Theorem 11.4 Step 1 (p. 98, L05–L19) — $\Lambda \subset [0, 1]$ is closed by the $\lambda$-uniform $H^{k+1}$ and $\|1/m_\lambda\|_{L^\infty}$ bounds of Group 6 and Rellich–Kondrachov compactness.
  3. `continuation_set_open_and_stationary_existence`: `GPV` Theorem 11.4 Step 2 & Conclusion (p. 98, L20–p. 100, L13) — $\Lambda \subset [0, 1]$ is open by Mathlib's `ImplicitFunctionData` and Group 7 (`L_\lambda` isomorphism); since $[0, 1]$ is connected and $0 \in \Lambda$, $\Lambda = [0, 1]$, yielding a smooth positive solution $(u, m, \overline{H})$ at $\lambda = 1$.
  4. `stationary_mfg_classical_uniqueness`: Representative MFG target (`plan.md` Section 14, L1000–L1012; stationary analogue of `GPV` Theorem 1.3, p. 13, L13–L64) — under Lasry–Lions strict monotonicity of $F$ and convexity of $H$, any two classical solutions $(u_1, m_1, \overline{H}_1)$ and $(u_2, m_2, \overline{H}_2)$ satisfy $m_1 = m_2$ (and $u_1 = u_2$, $\overline{H}_1 = \overline{H}_2$ when $\int u_i = 0$).
- **Foundations needed:** Group 6, Group 7, Mathlib's `ImplicitFunctionData` (`Analysis/Calculus/Implicit.lean`) and `IsPreconnected.subset_clopen` (`Topology/Connected/Basic.lean`).

---

## 5. Imprecisions and Subtle Points in the Sources (Stated Neutrally for the Owner)

1. **`GPV` Theorem 3.11 (p. 26, L20–L35) — Dimension Restriction $d > 2$ and Dependence of $C_p$ on $\|V\|_{L^{\gamma_p}}$:**
   - The statement of Theorem 3.11 writes the exponents $\frac{2d(p+1)}{d-2}$ and $\gamma_p = \frac{2d(1+p)}{d+2p}$ without stating $d > 2$ in the theorem header (though L35 notes *"$\gamma_p$ is increasing when $d > 2$"*, and Lemma 3.10's proof on p. 25, L104 uses $2^* = \frac{2d}{d-2}$). In Lean, $d > 2$ must be an explicit hypothesis for the $2^*$ form, with $d = 1, 2$ handled by the arbitrary-$q$ Sobolev embedding $H^1(\mathbb{T}^d) \hookrightarrow L^q(\mathbb{T}^d)$.
   - In the proof of Theorem 3.11 on p. 27, L85–L115, Hölder's inequality gives
     $$\left(\int_{\mathbb{T}^d} v^{\frac{d(p+1)}{d-2}}\,dx\right)^{\frac{d-2}{d}} \le C_p \left(\int_{\mathbb{T}^d} v^{\frac{d(p+1)}{d-2}}\,dx\right)^{\frac{(d-2)p}{d(p+1)}} \left(\int_{\mathbb{T}^d} |V|^{2\beta_p}\,dx\right)^{\frac{1}{\beta_p}} + C_p,$$
     and L101–L115 divides by the $(p+1)$-st root to conclude `(3.23)`:
     $$\left(\int_{\mathbb{T}^d} v^{\frac{d(p+1)}{d-2}}\,dx\right)^{\frac{d-2}{d(p+1)}} \le C_p \|V\|_{L^{2\beta_p}}^2 + C_p \quad \text{and then} \quad \|Du\|_{L^{\frac{2d(p+1)}{d-2}}} \le C_p\bigl(1 + \|V\|_{L^{\gamma_p}}\bigr).$$
     Using weighted Young's inequality $X^{\frac{p}{p+1}} Y \le \varepsilon X + C_\varepsilon Y^{p+1}$ on $X = \|v\|_{L^{\frac{d(p+1)}{d-2}}}^{p+1}$ and $Y = \|V^2\|_{L^{\beta_p}}$ gives $X^{\frac{1}{p+1}} = \|Du\|_{L^{\frac{2d(p+1)}{d-2}}}^2 \le C_p(1 + \|V\|_{L^{2\beta_p}}^2)$, so $\|Du\|_{L^{\frac{2d(p+1)}{d-2}}} \le C_p(1 + \|V\|_{L^{2\beta_p}})$, where $2\beta_p = \frac{2d(p+1)}{d + 2p} = \gamma_p$. The final statement in Theorem 3.11 is therefore **correct** (linear in $\|V\|_{L^{\gamma_p}}$), whereas the intermediate display `(3.23)` on p. 26, L126–L140 and p. 27, L101–L115 has $\left(\int v^{\frac{d(p+1)}{d-2}}\right)^{\frac{d-2}{d(p+1)}} = \|Du\|_{L^{\frac{2d(p+1)}{d-2}}}^2$ on the left and $\|V\|_{L^{2\beta_p}}^2$ on the right.

2. **`GPV` Proposition 7.3 (p. 74, L13–p. 75, L30) — Sign of the Potential Term in `(7.3)` and `(7.6)`:**
   - Equation `(7.2)` (p. 73, L57) is $u - \Delta u + \frac{|Du|^2}{2 m^\alpha} + V(x) = 0$, so $\Delta u = u + \frac{|Du|^2}{2m^\alpha} + V(x)$.
   - On p. 74, L20, equation `(7.3)` writes $\frac{1}{r m^r}\Delta u = \frac{1}{r m^r} u + \frac{|Du|^2}{2 r m^{r+\alpha}} - \frac{1}{r m^r} V(x)$ (with a minus sign on $V(x)$ instead of $+V(x)$), and `(7.6)` carries $-\frac{1}{r m^r} V(x)$. Since Lemma 7.2 bounds $\|u\|_{L^\infty} \le \|V\|_{L^\infty}$ in terms of $|V|_{L^\infty}$ regardless of the sign of $V$, the resulting estimate on p. 74, L45 ($\int m^{-(r+1-\alpha)} \le C\int m^{-r} + \frac{r\delta}{2}\int m^{-(r+2)}|Dm|^2$) is unaffected.

3. **`GPV` Proposition 7.3 (p. 74, L55–p. 75, L30) — Missing Additive Constant $+1$ Before Taking $r$-th Roots in Moser Iteration:**
   - On p. 74, L45, the estimate has $\int_{\mathbb{T}^d} m^{-(r+1-\alpha)}\,dx \le C \int_{\mathbb{T}^d} m^{-r}\,dx + \frac{r\delta}{2} \int_{\mathbb{T}^d} m^{-(r+2)}|Dm|^2\,dx$, and on p. 74, L55, Sobolev's inequality is stated as $\left(\int (m^{-r/2})^{2^*}\right)^{2/2^*} \le C r^2 \int m^{-(r+2)}|Dm|^2$ without the $L^2$ norm term $+ C \int m^{-r}\,dx$ on the right-hand side (on $\mathbb{T}^d$, the function $m^{-r/2}$ is positive and does not have zero mean). Including the $\int m^{-r}\,dx$ term from Sobolev's inequality on $\mathbb{T}^d$ only adds $C r^2 \int m^{-r}\,dx$ to the right-hand side of `(7.4)`–`(7.6)`, which has the same lower order $m^{-r}$ as the term already present and leaves the Moser iteration and $\|1/m\|_{L^\infty} \le C$ conclusion completely valid.

4. **`GPV` Proposition 11.1 (p. 95, L52–L58) — Factor of $2$ in the PDE for $w = -2\ln m$:**
   - Since $-\Delta m - \operatorname{div}(m Du) = 0$ and $\frac{\Delta m}{m} = \Delta(\ln m) + |D\ln m|^2$, dividing the Fokker–Planck equation by $m$ gives $-\Delta(\ln m) - |D\ln m|^2 - \Delta u - D\ln m \cdot Du = 0$.
   - Setting $w = -2\ln m$ (so $Dw = -2 D\ln m$ and $\frac{1}{2}|Dw|^2 = 2|D\ln m|^2$), multiplying by $2$ yields
     $$-\Delta w + \frac{1}{2}|Dw|^2 - 2\Delta u - 2 D\ln m \cdot Du = 0,$$
     whereas `GPV` p. 95, L55 writes $-\Delta w + \frac{1}{2}|Dw|^2 + \Delta u - D\ln m \cdot Du = 0$ (missing the scalar factor $-2$ on $\Delta u + D\ln m \cdot Du$). Because $\Delta u \in L^q$ and $Du \in L^\infty$, this constant factor does not affect the application of Theorem 3.11 or the conclusion $\|\ln m\|_{W^{1,q}(\mathbb{T}^d)} \le C_q$.

5. **`GPV` Claim 11.5 (p. 98, L85–L113) — Missing Factor of $\lambda$ in $B_\lambda[w, w]$ and the $\lambda = 0$ Degeneracy:**
   - In equation `(11.8)` (p. 98, L29–L36), the linearized operators are $L_\lambda^1(\psi, f, h) = -\Delta\psi + \lambda Du_\lambda \cdot D\psi - g'(m_\lambda)f - h - (\text{mean})$ and $L_\lambda^2(\psi, f) = \Delta f + \lambda \operatorname{div}(m_\lambda D\psi + f Du_\lambda)$.
   - When computing $B_\lambda[w, w]$ in Claim 11.5 (p. 98, L95–L112), the term $-\int_{\mathbb{T}^d} L_\lambda^2(\psi, f)\psi\,dx$ contributes $\lambda \int_{\mathbb{T}^d} m_\lambda |D\psi|^2\,dx$, so for general $\lambda \in [0, 1]$,
     $$B_\lambda[w, w] = \int_{\mathbb{T}^d} \bigl(\lambda m_\lambda |D\psi|^2 + g'(m_\lambda) f^2\bigr)\,dx,$$
     whereas equation `(11.11)` on p. 98, L101 omits the factor $\lambda$ on $m_\lambda |D\psi|^2$.
   - Notice that at $\lambda = 0$, $B_0[w, w] = \int_{\mathbb{T}^d} g'(1) f^2\,dx$ does **not** control $\|D\psi\|_{L^2}^2$! However, at $\lambda = 0$ (or if the homotopy `(11.5)` keeps the principal coupling term $\operatorname{div}(m_\lambda Du_\lambda)$ unscaled by $\lambda$, or if openness at $\lambda = 0$ is proved directly from $L_0(\psi, f, h) = (-\Delta\psi - g'(1)f - h + \text{mean},\; \Delta f,\; \int f)$, which is trivially triangular and invertible since $\Delta : \dot{H}^k \to \dot{H}^{k-2}$ is an isomorphism!), $L_0$ is still an isomorphism:
     - Specifically, for $\lambda = 0$, $L_0^2(\psi, f) = \Delta f$ and $L_0^3(f) = \int f\,dx$ immediately invert to give $f \in H^k(\mathbb{T}^d)$, and then $L_0^1(\psi, f, h) = -\Delta\psi - g'(1)(f - \int f) - h$ inverts uniquely for $\psi \in \dot{H}^k(\mathbb{T}^d)$ and $h \in \mathbb{R}$.
     - Alternatively, if the homotopy `(11.5)` only scales $V(x)$ by $\lambda$ (i.e. $-\Delta u_\lambda + \frac{1}{2}|Du_\lambda|^2 + \lambda V(x) = g(m_\lambda) + H^\lambda$, $-\Delta m_\lambda - \operatorname{div}(m_\lambda Du_\lambda) = 0$), then $(u_0, m_0, H^0) = (0, 1, -g(1))$ is **still** the unique solution at $\lambda = 0$ (since $V = 0$ when $\lambda = 0$), and $B_\lambda[w, w] = \int_{\mathbb{T}^d} (m_\lambda |D\psi|^2 + g'(m_\lambda) f^2)\,dx$ holds **literally without any $\lambda$ factor** for all $\lambda \in [0, 1]$! This is a clean design choice to highlight for the owner before formalizing Group 7 and Group 8.
