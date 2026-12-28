# Source excerpt (made up)

**Assumption A.** $H : \mathbb{T}^d \times \mathbb{R}^d \times (0,\infty) \to \mathbb{R}$ is measurable in $x$ and continuous in $(p,m)$, and for some $C > 0$, $\alpha > 1$ and $\beta > 0$,
$$\frac{|p|^\alpha}{C} - C(m^\beta + 1) \le H(x,p,m) \le C(|p|^\alpha + 1) - \frac{m^\beta}{C}.$$

**Assumption B.** $H$ is monotone: for all $x$, $(p_1,m_1)$ and $(p_2,m_2)$,
$$(H(x,p_2,m_2) - H(x,p_1,m_1))(m_1 - m_2) + (m_1 D_pH(x,p_1,m_1) - m_2 D_pH(x,p_2,m_2)) \cdot (p_1 - p_2) \ge 0.$$

**Theorem 3.1.** Under Assumptions A and B, and for every $V \in L^{\beta+1}(\mathbb{T}^d)$, the stationary system has a strong solution.
