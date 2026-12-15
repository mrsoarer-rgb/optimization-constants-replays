# Certified Degree-12 Lower Bound $K_2 \ge 7471/24671$ for the Bidisc Bohr Radius ($C_{59a}$)

**Author:** Reid Ryo Kawane (ORCID: `0009-0001-5616-7112`)  
**Result:** $K_2 \ge \dfrac{7471}{24671} = 0.3028251793603826\ldots$

This strictly improves the prior degree-12 lower bound $K_2 \ge 2101/6938 = 0.3028250216200634\ldots$ (`[Du2026-59a]`) by $+1.57740319 \times 10^{-7}$, closing $61.17\%$ of the remaining gap to the upper bound $0.30282527949098759\ldots$ (`[Feng2026g]`).

---

## 1. Self-Contained Proof Outline

### 1.1 Reduction from the Schur Class to the Carathéodory–Herglotz Class
Let $f(z_1, z_2) = \sum_{\alpha \in \mathbb{N}_0^2} c_\alpha z^\alpha$ be holomorphic on $\mathbb{D}^2$ with $|f| < 1$. Multiplying $f$ by a unimodular constant preserves $\|f_r\|_1 := \sum_\alpha |c_\alpha| r^{|\alpha|}$, so we may assume $f(0,0) = a \in [0, 1)$. Define
$$H(z_1, z_2) := \frac{1 - f(z_1, z_2)}{1 - a} = 1 + \sum_{\alpha \neq 0} h_\alpha z^\alpha.$$
Then $H$ is holomorphic on $\mathbb{D}^2$, $H(0,0) = 1$, $\operatorname{Re} H(z) = (1 - \operatorname{Re} f(z))/(1 - a) > 0$ on $\mathbb{D}^2$, and $c_\alpha = -(1 - a) h_\alpha$ for all $\alpha \neq 0$. Hence
$$\|f_r\|_1 = a + (1 - a) \sum_{\alpha \neq 0} |h_\alpha| r^{|\alpha|}.$$
Thus, to prove $K_2 \ge r$, it suffices to prove $\sum_{\alpha \neq 0} |h_\alpha| r^{|\alpha|} \le 1$ for every $H$ in the Carathéodory–Herglotz class $\mathcal{C}_2 := \{H \in \mathcal{O}(\mathbb{D}^2) : \operatorname{Re} H > 0,\ H(0,0) = 1\}$.

By rotating $(z_1, z_2) \mapsto (e^{i\phi_1} z_1, e^{i\phi_2} z_2)$ (which preserves $\mathcal{C}_2$ and every $|h_\alpha|$), we may assume without loss of generality that $h_{1,0} = |h_{1,0}| \ge 0$ and $h_{0,1} = |h_{0,1}| \ge 0$.

### 1.2 Agler–Herglotz Decomposition and Swap-Reduced Matrix-Cube Weak Duality
By Agler's decomposition theorem on the bidisc $\mathbb{D}^2$ (following `[AF2026]` and `[Kir2026]`), any $H \in \mathcal{C}_2$ admits positive semidefinite kernels $\Gamma_1, \Gamma_2 : \mathbb{D}^2 \times \mathbb{D}^2 \to \mathbb{C}$ such that
$$H(z) + \overline{H(w)} = (1 - z_1 \bar{w}_1)\Gamma_1(z, w) + (1 - z_2 \bar{w}_2)\Gamma_2(z, w) \qquad (z, w \in \mathbb{D}^2).$$
Fix total degree $K = 12$ and enumerate $I_K = \{(a, b) \in \mathbb{N}_0^2 : a + b \le K\}$ in canonical total-degree order ($N = (K+1)(K+2)/2 = 91$, with index $0 = (0,0)$, $1 = (1,0)$, $2 = (0,1)$, and $m \in \{3, \dots, 90\}$ indexing total degrees $2 \le a + b \le 12$). Comparing coefficients of $z^\alpha \bar{w}^\beta$ on $I_K \times I_K$ yields Hermitian positive semidefinite Gram matrices $G^{(1)}, G^{(2)} \in \mathbb{C}^{N \times N}$ satisfying
$$(G^{(1)} - S_1 G^{(1)} S_1^*) + (G^{(2)} - S_2 G^{(2)} S_2^*) = H_{\mathrm{mat}},$$
where $(S_1 u)_{(a,b)} = u_{(a-1,b)}$ (zero if $a = 0$), $(S_2 u)_{(a,b)} = u_{(a,b-1)}$ (zero if $b = 0$), and $(H_{\mathrm{mat}})_{0,0} = 2$, $(H_{\mathrm{mat}})_{p,0} = h_p$, $(H_{\mathrm{mat}})_{0,q} = \overline{h_q}$ for $p, q \ge 1$, and $0$ otherwise.

Define the adjoint difference operators $D_j(M) := S_j^* M S_j - M$ ($j = 1, 2$), so that $\langle -D_j(M), G \rangle_F = \langle M, G - S_j G S_j^* \rangle_F$ under $\langle A, B \rangle_F = \operatorname{Tr}(A^* B)$. Let $J$ be the coordinate-swap permutation matrix swapping $(a, b) \leftrightarrow (b, a)$ (`sw`); then $J = J^T = J^{-1}$ and $D_2(M) = J D_1(J M J) J$.

Our certificate provides a rational $B \in \mathbb{Q}$, a real symmetric swap-invariant matrix $Z_0 \in \mathbb{Q}^{N \times N}$ ($J Z_0 J = Z_0$) with boundary entries $Z_0[0,0] = -B/2$, $Z_0[0,1] = Z_0[1,0] = Z_0[0,2] = Z_0[2,0] = r/2$, and $Z_0[0,m] = Z_0[m,0] = 0$ for $m \ge 3$; real swap-equivariant matrices $Z_m \in \mathbb{Q}^{N \times N}$ ($J Z_m J = Z_{\mathrm{sw}(m)}$) for $m = 3, \dots, N-1$ with $Z_m[m,0] = \frac{1}{2} r^{\deg(m)}$ and all other row-$0$ / column-$0$ entries zero; and real symmetric matrices $P_m, Q_m \in \mathbb{Q}^{N \times N}$ for $m = 3, \dots, N-1$.

For any phases $e^{i\theta_m} \in \mathbb{T}$ with $e^{-i\theta_m} h_m = |h_m|$ ($m \ge 3$), expanding against $H_{\mathrm{mat}}$ gives
$$B - \sum_{1 \le |\alpha| \le K} |h_\alpha| r^{|\alpha|}
= \Big\langle -Z_0 - \sum_{m=3}^{N-1}(e^{i\theta_m} Z_m + e^{-i\theta_m} Z_m^T),\; H_{\mathrm{mat}} \Big\rangle_F
= \langle \mathcal{A}_1(\theta), G^{(1)} \rangle_F + \langle \mathcal{A}_2(\theta), G^{(2)} \rangle_F,$$
where
$$\mathcal{A}_j(\theta) := D_j(Z_0) + \sum_{m=3}^{N-1}\big(e^{i\theta_m} D_j(Z_m) + e^{-i\theta_m} D_j(Z_m)^T\big).$$
If every $2N \times 2N$ real symmetric matrix-cube block
$$C_m := \begin{pmatrix} P_m & D_1(Z_m) \\ D_1(Z_m)^T & Q_m \end{pmatrix} \succ 0 \qquad (m = 3, \dots, N-1),$$
then evaluating $\begin{pmatrix} u^* & e^{-i\phi} u^* \end{pmatrix} C_m \begin{pmatrix} u \\ e^{i\phi} u \end{pmatrix} \ge 0$ for arbitrary $u \in \mathbb{C}^N$ and any $\phi \in \mathbb{R}$ yields
$$e^{i\phi} D_1(Z_m) + e^{-i\phi} D_1(Z_m)^T \succeq -(P_m + Q_m).$$
Applying this with $\phi = \theta_m$ proves $\mathcal{A}_1(\theta) \succeq M_{\mathrm{main}} := D_1(Z_0) - \sum_{m=3}^{N-1}(P_m + Q_m)$. Using $J Z_0 J = Z_0$, $J Z_m J = Z_{\mathrm{sw}(m)}$, and the fact that $\mathrm{sw}$ permutes $\{3, \dots, N-1\}$, we likewise have
$$\mathcal{A}_2(\theta) = J \Big( D_1(Z_0) + \sum_{m'=3}^{N-1} \big(e^{i\theta_{\mathrm{sw}(m')}} D_1(Z_{m'}) + e^{-i\theta_{\mathrm{sw}(m')}} D_1(Z_{m'})^T\big) \Big) J \succeq J M_{\mathrm{main}} J.$$
Hence $M_{\mathrm{main}} \succ 0$ and $C_m \succ 0$ ($m = 3, \dots, N-1$) simultaneously certify $\mathcal{A}_1(\theta) \succ 0$ and $\mathcal{A}_2(\theta) \succ 0$ for all phases, proving $\sum_{1 \le |\alpha| \le K} |h_\alpha| r^{|\alpha|} \le B$.

### 1.3 Newman's Discrete-Parseval Tail Bound
For any $H \in \mathcal{C}_2$ and any $n \ge 1$, the slice $g_\theta(\zeta) := H(\zeta, e^{i\theta}\zeta)$ lies in $\mathcal{C}_1$, so its $n$-th Taylor coefficient $P(e^{i\theta}) = \sum_{j=0}^n h_{n-j,j} e^{ij\theta}$ obeys $|P(e^{i\theta})| \le 2$ by Carathéodory's inequality. Choosing $\phi \in \mathbb{R}$ so that $|h_{n,0} + e^{in\phi} h_{0,n}| = |h_{n,0}| + |h_{0,n}|$ and applying discrete Parseval over the $n$ points $\zeta_k = e^{i(\phi + 2\pi k/n)}$ ($k = 0, \dots, n-1$), followed by Cauchy–Schwarz on $n$ terms, gives
$$\|H_n\|_1 = (|h_{n,0}| + |h_{0,n}|) + \sum_{j=1}^{n-1} |h_{n-j,j}| \le \sqrt{n} \sqrt{\frac{1}{n}\sum_{k=0}^{n-1} |P(\zeta_k)|^2} \le 2\sqrt{n}.$$
Splitting at $N_{\mathrm{cut}} = 60$, bounding $\sqrt{n} \le s_n / 10^{12}$ with certified integers $s_n^2 \ge n \cdot 10^{24}$ for $13 \le n \le 60$, and using $\sqrt{n} \le n$ with $\sum_{n \ge M} 2 n r^n = 2 r^M (M - (M-1)r)/(1-r)^2$ for $n \ge M = 61$ yields an exact rational upper bound $T_{\mathrm{exact}}$ on $\sum_{n \ge 13} \|H_n\|_1 r^n$.

### 1.4 Zero-Float Exact Integer Congruence Certification of Positive Definiteness
Each rational matrix $M_{\mathrm{main}}$ and $C_m$ is scaled to an exact symmetric integer matrix $A \in \mathbb{Z}^{n \times n}$ via positive scaling and (for $C_m$) the exact positive diagonal congruence $E_m = \operatorname{diag}(1, \dots, q_r^{\deg(m)}\text{ at index }N, \dots, 1)$ clearing the sole rational entry $Z_m[m,0] = p_r^{\deg(m)}/(2 q_r^{\deg(m)})$. The certificate supplies an exact lower-triangular integer matrix $V \in \mathbb{Z}^{n \times n}$ with $V_{ii} > 0$ for all $i$. In 100% exact Python integer arithmetic (zero floats), the verifier checks $V_{ii} > 0$, computes $G = V A V^T$, and checks strict diagonal dominance $G_{ii} > \sum_{j \neq i} |G_{ij}|$ for every $i$. By elementary AM–GM ($2 \operatorname{Re}(\bar{y}_i y_j) \ge -(|y_i|^2 + |y_j|^2)$) and bijectivity of $V$, $G$ is Hermitian positive definite over $\mathbb{C}^n$, hence $A \succ 0$ strictly.

---

## 2. Verified Certificate Summary (JSON-Locked)

- **Degree / Size:** $K = 12$, $N = 91$, $1$ Main LMI ($91 \times 91$) and $88$ Matrix-Cube blocks ($182 \times 182$).
- **Certified Radius:** $r = 7471 / 24671 = 0.3028251793603826\ldots$
- **Dyadic Scale:** $S = 2^{42} = 4{,}398{,}046{,}511{,}104$.
- **Exact Truncation Bound:** $B = 4398037743839 / 4398046511104 = 0.999998006554733\ldots$
- **Exact Tail Bound ($N_{\mathrm{cut}} = 60$):** $T_{\mathrm{exact}} = 0.000001892850882\ldots$
- **Exact Certified Slack:** $1 - B - T_{\mathrm{exact}} = 0.000000100594384\ldots > 0$.
- **Main LMI Exact Congruence SPD:** PASS (`min diag-dom margin >= 0.9999999993`).
- **All 88/88 Cube Blocks Exact Congruence SPD:** PASS (`min diag-dom margin >= 0.9999980601`).
- **Pure-Stdlib Zero-Float Verification Time:** `3.55 s` (`verify_c59a_k12.py`).
- **Red Negative Controls:** `5/5` rejected (`r_bump_above_ceiling`, `flip_single_matrix_entry`, `drop_single_cube_block`, `tamper_V_diagonal_zero`, `inject_float_into_json`).

### File Digests (SHA-256)
- `k12_7471_24671_cert.json.gz`: `7f6c82bb953d0785fe70f20e92a9bba7a4d8c189c080d792f5b19a7bb6e2b060`
- `verify_c59a_k12.py`: `1bf2aaf82b22736a3ebe06a5ca1b707a584ad8a291274d9c27f7c04e21a86a19`
- `k12_7471_24671_verify_receipt.json`: `0f6e077fc9d25f7edbf6fd564e7870ed1e42e30a22834c379b589713063d28bc`
