# Proof audit: Tensor Orthogonalization Entropy of Euclidean Lattices

Numbers refer to the compiled paper `Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.pdf`.

- **[L]** Checked in Lean 4.36.0 (not yet built in staging; tracked in `BACKLOG.md`).
- **[C]** Cited classical theorem from external literature.
- **[W]** Written in the paper only (exact Python certificate/search checks noted where applicable).

## Claims

| Claim | Status | Notes on fidelity |
| --- | --- | --- |
| Lemmas 2.1–2.6 (Determinant identity, finiteness, elementary laws, matching, volume floor, and parity floor) | [W] | Elementary linear algebra and lattice index arguments. |
| Proposition 3.1 (Existence and basic laws of $h_\otimes$) | [W] | Follows from Fekete's lemma ([Fekete23]) and Lemma 2.3. |
| Theorem 3.3 (Kitaoka's theorem in rank $\le 43$) | [C] | Cited from Kitaoka (*Arithmetic of Quadratic Forms*, 1993, Theorem 7.1.1). Used only for $\Lambda_{24}$ in Theorem 4.5 and for Corollary 6.3. |
| Lemma 3.4, Proposition 3.5, and Theorem 3.6 (Hermite–frame formula and additivity on $\mathcal{F}$) | [W] | Self-contained proof combining volume floor and tensor-multiplicativity. |
| Lemma 3.7 (Binary lattices are tensor-multiplicative) | [W] | Elementary quadratic identity, also cross-checked by `checks/verify.py`. |
| Lemma 4.1, Theorem 4.2, and Corollaries 4.3–4.4 (Lifting lemma, entropy equals Shannon rate, dual conservation, and rational spectrum) | [W] | Self-contained Construction-A and shortened extended-Hamming-code proofs. |
| Theorem 4.5 (Classical lattices: $\mathbb{Z}^n$, $D_n^*$, $D_{2k}$, $E_7$, $E_8$, and $\Lambda_{24}$) | [W] / [C] | Elementary for $\mathbb{Z}^n$, $D_n^*$, $D_{2k}$, $E_7$, and $E_8$; uses Kitaoka ([C]) and the standard minimal frame of $\Lambda_{24}$ ([ConwaySloane99]) for the Leech lattice. |
| Proposition 5.2, Lemmas 5.3 and 5.5, and Theorem 5.6 (Stabilization diamond, $A_n^*$ stabilization, parity floor, and bare catalytic annihilation) | [W] | Self-contained; $U_{n+1}$ identity also verified in `checks/verify.py` for $n \le 12$. |
| Theorem 5.7 (Stabilized catalytic positivity for all rational lattices) | [W] | Self-contained via orthogonal complement in $\mathbb{Z}^N$ and Lagrange's four-square theorem. |
| Theorem 5.9 (Immunity of frame lattices) | [W] | Follows from Lemma 2.5 and Lemma 3.4. |
| Theorem 5.10 (Rank-two non-catalysis) | [W] | Self-contained adjugate-matrix and trace argument. |
| Theorem 5.11 and Corollary 5.13 (Gaussian self-catalysis for $H_p$ and proof of Theorem B) | [W] | Self-contained; polynomial identities verified over a $7^5$ grid (exceeding degree in every variable) and exact $\mathcal{I}(H_p)$ computed for $p \le 15$ by `checks/verify.py`. |
| Theorems 6.1–6.2 (Diagonal peeling and rank-two zero-entropy rigidity) | [W] | Self-contained subset expansion and matching argument. |
| Corollary 6.3 (Half-dominant Gram matrices in rank $\le 43$) | [W] / [C] | Uses Theorem 6.1 and Kitaoka's theorem ([C]). |
| Proposition 7.1, Lemma 7.2, and Proposition 7.3 ($A_2^{\otimes m}$ minimal vectors, arithmetic constraints, and Eisenstein–Walsh isometry $\Phi_m$) | [W] | Self-contained; $\Phi_2, \Phi_3, \Phi_4$ and $Q^{\mathsf T}\operatorname{diag}(2,6)Q = 4A_2$ verified by `checks/verify.py`. |
| Theorem 7.4 ($\mathcal{I}(A_2) = 2$ and $\mathcal{I}(A_2^{\otimes 2}) = 8$) | [W] | Self-contained hand proof; witness $U_2$ and norm-6 clique bound verified by `checks/verify.py`. |
| Theorem 7.5 ($\mathcal{I}(A_2^{\otimes 3}) \ge 64$ by hand and $\mathcal{I}(A_2^{\otimes 3}) = 288$) | [W] | Hand proof for $\ge 64$; equality $288$ proved by witness $U_3$ plus exact Fincke–Pohst enumeration and symmetry-reduced backtracking search in `checks/verify.py`. |
| Theorem 7.6 and Corollary 7.7 ($\mathcal{I}(A_2^{\otimes 4}) \le 2^{15}\cdot 3^4$ and the window from complete frames) | [W] | Explicit 16-vector witness $U_4$ and endpoints verified by `checks/verify.py`. |
| Proposition 7.9 (Renewal bound for any lattice of finite index) | [W] | Self-contained induction from Lemma 2.3. No computation enters. |
| Theorem 7.10 ($A_2(6)\oplus A_2(9)\oplus\langle 18\rangle^4 \subseteq A_2^{\otimes 3}$ with index $72$, $h_\otimes^{(2)}(A_2) \le (3+2\log_2 3)/20 < 0.30850$, and $\mathcal{I}(A_2^{\otimes 5}) \le 2^{34}3^{12}$) | [W] | Proposition 7.9 applied to an integer certificate. The Gram matrix, the determinant, the assembled 32-vector frame, the recursion values through $m=12$, and the numerical comparisons are checked exactly by `checks/verify_renewal.py`. |
| Theorem 7.11 ($\mathcal{I}(A_2^{\otimes 4}) \ge 2^{16}$) | [W] | Self-contained hand proof, independent of Proposition 7.9. `checks/verify_renewal.py` separately enumerates all norm lists allowed by the norm gap and Lemma 7.2 and finds none below $2^{16}$. Attainment is open. |
