# Tensor Orthogonalization Entropy of Euclidean Lattices

**Later result:** The fourth-power index is determined in the separately published [exact-index research draft](../honeycomb-exact/README.md). The archived entropy-bound edition below is unchanged as a mathematical text; its earlier open-question statement reflects its own date.

**Research draft — December 23, 2026.** Revised honeycomb bound; the previously published edition remains unchanged. The new statements have written proofs and exact arithmetic checks, not a complete Lean formalization. External comparison is pending.

A self-contained paper introducing the *tensor orthogonalization entropy* $h_{\otimes}(\Lambda)$ of a Euclidean lattice—the asymptotic per-dimension cost of carving a rectangular (orthogonal) sublattice out of tensor powers $\Lambda^{\otimes m}$—and establishing exact Shannon-rate evaluations on frame and Construction-A lattices, a catalytic phase transition under orthogonal sums, rank-two zero-entropy rigidity via diagonal peeling, and exact indices for tensor powers of the honeycomb lattice $A_2$.

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/tensor-orthogonalization-entropy/Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.pdf) · [LaTeX source](papers/tensor-orthogonalization-entropy/Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex) · [Proof audit](papers/tensor-orthogonalization-entropy/PROOF-AUDIT.md) · Verification scripts: [verify.py](papers/tensor-orthogonalization-entropy/checks/verify.py), [verify_renewal.py](papers/tensor-orthogonalization-entropy/checks/verify_renewal.py)

## The results

Let $\Lambda$ be a positive-definite Euclidean lattice of rank $r \ge 1$, and let $\mathcal{I}(\Lambda)$ be the minimum index $[\Lambda : W]$ of a full-rank orthogonal sublattice $W \subseteq \Lambda$. By submultiplicativity under $\otimes$, the *tensor orthogonalization entropy*
$$h_{\otimes}(\Lambda) = \lim_{m \to \infty} \frac{\log \mathcal{I}(\Lambda^{\otimes m})}{m\, r^m} = \inf_{m \ge 1} \frac{\log \mathcal{I}(\Lambda^{\otimes m})}{m\, r^m}$$
exists whenever $\mathcal{I}(\Lambda) < \infty$. Write $h_{\otimes}^{(2)}(\Lambda)$ for base-$2$ logarithms (bits per dimension). For orthogonal sums, let $\mathcal{I}_{\mathrm{stab}}(\Lambda) = \inf_D \mathcal{I}(\Lambda \oplus D)$ over plain-axis lattices $D$, $\mathcal{I}_{\mathrm{reg}}(\Lambda) = \lim_k \mathcal{I}(\Lambda^{\oplus k})^{1/k}$, $\mathcal{I}_{\mathrm{cat}}(\Lambda) = \inf_Y \mathcal{I}(\Lambda \oplus Y)/\mathcal{I}(Y)$, and $\mathcal{I}_{\mathrm{stab,cat}}(\Lambda) = \inf_Y \mathcal{I}_{\mathrm{stab}}(\Lambda \oplus Y)/\mathcal{I}_{\mathrm{stab}}(Y)$.

- **Theorem A (Entropy equals code rate).** If $\Lambda$ is tensor-multiplicative and contains an orthogonal frame of minimal vectors, then $\mathcal{I}(\Lambda^{\otimes m}) = \mathcal{I}(\Lambda)^{m r^{m-1}}$ for all $m \ge 1$, $h_{\otimes}(\Lambda) = \frac{1}{2}\log\gamma(\Lambda)$ (half the log Hermite invariant), $h_{\otimes}$ is additive under $\otimes$ on this class, and $\mathcal{I}_{\mathrm{stab}} = \mathcal{I}_{\mathrm{reg}} = \mathcal{I}$. For the Construction-A lattice $\Lambda_C$ of a $p$-ary $[n,k,d]$ linear code with $d \ge p^2$, $h_{\otimes}(\Lambda_C) = \frac{k}{n}\log p$, and if $d(C^\perp) \ge p^2$ as well, then $h_{\otimes}(\Lambda_C) + h_{\otimes}(\Lambda_C^*) = \log p$. In bits per dimension: $h_{\otimes}^{(2)}(\Lambda_{24}) = 1$, $h_{\otimes}^{(2)}(E_8) = \frac{1}{2}$, $h_{\otimes}^{(2)}(E_7) = \frac{3}{7}$, $h_{\otimes}^{(2)}(D_{2k}) = \frac{k-1}{2k}$, $h_{\otimes}^{(2)}(D_n^*) = \frac{1}{n}$ ($n \ge 4$), and $h_{\otimes}^{(2)}(\mathbb{Z}^n) = 0$. Every nonnegative rational number occurs as $h_{\otimes}^{(2)}(\Lambda)$.
- **Theorem B (Catalytic phase transition).** For every nonzero lattice $\Lambda$ with $\mathcal{I}(\Lambda) < \infty$, $\mathcal{I}_{\mathrm{cat}}(\Lambda) = 0$. Once plain orthogonal axes are free, $\mathcal{I}_{\mathrm{stab,cat}}(\Lambda) > 0$ for every lattice $\Lambda$ with a rational Gram matrix up to scaling. Between these regimes $\mathcal{I}_{\mathrm{stab}}$ and $\mathcal{I}_{\mathrm{reg}}$ are incomparable: $\mathcal{I}_{\mathrm{stab}}(P_{2m}) \le 2m + 1 < 2^m \le \mathcal{I}_{\mathrm{reg}}(P_{2m})$ for $m \ge 3$ ($P_n = \sqrt{n+1}\,A_n^*$), whereas the binary family $H_p$ ($p \ge 1$, $S_p = 4p^2 + 4p + 5$) satisfies $\mathcal{I}_{\mathrm{reg}}(H_p) \le \sqrt{S_p} < \sqrt{2S_p - 1} \le \mathcal{I}(H_p) = \mathcal{I}_{\mathrm{stab}}(H_p) = \inf_Y \mathcal{I}(H_p \oplus Y)$.
- **Theorem C (Rank-two zero-entropy rigidity).** For every binary lattice with reduced basis angle $\theta \in [\pi/3, \pi/2]$ and $\mathcal{I}(\Lambda) < \infty$, $h_{\otimes}(\Lambda) \ge \frac{1}{4}\log(1/\sin^2\theta)$, so $h_{\otimes}(\Lambda) = 0$ if and only if $\Lambda$ is rectangular. The same *diagonal-peeling* argument yields $h_{\otimes}(G) \ge \frac{1}{2r}\log(\prod_i G_{ii}/\det G) > 0$ for every non-diagonal rational Gram matrix of rank $r \le 43$ with $\sum_{j \ne i} |G_{ij}| \le \frac{1}{2}\min_k G_{kk}$.
- **Theorem D (The honeycomb lattice $A_2$).** No two minimal vectors of $A_2^{\otimes m}$ are orthogonal for any $m \ge 1$. Moreover, $\mathcal{I}(A_2) = 2$, $\mathcal{I}(A_2^{\otimes 2}) = 8$, $\mathcal{I}(A_2^{\otimes 3}) = 288$ (with a hand proof of $\ge 64$ and an exhaustive exact search ruling out all indices $< 288$), and $2^{16} \le \mathcal{I}(A_2^{\otimes 4}) \le 2^{15} \cdot 3^4$ (the lower bound by hand). Moreover $A_2^{\otimes 3}$ contains two rescaled copies of $A_2$ and four orthogonal axes, all mutually orthogonal, with total index $72$. Reusing the two copies at every later level gives $0.10375 < \frac{2 - \log_2 3}{4} \le h_{\otimes}^{(2)}(A_2) \le \frac{3 + 2\log_2 3}{20} < 0.30850$. The exact entropy is open, and so is the exact value of $\mathcal{I}(A_2^{\otimes 4})$.
- **A reusable recurrence (Proposition 7.9).** If $\Lambda^{\otimes k}$ contains, with index $e$, an orthogonal sum of rescaled powers $\Lambda^{\otimes j_i}$ with $0 \le j_i < k$, then $h_{\otimes}(\Lambda) \le \log e / (k r^k - \sum_i j_i r^{j_i})$. Here $r$ is the rank of $\Lambda$ and $\mathcal{I}(\Lambda)$ is finite. The partial frame need not be orthogonal inside the blocks.

The only external theorems invoked without proof are Kitaoka's theorem on minima of tensor products in rank $\le 43$ (used for $\Lambda_{24}$ in Theorem 4.5 and for Corollary 6.3) and, in a remark only, the Cohn–Kumar optimality of the Leech lattice.

## Formalization and verification status

All explicit certificates, polynomial identities, Eisenstein–Walsh isometries, and the exhaustive search proving $\mathcal{I}(A_2^{\otimes 3}) = 288$ are checked by the standard-library exact-arithmetic script [checks/verify.py](papers/tensor-orthogonalization-entropy/checks/verify.py). A second script, [checks/verify_renewal.py](papers/tensor-orthogonalization-entropy/checks/verify_renewal.py), checks the index-72 sublattice, the explicit 32-vector frame of index $2^{34}3^{12}$ in $A_2^{\otimes 5}$, the numerical bounds, and the arithmetic behind $\mathcal{I}(A_2^{\otimes 4}) \ge 2^{16}$. Both outputs are recorded in [verification.txt](papers/tensor-orthogonalization-entropy/verification.txt). The recurrence and the norm gap are proved in the paper. A Lean 4.36.0 formalization of the full paper is forthcoming. See [PROOF-AUDIT.md](papers/tensor-orthogonalization-entropy/PROOF-AUDIT.md) for the claim-by-claim status.

| Paper result | Status |
| --- | --- |
| Theorem A / Theorems 3.6, 4.2, and 4.5 (Hermite–frame formula, Construction A, and classical lattices) | Paper (`[W]`); Kitaoka rank $\le 43$ (`[C]`) for $\Lambda_{24}$ |
| Theorem B / Theorems 5.6, 5.7, 5.10, and 5.11 (Catalytic annihilation, positivity, and $P_{2m}$ / $H_p$ separations) | Paper (`[W]`) + exact Python certificate check |
| Theorem C / Theorems 6.1, 6.2, and Corollary 6.3 (Diagonal peeling and rank-two rigidity) | Paper (`[W]`); Kitaoka rank $\le 43$ (`[C]`) for Corollary 6.3 |
| Theorem D / Theorems 7.4, 7.5, and 7.6 ($A_2^{\otimes m}$ indices) | Paper (`[W]`) + exact Python verification and exhaustive search for $\mathcal{I}(A_2^{\otimes 3}) = 288$ |
| Theorem D / Proposition 7.9 and Theorem 7.10 (renewal bound and $h_{\otimes}^{(2)}(A_2) < 0.30850$) | Paper (`[W]`) + exact Python check of the index-72 sublattice and the numerical bound |
| Theorem D / Theorem 7.11 ($\mathcal{I}(A_2^{\otimes 4}) \ge 2^{16}$) | Paper (`[W]`) + independent exhaustive check of the admissible norm lists |

## Build and verify

```sh
cd papers/tensor-orthogonalization-entropy
python3 checks/verify.py          # about a minute
python3 checks/verify_renewal.py  # about a second
pdflatex -interaction=nonstopmode -halt-on-error Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex
pdflatex -interaction=nonstopmode -halt-on-error Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex
pdflatex -interaction=nonstopmode -halt-on-error Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex
```

## License

Code is distributed under the [MIT License](LICENSE). Manuscripts (PDF and LaTeX source) are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
