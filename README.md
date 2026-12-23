# Tensor Orthogonalization Entropy of Euclidean Lattices

A self-contained paper introducing the *tensor orthogonalization entropy* $h_{\otimes}(\Lambda)$ of a Euclidean lattice—the asymptotic per-dimension cost of carving a rectangular (orthogonal) sublattice out of tensor powers $\Lambda^{\otimes m}$—and establishing exact Shannon-rate evaluations on frame and Construction-A lattices, a catalytic phase transition under orthogonal sums, rank-two zero-entropy rigidity via diagonal peeling, and exact indices for tensor powers of the honeycomb lattice $A_2$.

Jason Gray. Assisted by OpenAI Astra and Anthropic Claude.

[Read the paper (PDF)](papers/tensor-orthogonalization-entropy/Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.pdf) · [LaTeX source](papers/tensor-orthogonalization-entropy/Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex) · [Proof audit](papers/tensor-orthogonalization-entropy/PROOF-AUDIT.md) · [Verification script](papers/tensor-orthogonalization-entropy/checks/verify.py)

## Research drafts

- [Exact fourth-power honeycomb index](research-drafts/honeycomb-exact/README.md): the computer-assisted equality $\mathcal I(A_2^{\otimes4})=1,990,656$ with a complete reproducible certificate, independently replayed.
- [Code lattices and auxiliary forms](research-drafts/code-lattices-and-auxiliary-forms/README.md): staged companion on auxiliary lattices and exact adaptive binary-code recovery, with selected Lean proofs and finite checks.

- [Honeycomb entropy bound — research draft (23 December 2026)](research-drafts/honeycomb-bound/README.md). The revised Section 7 obtains the stricter upper bound $(3+2\log_2 3)/20<0.30850$ bits per dimension, an explicit index-72 partial frame and fifth-power witness, and a fourth-power lower bound of $2^{16}$. This draft supplies written proofs and exact Python checks; it is not fully formalized in Lean. The original published paper is unchanged.

## The results

Let $\Lambda$ be a positive-definite Euclidean lattice of rank $r \ge 1$, and let $\mathcal{I}(\Lambda)$ be the minimum index $[\Lambda : W]$ of a full-rank orthogonal sublattice $W \subseteq \Lambda$. By submultiplicativity under $\otimes$, the *tensor orthogonalization entropy*
$$h_{\otimes}(\Lambda) = \lim_{m \to \infty} \frac{\log \mathcal{I}(\Lambda^{\otimes m})}{m\, r^m} = \inf_{m \ge 1} \frac{\log \mathcal{I}(\Lambda^{\otimes m})}{m\, r^m}$$
exists whenever $\mathcal{I}(\Lambda) < \infty$. Write $h_{\otimes}^{(2)}(\Lambda)$ for base-$2$ logarithms (bits per dimension). For orthogonal sums, let $\mathcal{I}_{\mathrm{stab}}(\Lambda) = \inf_D \mathcal{I}(\Lambda \oplus D)$ over plain-axis lattices $D$, $\mathcal{I}_{\mathrm{reg}}(\Lambda) = \lim_k \mathcal{I}(\Lambda^{\oplus k})^{1/k}$, $\mathcal{I}_{\mathrm{cat}}(\Lambda) = \inf_Y \mathcal{I}(\Lambda \oplus Y)/\mathcal{I}(Y)$, and $\mathcal{I}_{\mathrm{stab,cat}}(\Lambda) = \inf_Y \mathcal{I}_{\mathrm{stab}}(\Lambda \oplus Y)/\mathcal{I}_{\mathrm{stab}}(Y)$.

- **Theorem A (Entropy equals code rate).** If $\Lambda$ is tensor-multiplicative and contains an orthogonal frame of minimal vectors, then $\mathcal{I}(\Lambda^{\otimes m}) = \mathcal{I}(\Lambda)^{m r^{m-1}}$ for all $m \ge 1$, $h_{\otimes}(\Lambda) = \frac{1}{2}\log\gamma(\Lambda)$ (half the log Hermite invariant), $h_{\otimes}$ is additive under $\otimes$ on this class, and $\mathcal{I}_{\mathrm{stab}} = \mathcal{I}_{\mathrm{reg}} = \mathcal{I}$. For the Construction-A lattice $\Lambda_C$ of a $p$-ary $[n,k,d]$ linear code with $d \ge p^2$, $h_{\otimes}(\Lambda_C) = \frac{k}{n}\log p$, and if $d(C^\perp) \ge p^2$ as well, then $h_{\otimes}(\Lambda_C) + h_{\otimes}(\Lambda_C^*) = \log p$. In bits per dimension: $h_{\otimes}^{(2)}(\Lambda_{24}) = 1$, $h_{\otimes}^{(2)}(E_8) = \frac{1}{2}$, $h_{\otimes}^{(2)}(E_7) = \frac{3}{7}$, $h_{\otimes}^{(2)}(D_{2k}) = \frac{k-1}{2k}$, $h_{\otimes}^{(2)}(D_n^*) = \frac{1}{n}$ ($n \ge 4$), and $h_{\otimes}^{(2)}(\mathbb{Z}^n) = 0$. Every nonnegative rational number occurs as $h_{\otimes}^{(2)}(\Lambda)$.
- **Theorem B (Catalytic phase transition).** For every nonzero lattice $\Lambda$ with $\mathcal{I}(\Lambda) < \infty$, $\mathcal{I}_{\mathrm{cat}}(\Lambda) = 0$. Once plain orthogonal axes are free, $\mathcal{I}_{\mathrm{stab,cat}}(\Lambda) > 0$ for every lattice $\Lambda$ with a rational Gram matrix up to scaling. Between these regimes $\mathcal{I}_{\mathrm{stab}}$ and $\mathcal{I}_{\mathrm{reg}}$ are incomparable: $\mathcal{I}_{\mathrm{stab}}(P_{2m}) \le 2m + 1 < 2^m \le \mathcal{I}_{\mathrm{reg}}(P_{2m})$ for $m \ge 3$ ($P_n = \sqrt{n+1}\,A_n^*$), whereas the binary family $H_p$ ($p \ge 1$, $S_p = 4p^2 + 4p + 5$) satisfies $\mathcal{I}_{\mathrm{reg}}(H_p) \le \sqrt{S_p} < \sqrt{2S_p - 1} \le \mathcal{I}(H_p) = \mathcal{I}_{\mathrm{stab}}(H_p) = \inf_Y \mathcal{I}(H_p \oplus Y)$.
- **Theorem C (Rank-two zero-entropy rigidity).** For every binary lattice with reduced basis angle $\theta \in [\pi/3, \pi/2]$ and $\mathcal{I}(\Lambda) < \infty$, $h_{\otimes}(\Lambda) \ge \frac{1}{4}\log(1/\sin^2\theta)$, so $h_{\otimes}(\Lambda) = 0$ if and only if $\Lambda$ is rectangular. The same *diagonal-peeling* argument yields $h_{\otimes}(G) \ge \frac{1}{2r}\log(\prod_i G_{ii}/\det G) > 0$ for every non-diagonal rational Gram matrix of rank $r \le 43$ with $\sum_{j \ne i} |G_{ij}| \le \frac{1}{2}\min_k G_{kk}$.
- **Theorem D (The honeycomb lattice $A_2$).** No two minimal vectors of $A_2^{\otimes m}$ are orthogonal for any $m \ge 1$. Moreover, $\mathcal{I}(A_2) = 2$, $\mathcal{I}(A_2^{\otimes 2}) = 8$, $\mathcal{I}(A_2^{\otimes 3}) = 288$ (with a hand proof of $\ge 64$ and an exhaustive exact search ruling out all indices $< 288$), and $\mathcal{I}(A_2^{\otimes 4}) \le 2^{15} \cdot 3^4$. Hence $0.10375 < \frac{2 - \log_2 3}{4} \le h_{\otimes}^{(2)}(A_2) \le \frac{15 + 4\log_2 3}{64} < 0.33344$.

The only external theorems invoked without proof are Kitaoka's theorem on minima of tensor products in rank $\le 43$ (used for $\Lambda_{24}$ in Theorem 4.5 and for Corollary 6.3) and, in a remark only, the Cohn–Kumar optimality of the Leech lattice.

## Formalization and verification status

All explicit certificates, polynomial identities, Eisenstein–Walsh isometries, and the exhaustive search proving $\mathcal{I}(A_2^{\otimes 3}) = 288$ are checked by the standard-library exact-arithmetic script [checks/verify.py](papers/tensor-orthogonalization-entropy/checks/verify.py) (recorded output in [verification.txt](papers/tensor-orthogonalization-entropy/verification.txt)). A Lean 4.36.0 formalization of the full paper is forthcoming. See [PROOF-AUDIT.md](papers/tensor-orthogonalization-entropy/PROOF-AUDIT.md) for the claim-by-claim status.

| Paper result | Status |
| --- | --- |
| Theorem A / Theorems 3.6, 4.2, and 4.5 (Hermite–frame formula, Construction A, and classical lattices) | Paper (`[W]`); Kitaoka rank $\le 43$ (`[C]`) for $\Lambda_{24}$ |
| Theorem B / Theorems 5.6, 5.7, 5.10, and 5.11 (Catalytic annihilation, positivity, and $P_{2m}$ / $H_p$ separations) | Paper (`[W]`) + exact Python certificate check |
| Theorem C / Theorems 6.1, 6.2, and Corollary 6.3 (Diagonal peeling and rank-two rigidity) | Paper (`[W]`); Kitaoka rank $\le 43$ (`[C]`) for Corollary 6.3 |
| Theorem D / Theorems 7.4, 7.5, and 7.6 ($A_2^{\otimes m}$ indices and honeycomb window) | Paper (`[W]`) + exact Python verification and exhaustive search for $\mathcal{I}(A_2^{\otimes 3}) = 288$ |

## Build and verify

```sh
cd papers/tensor-orthogonalization-entropy
python3 checks/verify.py
pdflatex -interaction=nonstopmode -halt-on-error Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex
pdflatex -interaction=nonstopmode -halt-on-error Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex
pdflatex -interaction=nonstopmode -halt-on-error Tensor-Orthogonalization-Entropy-of-Euclidean-Lattices.tex
```

## License

Code and any future Lean formalization are distributed under the [MIT License](LICENSE). The manuscript (PDF and LaTeX source) is distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

Part of the Eidetic Arithmetic release program.
