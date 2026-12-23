# Changes in this edition

This edition revises Section 7 of the paper. No theorem is withdrawn. The lettered theorems and every numbered statement through 7.8 keep their numbers.

## New results

- **A smaller upper bound for the honeycomb entropy.** The upper bound on the entropy of $A_2$, in bits per dimension, is now $(3 + 2\log_2 3)/20 < 0.30850$. It was $(15 + 4\log_2 3)/64 < 0.33344$. The lower bound $(2 - \log_2 3)/4 > 0.10375$ is unchanged. The entropy itself is still unknown.
- **Proposition 7.9, the renewal bound.** For any lattice of finite index, a partial orthogonalization of a tensor power bounds the entropy, even when its blocks are not orthogonal inside. The blocks must be rescaled copies of lower tensor powers of the same lattice.
- **Theorem 7.10.** The third tensor power of $A_2$ contains a sublattice of index 72 made of two rescaled copies of $A_2$ and four axes, all mutually orthogonal. The proof also gives an explicit bound $2^{34}3^{12}$ for the index of the fifth power.
- **Theorem 7.11, a lower bound for the fourth power.** The index of the fourth tensor power of $A_2$ is at least $2^{16}$. The previous edition had only the upper bound $2^{15}3^4$, which stands. The proof is independent of the renewal bound.

## Corrections

- **An open question had its fraction upside down.** Remark 5.12 and Question 5 asked whether $\mathcal{I}_{\mathrm{reg}}(H_p)/\mathcal{I}(H_p)$ is unbounded. The same remark bounds that quotient by $\sqrt{13/25}$. The question is about the reciprocal, $\mathcal{I}(H_p)/\mathcal{I}_{\mathrm{reg}}(H_p)$, and now says so. No theorem used the old wording.

## Notation

- $\Lambda(c)$ is the lattice whose form, and hence Gram matrix, is multiplied by $c$. The older $c\Lambda$ multiplies the form by $c^2$ and keeps that meaning.

## Files

- New script `checks/verify_renewal.py`. The script `checks/verify.py` is unchanged.
- The abstract, Theorem D, Questions 1, 5, and 6, Appendix B, the proof table, the README, and the recorded output are updated to match.
