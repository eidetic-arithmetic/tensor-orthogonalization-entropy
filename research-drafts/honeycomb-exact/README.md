# Exact fourth-power honeycomb index

**Research draft — December 23, 2026.** Computer-assisted proof, from Jason Gray's Eidetic Arithmetic research program.

[Read the report (PDF)](Honeycomb-Exact.pdf) · [Complete verification ZIP](Honeycomb-Exact-Verification.zip) · [Proof source and reproducibility instructions](exact/README.md)

The exact orthogonalization index is

$$
\mathcal I(A_2^{\otimes 4})=2^{13}3^5=1,990,656.
$$

The explicit frame and determinant certify the upper bound. The lower bound uses 3-adic layer types, short relations in finite dual groups, and binary rank restrictions. These reduce 31,217 candidate multisets to thirteen finite geometric exclusions. The entire verifier and separate arithmetic recount were replayed successfully on a clean cloud computer, including the 256 Gram entries, all exclusions, and exact signed determinant. This is a reproducible computer-assisted result, not a Lean formalization or human-refereed paper. The exact asymptotic honeycomb entropy remains open.

The earlier [honeycomb entropy draft](../honeycomb-bound/README.md) provides the renewal upper bound. The present result settles the finite fourth-power index without changing that limiting-rate bound.

To reproduce from this checkout, run:

```sh
cd exact
sha256sum -c SHA256SUMS
python3 -I verify.py --recount
```

The report, verification ZIP, and unpacked verification package are preserved exactly. The PDF inside the verification package is the companion typeset version built from its LaTeX source.
