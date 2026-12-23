# Code lattices and auxiliary forms

**Research draft — December 23, 2026.** Jason Gray. Staged companion to tensor orthogonalization entropy.

[PDF](papers/code-lattices-and-auxiliary-forms/Code-Lattices-and-Auxiliary-Forms.pdf) · [LaTeX](papers/code-lattices-and-auxiliary-forms/Code-Lattices-and-Auxiliary-Forms.tex) · [Proof map](papers/code-lattices-and-auxiliary-forms/PROOF-AUDIT.md) · [Mathematical review](papers/code-lattices-and-auxiliary-forms/REVIEW.md) · [Lean library](Lean/README.md)

The companion studies the index of orthogonal sublattices after adding helper axes or arbitrary auxiliary lattices. The staged edition includes the binary classification, the length-five character-code example (coordinate cost 125, ordinary optimum 8, helper optimum 5), and the all-moduli high-minimum criterion with its rational interval certificate.

**New Theorem 8.2:** a labelled binary code of known dimension $k$ and check rank $r=n-k$ can be recovered by adaptive yes/no marked-price queries with exact worst-case depth $kr+2$ when $k,r\ge2$, $n$ when $\min(k,r)=1$, and zero otherwise. The lower bound applies even to arbitrary binary questions. The paper proves the arbitrary-length algorithm; the finite checker independently reproduced the exact depths for all 32,501 labelled codes through length seven.

The proof map distinguishes Lean-checked arguments from written proofs and external interval certificates. The sharp adaptive recovery theorem is not fully formalized in Lean; the older marked recovery module is partial. The all-moduli formal theorem depends on scalar estimates established with exact rational interval checks. The staging package records a Lean 4.36 build and axiom audit; no fresh cold-fetch Lean replay was performed for this publication. Independent human review remains pending.

See the proof map for reproduction steps. The new adaptive checker can be run directly:

```sh
cd papers/code-lattices-and-auxiliary-forms
python3 checks/verify_marked_depth.py
```

This is a separate public research draft, preserving the previously published tensor entropy paper and its research drafts.
