# Code lattices and auxiliary forms

This library accompanies the [single-copy paper](../papers/code-lattices-and-auxiliary-forms/Code-Lattices-and-Auxiliary-Forms.pdf). The [proof map](../papers/code-lattices-and-auxiliary-forms/PROOF-AUDIT.md) records exactly which claims use the declarations. The tensor-power paper has separate proof obligations.

## Reproduce the audit

Use Lean 4.36.0 with the Mathlib revision in the manifest. In a standalone checkout, run the following from this directory.

```sh
lake exe cache get
python3 verify.py
```

The script runs the Lake build, evaluates every entry in [Audit.lean](Audit.lean), compares the output with [AXIOM-AUDIT.txt](AXIOM-AUDIT.txt), and rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`. It accepts Lake options for workspaces that already supply the pinned packages.

## What to read

- [Construction](CodeLattices/Construction.lean) defines the inverse image of an additive code in the integer lattice, computes the index of the coordinate frame, and transfers the minimum-length hypothesis.
- [Dual](CodeLattices/Dual.lean) proves the divisibility test, annihilator size, and double annihilator for all positive moduli by summing a character in two orders.
- [Distance](CodeLattices/Distance.lean) combines the complementary entropy inequality and reduction at three. The theorem starts from normalized projection data including the two minor inequalities. It proves that each active column is pure with squared length four.
- [TwoSummands](CodeLattices/TwoSummands.lean) proves Theorem 10.1 from the lattice hypotheses. The compression proof uses three nonnegative quadratic forms.
- [Frames](CodeLattices/Frames.lean) checks the parity test in Theorem 7.1 and uniqueness of the metric in Proposition 12.4.
- [Cube](CodeLattices/Cube.lean) embeds binary strings in a finite quotient using the retained coordinates, the strict row bounds, and the reconstruction formula.
- [Price](CodeLattices/Price.lean) proves the log identity and local bound for finite basis distributions satisfying the stated minor and marginal hypotheses.
- [Reduction](CodeLattices/Reduction.lean) proves the rank bound by lifting an invertible minor and clearing denominators prime to the residue characteristic. Its matrix argument applies to arbitrary integral grouped numerators.
- [Marked](CodeLattices/Marked.lean) recovers the binary support family from positivity, proves the block test, and bounds the number of bits for systematic graphs.
- [Cut](CodeLattices/Cut.lean) treats a code as the kernel of a check map on a product. Its state is the image of the left check map on valid pairs. Rank-nullity gives the message count. The proof covers promised and unrestricted senders.
- [Trace](CodeLattices/Trace.lean) proves a weighted bound for integral Gram matrices. [Spectrum](CodeLattices/Spectrum.lean) uses the spectral theorem to deduce Lemma 9.1 directly from the matrix assumptions.
- [Character](CodeLattices/Character.lean) proves the correlation identity, orthogonality, and squared determinant of the completed character matrix over every finite field of odd characteristic.
- [Compression](CodeLattices/Compression.lean) proves the norm bound, its summed error consequence, and the common rank charge for tests with different multipliers.
- [Intervals](CodeLattices/Intervals.lean) proves the convexity inequality on a rounding cell, the congruence window, the two-tail rejection and tightening rules, and the high-position weight comparison.

The rational searches run in Python. No result of a Python run is imported as an axiom.

## From frames to bounds

[Minors](CodeLattices/Minors.lean) proves the determinant expansion, marginals, and Hadamard inequality. [Distribution](CodeLattices/Distribution.lean) works with an integral square frame matrix in primary and helper coordinates. Its metric fixes the primary axes and the remaining form is positive semidefinite. The normalized cost is the squared coordinate determinant divided by the benchmark to the primary dimension. Both price inequalities follow without a distribution hypothesis. [Splitting](CodeLattices/Splitting.lean) includes zero projections and proves the determinant bound and column splitting when no active column is short.

[Axis](CodeLattices/Axis.lean) and [Stabilization](CodeLattices/Stabilization.lean) give an alternative proof of the helper lower bound for the projected lattice in Section 11. The finite quotient records the classes of projected axes. Equality of two multiples makes their difference a frame combination, so its orthogonal coefficients are integers. Below index p, reduction modulo p forces an exceptional column with two levels. Three axes then coincide in the quotient. Two roots formed from those axes must have inner product one, but their integral expansions and squared lengths two preclude this. The theorem takes the centered coordinates, Parseval equations, norm bounds and quotient pairing law as inputs.

## Binary classification

The binary proof uses a different argument from Sections 3 and 4 of the paper. Start with [Classification.binaryBound](CodeLattices/Classification.lean). The checks require nonzero parity labels in an elementary abelian two-group. The primary set excludes the zero labels. The helper metric can be arbitrary on the complementary coordinates.

- [Binary](CodeLattices/Binary.lean) gives the complementary price estimates. A pair is retained below squared length 11/4. The intermediate range ends at 10/3.
- [Geometry](CodeLattices/Geometry.lean) proves Parseval, the small-helper orthogonality test and the parity obstruction to a full family of pairs in odd dimension. [Matching](CodeLattices/Matching.lean) bounds the intermediate mass class by class. Any intermediate pair can be added individually to the retained family in its class.
- [Triples](CodeLattices/Triples.lean) proves that each retained triple has a private coordinate. [Radical](CodeLattices/Radical.lean) uses this to prove full column rank modulo three. The Gram matrix loses exactly the triple diagonal entries, so the missing rank pays for all triples.
- [Edges](CodeLattices/Edges.lean) proves that the occupied edges form a maximum matching at equality, that each occurs twice and that other columns vanish there. [Minimizers](CodeLattices/Minimizers.lean) characterizes equality in both directions by the pure column pattern and unit squared helper determinant.

[Ordinary](CodeLattices/Ordinary.lean) proves the exponential lower bound for the quotient by the integral relations of the dual frame. It derives the single exceptional position, row inequalities, reconstruction and injection from the centered ordinary coordinates, orthogonality and Parseval row norms. The translation of this quotient to the original code index is a separate step.

## Subgroup indices and the character lattice

[Index](CodeLattices/Index.lean) turns the determinant bound into a relative subgroup index using Smith normal form in Mathlib. The group is the inverse image of the code on the primary coordinates with all helper coordinates unrestricted. [Moduli](CodeLattices/Moduli.lean) proves the bound and equality criterion for arbitrary moduli at full minimum and for binary codes at squared minimum three. The remaining one-step deficit for higher moduli requires a separate argument.

[CharacterMinimum](CodeLattices/CharacterMinimum.lean) proves that the code has cardinality p^((p+1)/2) and minimum Hamming distance (p+1)/2. The lattice minimum is p−1 in squared length. The proof of the lower bound counts ordered pairs separated by a nonconstant integer coefficient vector. A translated character attains the bound. The distance proof uses the root bound and the pigeonhole principle on a restriction to floor(p/2) positions.

[Paley.helperIndex](CodeLattices/Paley.lean) proves the unrestricted lower bound for the character code generated by the constant vector and translated characters. [Projected](CodeLattices/Projected.lean) constructs the projected data from the actual quotient by the frame. [Completion.attain](CodeLattices/Completion.lean) gives an orthogonal integer frame with one helper axis and relative index p. [Coordinates.ordinaryLower](CodeLattices/Coordinates.lean) proves the exponential ordinary lower bound directly for any nonsingular orthogonal integer matrix whose column lattice is contained in the code lattice. [DualIndex](CodeLattices/DualIndex.lean) uses the inclusion of the transposed coordinate lattice in the integral relations subgroup. Divisibility of their indices suffices.

[Tree](CodeLattices/Tree.lean) recursively constructs integral orthogonal contrasts on two disjoint blocks. Dyadic blocks use balanced splits. [Upper](CodeLattices/Upper.lean) inserts the constant and projected-axis columns and maps the block to the original code. The explicit excess factor in the upper bound is at most `(p-1)^(Nat.log 2 (p-1))`. For a power of two the index is exactly `2^(p-2)`.

### Arbitrary binary subgroups

[BinaryCode](CodeLattices/BinaryCode.lean) uses the quotient by the given binary subgroup as a check group. Its `lower`, `attain` and `equality` theorems share the same savings exponent. If s labels vanish and the maximum matching has M edges, every relative index Δ satisfies `|C| ≤ 2^(s+M) Δ`. An ordinary frame realizes equality. [Realization](CodeLattices/Realization.lean) recursively removes any available pair, then uses twice the remaining axes. [ZeroAxes](CodeLattices/ZeroAxes.lean) restores each zero label separately and uses the projected basis distribution to force a signed unit column. Together with Edges and Minimizers this gives the equality description. The ordinary witness has no helper. The lower bound permits any real helper form.

### One-step deficit for m ≥ 4

[Four.allAboveThree](CodeLattices/Four.lean) proves the lower bound and splitting equivalence conditional on four explicit scalar inequalities. The argument uses the coordinate tests of Construction A. [Rounding](CodeLattices/Rounding.lean) and [RowTests](CodeLattices/RowTests.lean) derive the cap, congruence and energies. [Vanishing](CodeLattices/Vanishing.lean) charges all zero tests to one rank bound. [Funding](CodeLattices/Funding.lean) pays the exceptional columns using complementary entropy. [OneStep](CodeLattices/OneStep.lean) combines these estimates. The last scalar test uses B = 49 with both caps relaxed to one, so it covers every m ≥ 7.

Run `python3 ../papers/code-lattices-and-auxiliary-forms/checks/independent.py --four` from this directory. The exact rational search visits 1093, 699, 636 and 904 boxes respectively. Lean does not yet certify this enumeration. The audit checks the dependencies of the conditional theorem, including no assertion that its hypotheses have been discharged.

### Modulus three and the combined statement

[Three.allModuli](CodeLattices/Three.lean) treats every additive subgroup modulo m ≥ 2 in the same frame and relative-index convention as Moduli. It assumes `Three.certificates` and `Four.certificates`. The two propositions quantify over finite families of real numbers in (0,1) with natural multiplicities. Their six cases are the only extra hypotheses beyond the frame, basis, inclusion, modulus and code minimum. For m = 2 use `Moduli.binaryOneStep` directly to avoid both hypotheses.

[High](CodeLattices/High.lean) rules out a signed pair of coordinate vectors using the minimum. On rows of short mass seven the scaled residual vectors are orthogonal with squared length eight. Expanding a sum of squares gives the one-eighth bound. [Nine](CodeLattices/Nine.lean) verifies the logarithmic constants and pays for the higher weight on those rows. [Three](CodeLattices/Three.lean) charges vanishing rows to a common rank, pays for the remaining short columns and proves the index comparison and its equality criterion.

The default independent run covers the two cases at nine, visiting 727 and 3739 boxes. Entries at x = 1/4 use the cell on the right. For either weight, x ≥ 5/6 costs at least 5(1-x)/6, using log(1/x) ≥ 2(1-x)/(1+x). For x below the small cutoff the weight is one. The exact Python checks and the written reduction supply the scalar estimates. Lean currently checks the rest of the coordinate argument conditional on these estimates. The audit alone cannot discharge them.

### Exact interval estimates

[Enclosures](CodeLattices/Enclosures.lean) proves the lower logarithm series used in the independent verifier, including any valid number of halvings. It bounds cost and energy across a rational cell, proves the small-tail refinement and bounds the cost and energy above 5/6. A cell uses one rounding integer per test. The endpoint energy formulas agree at a half-integer crossing. [Intervals](CodeLattices/Intervals.lean) gives the integer window and the tail exclusion rules. What remains is a Lean proof of the aggregation, exhaustive subdivision and exact branch checks connecting these lemmas to the six scalar cases.
