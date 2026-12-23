# Code lattices and auxiliary forms

[Paper](Code-Lattices-and-Auxiliary-Forms.pdf) · [TeX](Code-Lattices-and-Auxiliary-Forms.tex) · [Expected output](verification.txt)

## Reading the evidence

All 30 statements have written arguments. The [Lean library](../../Lean/) checks the arguments identified below. A partial entry states what remains outside Lean. The [mathematical review](REVIEW.md) gives an independent reading and a second rational interval proof. The table links to the TeX and distinguishes proof inputs from finite examples. The binary classification can be read through Sections 2–4. The character construction uses the volume estimate of Section 2. The high-minimum argument uses the interval tests of Section 14.

- [Finite checks](checks/verify_code_lattices.py) certify rational inequalities in Section 3 and the six cutoffs following (11). They also enumerate ordinary frames through binary length six and test the character construction through prime 101. The inverse tests use the index formula. These examples cannot establish the arbitrary-rank statements.
- [Simultaneous rounding](checks/verify_simultaneous.py) supplies proof inputs. For Lemma 14.1 the run at 121 covers the large-parameter bound. Lemma 14.3 uses 105 integers from 16 through 120 and two cases at 9. The two cases visit 692 and 2,133 boxes. The run at 121 visits 8,276. The written argument explains why these intervals suffice and how the bounds imply rigidity.

## Reproduce the results

From this directory, use Python 3.10 or later with assertions enabled and a TeX installation containing AMS, geometry, booktabs, and hyperref. The scripts use only the standard library.

```sh
set -e
python3 checks/verify_code_lattices.py > actual.txt
python3 checks/verify_simultaneous.py >> actual.txt
diff -u verification.txt actual.txt
for pass in 1 2 3; do
  pdflatex -halt-on-error -interaction=nonstopmode Code-Lattices-and-Auxiliary-Forms.tex
done
```

Run the independent enclosure separately and compare its traversal counts.

```sh
python3 checks/independent.py > independent-actual.txt
diff -u independent.txt independent-actual.txt
python3 checks/independent.py --four
```

For Lean, see the [build instructions](../../Lean/README.md) and [axiom report](../../Lean/AXIOM-AUDIT.txt). The following entries refer to written proofs unless they explicitly name a Lean module.

## Statement map

| Statement | Result | Evidence |
| --- | --- | --- |
| [1.1](Code-Lattices-and-Auxiliary-Forms.tex#L67) | Distance three | Written proof · Lean [Distance](../../Lean/CodeLattices/Distance.lean) proves rigidity from normalized projected-frame data. [Construction](../../Lean/CodeLattices/Construction.lean) proves the binary minimum. Distribution now supplies the probability inequalities. For binary checks the independent argument under 4.1 below proves the determinant estimate and equality criterion without assumed rank bounds. |
| [2.1](Code-Lattices-and-Auxiliary-Forms.tex#L96) | Local price inequality | Written proof · [Lean Price](../../Lean/CodeLattices/Price.lean) — [Minors](../../Lean/CodeLattices/Minors.lean) and [Distribution](../../Lean/CodeLattices/Distribution.lean) prove the local and complementary inequalities for integral frames with a real helper metric, including the minor bounds and marginals. [Index](../../Lean/CodeLattices/Index.lean) translates the determinant to the relative subgroup index. |
| [3.1](Code-Lattices-and-Auxiliary-Forms.tex#L150) | Payment on disjoint triples | Rational inequalities |
| [4.1](Code-Lattices-and-Auxiliary-Forms.tex#L250) | Classification | The written argument uses 3.1. An alternative Lean proof derives the determinant bound from parity labels in [Classification](../../Lean/CodeLattices/Classification.lean), saturated matching in [Edges](../../Lean/CodeLattices/Edges.lean), and the converse and helper determinant in [Minimizers](../../Lean/CodeLattices/Minimizers.lean). The primary set omits zero labels. [Index.binary](../../Lean/CodeLattices/Index.lean) proves the relative-index bound. [BinaryCode](../../Lean/CodeLattices/BinaryCode.lean) proves the bound, ordinary attainment and equality criterion for any binary subgroup using canonical quotient labels. [Realization](../../Lean/CodeLattices/Realization.lean) constructs the matching recursively. [ZeroAxes](../../Lean/CodeLattices/ZeroAxes.lean) shows that each free coordinate splits as a signed unit axis. The formula is expressed as code cardinality equal to index times two to the number of zero labels plus matched pairs. |
| [4.2](Code-Lattices-and-Auxiliary-Forms.tex#L347) | Duality and repetition | Written proof · Lean [Dual](../../Lean/CodeLattices/Dual.lean) proves the scaled divisibility test and the coordinate index product. Optimality uses 4.1. |
| [5.1](Code-Lattices-and-Auxiliary-Forms.tex#L382) | Rank left over | Written proof · [Lean Reduction](../../Lean/CodeLattices/Reduction.lean) — Rank bound for arbitrary grouped integral matrices, plus the full-column Gram rank identity. |
| [5.2](Code-Lattices-and-Auxiliary-Forms.tex#L402) | One below a square | Written proof · Lean [Distance](../../Lean/CodeLattices/Distance.lean) proves strict charges and equality for a three-way partition with the residual mass bound. General geometric setup remains written. |
| [6.1](Code-Lattices-and-Auxiliary-Forms.tex#L460) | A finite test | Written proof |
| [6.2](Code-Lattices-and-Auxiliary-Forms.tex#L486) | Two below the square | Written proof |
| [6.3](Code-Lattices-and-Auxiliary-Forms.tex#L518) | Odd primes without a family test | Written proof |
| [7.1](Code-Lattices-and-Auxiliary-Forms.tex#L598) | Common translations and possible translations | Written proof · Lean [Frames.parity](../../Lean/CodeLattices/Frames.lean) gives the integer image test. The classification and replacement argument remain written. |
| [8.1](Code-Lattices-and-Auxiliary-Forms.tex#L640) | Unmarked price fibres | Written proof |
| [8.2](Code-Lattices-and-Auxiliary-Forms.tex#L700) | A faithful experiment and its cost | Written proof · [Lean Marked](../../Lean/CodeLattices/Marked.lean) — Partial. Support recovery, tripling, and the weaker graph-count lower bound. Price identification, the sharp counting bound, and the adaptive algorithm have written proofs. |
| [8.3](Code-Lattices-and-Auxiliary-Forms.tex#L781) | Required information at a cut | Written proof · [Lean Cut](../../Lean/CodeLattices/Cut.lean) — Check-map formulation. Exact protocol, necessity, state count, and extra message. |
| [9.1](Code-Lattices-and-Auxiliary-Forms.tex#L813) | An integral trace bound | Written proof · [Lean Trace](../../Lean/CodeLattices/Trace.lean) — The Gram-factor estimate and [Spectrum.traceBound](../../Lean/CodeLattices/Spectrum.lean) prove the eigenvalue inequality, with kernel exclusions stated as column conditions. |
| [9.2](Code-Lattices-and-Auxiliary-Forms.tex#L830) | A bound independent of dimension | Written proof |
| [9.3](Code-Lattices-and-Auxiliary-Forms.tex#L900) | An automatic range growing quadratically | Written proof |
| [10.1](Code-Lattices-and-Auxiliary-Forms.tex#L929) | Two positive summands | Written proof · Lean [TwoSummands.latticeBound](../../Lean/CodeLattices/TwoSummands.lean) proves (6) from the stated lattice and matrix hypotheses, with real w at least four. |
| [10.2](Code-Lattices-and-Auxiliary-Forms.tex#L969) | A forbidden gap | Written proof |
| [11.1](Code-Lattices-and-Auxiliary-Forms.tex#L1017) | Quadratic character codes | [Paley.helperIndex](../../Lean/CodeLattices/Paley.lean) proves the arbitrary-helper lower bound for the generated code. [Completion.attain](../../Lean/CodeLattices/Completion.lean) proves the one-axis upper bound with the subgroup index. [Coordinates.ordinaryLower](../../Lean/CodeLattices/Coordinates.lean) proves the ordinary exponential lower bound for the same code. [Upper.upper and Upper.exactPower](../../Lean/CodeLattices/Upper.lean) construct the ordinary frames with the stated index estimates. [CharacterMinimum](../../Lean/CodeLattices/CharacterMinimum.lean) proves the exact cardinality, minimum Hamming distance and least nonzero squared length. Dimension is expressed via cardinality. The asymptotic notation follows from the explicit tree estimate. |
| [12.1](Code-Lattices-and-Auxiliary-Forms.tex#L1139) | Rounded operator | Written proof · [Lean Compression](../../Lean/CodeLattices/Compression.lean) — Partial. Error compression for orthonormal rows. The rank and entropy comparisons remain written. |
| [12.2](Code-Lattices-and-Auxiliary-Forms.tex#L1192) | Unrestricted quantitative comparison | Written proof |
| [12.3](Code-Lattices-and-Auxiliary-Forms.tex#L1226) | Combined certificate | Rational cutoff checks |
| [12.4](Code-Lattices-and-Auxiliary-Forms.tex#L1295) | Size of a reduced witness | Written proof · Lean [Frames.metricUnique](../../Lean/CodeLattices/Frames.lean) proves uniqueness for active frames. The size bounds and Hermite reduction remain written. |
| [13.1](Code-Lattices-and-Auxiliary-Forms.tex#L1338) | Dual directions | Written proof · [Lean Trace](../../Lean/CodeLattices/Trace.lean) — Partial. Weighted trace inequality in Gram coordinates. The lattice application remains written. |
| [14.1](Code-Lattices-and-Auxiliary-Forms.tex#L1390) | Five simultaneous tests, computer assisted | Interval certificate · [Lean Intervals](../../Lean/CodeLattices/Intervals.lean) — Partial. Cell convexity and tail inequalities. Both exhaustive computations use Python. |
| [14.2](Code-Lattices-and-Auxiliary-Forms.tex#L1428) | All ranks | Uses 14.1 · [Lean Compression](../../Lean/CodeLattices/Compression.lean) — Partial. Common exceptional rank and energy bounds. The entropy argument remains written. |
| [14.3](Code-Lattices-and-Auxiliary-Forms.tex#L1490) | Scalar certificate with a congruence | Interval certificate · [Lean Intervals](../../Lean/CodeLattices/Intervals.lean) — Partial. Congruence window and tail pruning. [Enclosures](../../Lean/CodeLattices/Enclosures.lean) proves the rational logarithm bound, cell bounds and tail estimates. The exhaustive cover uses Python. |
| [14.4](Code-Lattices-and-Auxiliary-Forms.tex#L1549) | Unrestricted one-step theorem | Uses 14.1 and 14.3 · [Lean Compression](../../Lean/CodeLattices/Compression.lean) — Partial. Shared rank and short error. Intervals.highLow proves the scalar reweighting. For coordinate tests with B ≥ 16, [OneStep](../../Lean/CodeLattices/OneStep.lean) proves the geometric argument assuming the scalar estimate. [High](../../Lean/CodeLattices/High.lean), [Nine](../../Lean/CodeLattices/Nine.lean) and [Three](../../Lean/CodeLattices/Three.lean) prove the modulus-three coordinate argument assuming the two scalar tests at nine. The general weighted lattice statement remains open in Lean. |
| [14.5](Code-Lattices-and-Auxiliary-Forms.tex#L1641) | All moduli | Uses 14.4 · Lean [Construction](../../Lean/CodeLattices/Construction.lean) proves the coordinate index, covolume, and minimum transfer. [Dual](../../Lean/CodeLattices/Dual.lean) proves the modular annihilator results. [Splitting](../../Lean/CodeLattices/Splitting.lean) proves the determinant bound and column splitting at full minimum. [Moduli](../../Lean/CodeLattices/Moduli.lean) proves the relative-index bound and equality criterion at full minimum for all moduli and at deficit one for modulus two. [Four.allAboveThree](../../Lean/CodeLattices/Four.lean) covers m ≥ 4 at deficit one conditional on four scalar tests. The --four run checks them externally. [Three.allModuli](../../Lean/CodeLattices/Three.lean) combines all m ≥ 2 under the six scalar tests. The exhaustive interval proof remains outside Lean. |

## Exact adaptive recovery in Theorem 8.2

Run `python3 checks/verify_marked_depth.py`. It enumerates all 32,501 labelled binary codes of lengths one through seven by reduced row echelon bases. The algorithm receives only the dimension, labels, and independence oracle. For each dimension the script checks recovery, worst-case depth, and equality with the binary counting bound. The proof for arbitrary length is in the paper.
