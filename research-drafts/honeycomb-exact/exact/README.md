# Exact fourth-power index of A₂

The result is I(A₂⊗A₂⊗A₂⊗A₂) = 1,990,656 = 2¹³·3⁵. See Honeycomb-Exact.pdf for the mathematical argument, the full frame and the audit of the earlier 442,368 bound. Honeycomb-Exact.tex is its standalone source.

## Run

Use Python 3.10 or later and a C++17 compiler on a Unix-like system. No network, extra modules, graph packages, external datasets or access to the original repository are needed. From this directory run

    python3 -I verify.py

To include the separate arithmetic recount run

    python3 -I verify.py --recount

The final line on success reads ‘PASS I(A2 tensor power 4) = 1990656’. The driver checks every return code, compiles in a temporary directory and requires each complete output to match the recorded LF transcript. Set CXX to the name or path of a compiler if required. The primary run takes roughly 25 seconds on the audit host. The recount adds about 45 seconds. TeX is only needed to rebuild the note.

For the constructive half alone use

    python3 -I check_frame.py

The first integer in each row of frame.txt is a squared norm. The next 16 are tensor coordinates, with the last factor varying fastest. The checker constructs the Gram matrix by Kronecker products, tests every entry and computes the determinant by rational elimination.

## How to inspect the lower bound

* index.py implements pages 3–6. The first column of each summary in ledger.txt is e, the 3-adic valuation of the index. Then come the number of local types, number of norm lists and a partition by the first local exclusion. The label next counts arithmetic survivors. Each row record gives e, index, geometric test letter and sixteen sorted norms. Any pattern lacking a covering lemma raises an exception.
* The local labels binary, binary-pairs, next2 and mod4 refer to the top and next binary layers. Labels top3, pair3 and triple3 refer to the three tests at 3. The label odd covers the other prime tests, omega36 the preliminary clique bound. The dual and quotient tests are on page 5. The quotient uses weights strictly below 8. Equality at 8 is deliberately left out because two such terms could sum to 16.
* recount.py recomputes the lists per reachable type by descending half-unit products and checks reverse transitions. For each of the 979 short-relation exclusions it tests forbidden coefficient tuples directly, independently of the reachable-cost recursion. It shares the type set, local filters and selection of challenges with index.py. It is an additional consistency check, not a second implementation of every lemma.
* geometry.cpp checks all seven finite lemmas in one deterministic execution. In census.txt a shell row gives norm, sign-pair count and orbit sizes. Each edge row gives two zero-based indices in the recursively generated 36-shell, followed by the orbit size and numbers of cliques through that edge of sizes 2 through 10. The counts row gives global totals of sizes 2 through 10 by incidence. The tests stop with failure on any forbidden extension. The integer coordinates at the leaves have magnitude at most 3. All Gram row sums are at most 81. Counts fit in 64 bits and all graph indices fit in 32 bits. No random seeds, search budgets or timeouts are used.
* To audit by hand, first verify equations (1)–(4) and the local transition rule. The general arithmetic part uses only necessary conditions. It deliberately retains some impossible intermediate patterns. The seven geometric statements are universal about the indicated subsets. In particular they do not require any enumeration of the omitted longer columns.

For a file-integrity check run sha256sum -c SHA256SUMS in this directory. The checksum manifest is optional and is not a mathematical input.

This package stands alone. No existing manuscript, staging tree or public edition was changed. The certificate is a computer-assisted mathematical proof with source and replay logs. It has not been formalized in a proof assistant.
