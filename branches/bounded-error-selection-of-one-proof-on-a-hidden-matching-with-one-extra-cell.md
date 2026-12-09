# Selecting one matching proof with bounded error on the original entries

Let \(P\) be a hidden \(n\times n\) permutation matrix and \(e\) a cell outside \(P\). From the original missing cross entries, return **one classical mask** \(M\). On \(Z=P\) success means \(P\subseteq M\). On \(Z=P+e\) it means \(P\subseteq M\) and \(e\notin M\). Indeed \(P\) is the unique perfect matching of this latter graph. These are exactly the acceptance conditions of the published mask prologue and its frozen forward stock file on the unchanged original clauses. Give the reader ordinary or coherent queries to individual numbered entries. The output mask, public address arithmetic and subsequent proof check are priced separately below. [Original mask and proof checker](fixed-permission-masks-for-alternate-pivot-files-on-matching-supergraphs.md) · [Deterministic leaf and sparse input prices](the-original-entry-price-of-selecting-a-single-matching-proof.md)

**Theorem.** With success at least \(2/3\) on every promised input, the worst-case randomized entry complexity is \(\Theta(n^2)\); the quantum entry complexity is \(\Theta(n)\). Both lower bounds hold when every required input has exactly one extra cell. A pure permutation is used as a reference oracle in the proofs. The pure-only mask problem costs zero queries.

## An adaptive classical reader

Take a uniform \(P\) and two distinct uniformly ordered rows \(a,b\), independently of \(P\). Write \(A=P(a), B=P(b)\) for the corresponding columns. Form a pair of inputs
\[
 Z_0=P+\{(a,B)\},\qquad
 Z_1=Z_0-\{(b,B)\}+\{(b,A)\}.
\]
Both have the uniform law of a permutation plus one uniformly chosen extra cell. For \(Z_1\) exchange the images of \(a,b\) in the underlying permutation and take \((a,A)\) as the extra. A single mask cannot succeed on both, since the two cells of row \(a\) exchange their required membership.

Fix the reader's random tape. Run it on \(P\) and cache repeated answers. Until its reference transcript touches \((a,B),(b,A)\), or \((b,B)\), both true inputs have that same trace and output. Conditional on \(P\), the first two cells are marginally uniform off \(P\), and \((b,B)\) is uniform on \(P\). If \(H\) counts the distinct queried marked cells on \(P\), average success is therefore at most
\[
 \frac12+\frac12\left(\frac{2q}{n(n-1)}+\frac{\mathbb E H}{n}\right)
\]
for a capped \(q\)-query policy, with arbitrary adaptive addresses and terminal computation. A promise-only policy can be capped on every input after \(q\) queries. Outputs on the reference are otherwise unrestricted.

For \(1\le d\le n\),
\[
 \Pr(H\ge d)\ \le\ \binom qd/(n)_d,\qquad (n)_d=n(n-1)\cdots(n-d+1).
\]
The times of the first \(d\) positive answers specify a binary response prefix and hence the actual \(d\) queried cells. Distinct prescribed cells either conflict or have probability \(1/(n)_d\) of all lying in a uniform permutation. This argument permits choices based on every earlier zero as well as every earlier one. For \(n\ge64\), \(d=\lceil n/6\rceil\), and \(q\le n^2/32\), the last bound is at most \((5/8)^d\), since \(\binom qd\le(\exp(1)q/d)^d\) and \(d(n-d+1)\ge5n^2/36\). Also \(\mathbb E H/n\le(d-1)/n+\Pr(H\ge d)\). Substitution bounds average success strictly below \(5/8\). Averaging the tapes preserves the bound. Reading the full matrix gives the quadratic upper; the preceding sparse deterministic selector already uses only \(\binom n2+n-1\) reads to name a matching under this promise. [One-extra named reader](the-original-entry-price-of-selecting-a-single-matching-proof.md#sparse-supergraphs)

## A coherent reader and its lower bound

In \(P+e\) the sole doubled row and sole doubled column intersect at \(e\). Detect both and return the complement of that single cell. In \(P\) return the all-cell mask. An exact coherent predicate for a specified row first runs amplitude-amplified search tuned for two marked columns. For its resulting candidate \(j\), check that \(j\) is a marked, valid column and search the remaining columns, tuned for one solution. Check a second valid, distinct marked candidate. On a doubled row both checks succeed with certainty. On a singleton row two distinct marks are impossible for every computational branch, even if the first search was tuned to the wrong count. Computing the resulting bit, phase marking and uncomputing all scratch space implements the row predicate. Use the transpose for columns. Search for one doubled row or column and verify its predicate on the final candidate. These two outer searches also work in the zero-solution case because of final verification. They cost \(O(\sqrt n\,\sqrt n)=O(n)\) original queries.

One implementation pads addresses to a power of two \(N\in[n,2n)\). For an inner or outer search with nominal \(r\in\{1,2\}\) solutions, let \(\theta=\arcsin\sqrt{r/N}\) and \(t=\lceil\pi/(4\theta)-1/2\rceil\). Prepare the uniform address and an active flag with probability \(N\sin^2(\pi/(4t+2))/r\). Mark only active valid candidates. Reflection about this preparation gives unit success after \(t\) Grover steps when the nominal count is correct. The same unitaries are defined for every other count. Controlled entry queries on padded or excluded addresses use a legal dummy address and reversible validity flags. Exact rotations give the ideal query count. Polynomial-precision rotations via a fixed universal gate set cost polylogarithmic overhead and can keep total state error below \(1/20\), preserving the stated bounded-error success. [Brassard, Høyer, Mosca and Tapp, *Quantum Amplitude Amplification and Estimation*](https://arxiv.org/abs/quant-ph/0005055)

For the converse, grant arbitrary quantum workspace, intermediate computation and any classical mask output. Fix a pure \(P\). For a uniformly random off-permutation \(e\), the mean total variation distance between the output laws on \(P\) and \(P+e\) is at most
\[
                         \frac{2q}{\sqrt{n(n-1)}}.
\]
To see this, defer measurements and telescope the \(q\) oracle changes, using the prequery state on \(P\) at each differing query. Its contribution in Euclidean norm is at most twice the square root of its address probability on \(e\). Cauchy–Schwarz over possible \(e\) bounds the mean at each step by \(2/\sqrt{n(n-1)}\). Output total variation is at most the final state-norm difference.

If \(q\le n/40\), a mask drawn on the **reference** \(P\) would contain all of \(P\) and exclude an independent uniform false cell with probability at least \(2/3-2q/\sqrt{n(n-1)}>0.59\) for \(n\ge2\). Therefore every true cell is included with at least this probability, and a uniform false cell is excluded with at least this probability. Independently permute rows and columns before each run, undoing the names on its output. For each fixed true \(P\) the image of a fixed false cell is uniform among the false cells of the relabelled \(P\) conditional on that relabelled permutation: its stabilizer acts transitively on ordered pairs of distinct rows. Every physical cell is now classified with a constant advantage. Independent repetitions \(O(\log n)\) times and per-cell majority learn all \(n^2\) entries of \(P\) with probability at least \(2/3\), by a union bound. The relabelings require no additional matrix-entry queries.

Learning a hidden permutation in the dense bit-entry model requires \(\Omega(n^{3/2})\) quantum queries. In particular even its parity has that lower bound by the positive adversary theorem: relate permutations by one transposition, giving \(\binom n2\) neighbors of opposite parity. At a differing cell a positive entry can disappear in \(n-1\) swaps and a zero can appear in only one, giving a denominator of \(\sqrt{n-1}\) in the relation bound. The resulting \(\Omega(n^{3/2})\) contradicts \(O(n\log n)\) for all sufficiently large \(n\). Hence \(q>n/40\) eventually. This lower uses only the selector's success on \(P+e\), including when it has no obligation on \(P\). [Ambainis, *Quantum lower bounds by quantum arguments*](https://arxiv.org/abs/quant-ph/0002066) · [van Apeldoorn et al., dense permutation-matrix query lower bound](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2021.110)

The same orders hold for worst-input **expected** query cost on the promised inputs in the usual stopped-query model. Truncate a classical reader at \(24\) times its worst expected cost. Markov's inequality preserves success at least \(5/8\), enough for the strict classical lower. Truncating a quantum reader at \(48\) times its worst expected cost preserves success at least \(31/48\). The hybrid for the resulting capped reader at \(q\le n/40\) leaves a fixed margin above \(1/2\) for the reconstruction votes. Only the promised inputs must have the stated original expectation.

## From an entry oracle to the original proof

The ideal output is encoded by one missing exception or a flag for a full mask. It uses \(O(\log n)\) classical bits. On an exactly-one-extra input the file adds two deletion requests, one for each sign of the switch at the excluded cell, to the byte-identical original permutation proof. On a pure input it adds none. All seven original private pad clauses at each permission survive. The inherited base file retains its own public and enabled-switch deletions. An explicitly materialized mask costs \(n^2\) bit writes, and serializing the complete proof uses its full public length. A negative input gets one selected proof attempt. A satisfiable input admits no sound stock refutation.

Each query computes the original cross-switch clause address by the public two-shore numbering, coherently extracts its sign and uncomputes the address. With a reversible indexed input interface the address and gate overhead is \({\rm polylog}(|F|)\) per oracle operation; reversible address arithmetic and rotations have uniform polynomial-size descriptions. Loading an ordinary variable-length DIMACS stream into coherent indexed memory incurs its own initialization cost, including reading the variable signs if a new sign table is built. The original verifier still reads the received clauses and proof. The theorem separates queries for selecting one mask; full proof time and unrestricted matching decision remain polynomial on both sides. The protected \(h=1\) histogram proof already handles balanced one-extra row counts within its fixed-file scope. [Original indexed addresses and input-cost comparison](the-original-entry-price-of-selecting-a-single-matching-proof.md#received-original-switch-lines-and-one-forward-proof) · [Protected hidden-histogram file](one-protected-matching-proof-from-an-unlabelled-row-degree-histogram.md)

## The best mask before any read

The exact minimax zero-query success is
\[
        \max_M \frac{\operatorname{per}(M)}{n!}\,
                    \frac{n^2-|M|}{n(n-1)} .
\]
For a fixed mask, the two factors are the fraction of permutations it contains and the conditional probability the extra is outside. Averaging bounds the worst case of any randomized reader. Uniformly relabelling a maximizing mask attains the bound on every exactly-one-extra board by transitivity. On pure boards its marginal success is at least as large. Exhausting all masks at sides 2, 3 and 4 gives \(1/2,2/9,1/8\) respectively, with 2, 9 and 40 maximizing masks.

The growing value is \((1+o(1))/(en)\), where \(e=\exp(1)\) in this expression. To attain it, exclude a uniformly chosen permutation. A uniform \(P\) avoids a fixed excluded permutation with probability \(\sum_{j=0}^n(-1)^j/j!\) by inclusion-exclusion. Multiply by \(1/(n-1)\) for the extra. For the upper let \(h=n^2-|M|\), and let \(r_i\) be the row sizes of the mask. An empty row has success zero. Otherwise Brégman's theorem gives \(\log(\operatorname{per}(M)/n!)\le \sum_i[f(r_i)-f(n)]\) with \(f(j)=\log(j!)/j\). Uniformly for \(1\le j<n\),
\[
 f(j+1)-f(j)=\frac{\log(j+1)-f(j)}{j+1}\ \ge\ (1-o(1))/n.
\]
For \(j<\sqrt n\) the numerator is at least \(\log 2\) by the arithmetic-geometric mean inequality applied to \(1,\ldots,j\). For \(j\ge\sqrt n\), the elementary Stirling estimate makes it \(1+O(\log n/\sqrt n)\). Thus \(\operatorname{per}(M)/n!\le\exp[-(1-o(1))h/n]\), uniformly in \(M\). Maximizing \(x\exp[-(1-o(1))x]/(n-1)\) at \(x=h/n\) proves the upper. [Radhakrishnan, *An Entropy Proof of Brégman's Theorem*](https://doi.org/10.1006/JCTA.1996.2727)

A dense state-vector control applied each actual search rotation, both candidate-register verifications, the inverse gates, and both outer searches. It tested every pure and one-extra input at sides two through four, 360 boards in total, and measured residual scratch norm below \(9.3\cdot10^{-16}\). The bounded-error classical comparison used 2,724 ordered input pairs at sides three through five. The gate simulation is classical and reads the finite matrix; the ideal coherent-query count comes from the circuit, including the compute/uncompute and terminal verification calls. At side four its conservative count is 32, versus 16 entries in a full ordinary scan. [Gate-level amplitude control](../experiments/coherent_entry_selection_on_a_matching_with_one_extra_cell.py) · [Exhaustive mask and adaptive-transcript checks](../experiments/check_bounded_error_selection_of_one_original_matching_mask.py)
