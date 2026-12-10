# Three-phase bank prices beyond identical pair data

Two assignments of the right-hand sides of the same exterior measurements give different unique passing phase words on the same numbered SAT frame. The pins, measurement matrix, canonical phase origin, grouping of physical names and all quadratic coefficients agree. With the same strict cutoff of **40,345.3125**, the exact quadratic truncation loses **40,446** in both cases. Reading the three-way bank terms returns a complete word of loss **40,232** in each case. Applying one solution's phase choices on the other input loses **40,660** even after optimizing all pivots and private names. Raw, bare and decorated scores agree. [Constructor](../experiments/cubic_bank_prices_on_numbered_measured_sat_words.py) · [Signed numerical and literal checks](../experiments/check_ternary_bank_prices_with_indistinguishable_pair_shadows.py)

## Acquisition and optimization

The full gate-output basis on a three-gate measured SAT source has mixed differences of both signs. Propagating the affine consequences of the true local bank minima recovers the circuit order and its passing word from the same signed input. [Gate propagation and its cyclic obstruction](propagating-affine-consequences-of-minimum-quartets-on-measured-sat.md)

Start from the received SAT clauses, exterior pins and signed parity equations of the measured planar frame. Use the equality classes of site changes on the kernel of the measurements, relative to an actual compatible word. Their \(q\) disjoint physical supports have changes \(x\in\mathbb F_2^q\) obeying the recovered \(k\) independent parity checks. The parser computes the two lists of fifteen signed pairs at every pivot. Discard inconsistent literal requirements and a bank dominated by the other's unavoidable losses. When at most three phase coordinates remain per pivot, price every one of its at most eight assignments by the actual minimum of the two counts. Take Boolean finite differences on each table and sum with its received multiplicity. The result on the virtual cube has the unique multilinear form
\[
 E(x)=c+\sum_i h_i x_i+\sum_{i<j} b_{ij}x_ix_j+
               \sum_{i<j<l}a_{ijl}x_ix_jx_l .
\]
The word constructor receives neither the triples in the example nor their representation as a closure problem. [Physical group extraction and parity backtrace](recovering-parity-restricted-cuts-on-the-measured-planar-sat-verifier.md)

For each pair the mixed second difference ranges from \(L_{ij}=b_{ij}+\sum_l\min(0,a_{ijl})\) to \(U_{ij}=b_{ij}+\sum_l\max(0,a_{ijl})\), with both endpoints attained. Switching another bit permutes its contributions to this range. Switching exactly one of \(i,j\) reverses its sign. A range crossing zero strictly prevents a submodular orientation on the whole virtual cube. Otherwise a nonzero range requires equal switches for \(U_{ij}\le0\) and opposite switches for \(L_{ij}\ge0\). Check consistency on the signed pair graph and change coordinates to the resulting \(y\). This test uses the aggregate polynomial, including cancellations between distinct pivot tables.

Apply the established cut representation for regular ternary Boolean functions. In the switched polynomial let \(s=y_i+y_j+y_l\). A coefficient \(-w<0\) on \(y_i y_j y_l\) is exactly \(\min_{u=0,1}wu(2-s)\). For a positive coefficient \(w\), use \(\min_u wu(1-s)+w(y_iy_j+y_iy_l+y_jy_l)\). Each identity follows from \(s=0,1,2,3\). Give each nonzero cubic its own auxiliary vertex. All couplings from an auxiliary are nonpositive. The total remaining pair coefficient is \(b_{ij}+\sum_l\max(0,a_{ijl})\le0\) in the switched polynomial. The network represents twice the objective up to an additive constant after minimization of the auxiliaries. The source and sink remain at their prescribed sides. [Kolmogorov and Zabih, *What Energy Functions Can Be Minimized via Graph Cuts?*, IEEE TPAMI 2004](https://pub.ista.ac.at/~vnk/papers/WHAT_ENERGIES.html)

The received checks involve the real phases alone. For fixed \(k\), run the published parity-constrained enumeration on those phases, minimizing over the auxiliaries in each flow. For any fixed real pins, multiplying capacities by \(q+1\) and charging one extra unit per real vertex on the far shore selects a minimal projected minimizer, as the enumeration requires. Equivalently, partial minimization over the auxiliary vertices preserves submodularity. Undo the switches and physical group changes, then complete every pivot and private name at its least loss. The time is polynomial in the full input and output for fixed \(k\). Rejection at a sign-changing derivative, an inconsistent cycle or excessive surviving arity is a failed representation test. It supplies no Boolean infeasibility certificate. [Congruency-constrained submodular minimization, §§2, 4](https://arxiv.org/pdf/1707.06212)

## Incompatible passing assignments with common pair prices

Use the following Pasch trade on six coordinates. The rows in each column select the four live triples of an instance.

| First choice | Second choice |
| --- | --- |
| 012 | 013 |
| 034 | 024 |
| 135 | 125 |
| 245 | 345 |

For choice \(\tau\), the increment is
\[
 F_\tau(x)=2\sum_{e\in\mathcal T_\tau}[\exists i\in e:\ x_i=1]
          +\sum_i h_i(1-x_i),\qquad h=(2,4,1,1,0,0).
\]
Each site appears twice, and the same twelve pairs appear once in each trade. An OR expands as the sum of its singletons, minus its three pairs, plus its triple. Thus the polynomials have the same constant, unary and pair terms. Their values agree on all 44 words within distance two of either constant. For the upper neighborhood, at most two zeros cannot contain an entire triple. For the lower neighborhood all cubic monomials vanish.

Number a word by \(\sum_i2^i x_i\). All 64 prices on each side give the following census at the cutoff distinguishing seven from eight.

| Word | First choice | Second choice |
| --- | ---: | ---: |
| 0 or 63 | 8 | 8 |
| 11 | 7 | 9 |
| 7 | 9 | 7 |
| Every word other than 11 and 7 | at least 8 | at least 8 |

The best common worst-case price is eight. On the same data the common quadratic truncation has unique minimum zero at word 63. Its actual price is eight. Direct enumeration of the six phases, once their full bank costs are accessible, finds both exact optima. The OR instances also have the elementary maximum-closure solution with one charged node per touched triple. The general constructor additionally detects a common signed orientation when different choices of literals and positive or negative cubic coefficients occur. [All phase prices and independently switched tests](../experiments/check_ternary_bank_prices_with_indistinguishable_pair_shadows.py)

## Literal implementation and growing comparison

Allocate all eight candidate triples in common physical bundles. In the unprotected mixed bank put two copies each of the three chosen falsity bits, with any specified sitewise offsets. In the protected mixed bank put two extra fixed-false entries for a live triple and two fixed-true entries otherwise. The extra minimum is exactly twice the OR, or zero. The protected bank uses disjoint four-slot lists for adjacent bundle colors. The ordinary-edge minima stay at their common forced baseline. A requested field of weight four uses two unary bundles. Neutral copies orient the canonical origin at the logical zero word even after heterogeneous physical sign switches. All varying physical entries occur in pairs in each relevant bundle. In the trade exchange exactly sixteen unit right-hand sides change before basis scrambling. The unsigned and signed linear coefficients, pins, and all physical change supports agree. One can distinguish the received inputs by reading those changed right-hand sides together with the three-way bank incidence.

For \(m\) cells select the live trade independently in each. Connect their site-zero phases by positive unit disagreement terms on any chosen simple graph of bounded degree. Both one-cell optima have that bit one, so satisfying every cell's unique optimum gives exactly \(7m\). Every other phase word costs at least \(7m+1\). The coupling graph can be a square grid of increasing width. Enumerating the 64 choices in each exposed cell and checking that all couplings vanish remains a cheap exact comparator on this growing family. The general cut procedure works without this cell decomposition.

The linear measurement matrix and the canonical degree-at-most-two coefficients are identical over all \(2^m\) trade choices. Scores agree for changes at up to two phases around any word constant inside each cell, including the two overall constants. Grant the pair-data reader the phase origins, all six-site groupings, the coupling graph and identifiers of both candidate trades. Any single phase word can pass on at most one of the \(2^m\) choices. Consequently a common portfolio of \(s\) candidates passes on at most \(s\) choices; averaging gives some input with success at most \(s/2^m\) for a randomized portfolio. This comparison uses the stated pair data. The original measurements and unrestricted queries to higher-order costs reveal more.

At repetition \(R=2N+31\) the physical loss is \(R[B(t)+2F]\), where \(P=(7R+6)N/2\), \(B(t)=7N+2t+e(t)\), and \(e(t)\) is the number of ordinary edges internal to a nested \(t\)-vertex set. Choose a sufficiently large ornamented cubic host with \(N=\Theta(m)\). Take the largest \(t\) with \(B(t)\le K-2(7m+1)\), \(K=45P/(16R)\). The endpoints \(7N,21N/2\) bracket the target when the proportionality constant is large enough. The increment per vertex is at most five. Add at most three opposite unary pairs so that the resulting baseline lies in \([K-2(7m+1),K-14m)\). This accepts precisely the unique optimal phase word in each input, allowing its minimizing private fillings. The \(2^m\) mutually incompatible choices therefore use the same strict original cutoff.

| Registered control | Uniform or optimal quadratic | Other trade's phases | Acquired cubic optimum | Strict cutoff |
| --- | ---: | ---: | ---: | ---: |
| One cell, \(P=14{,}345\) | 40,446 | 40,660 | 40,232 | 40,345.3125 |
| Four coupled cells, \(P=103{,}683\), bare | 293,188 | 295,260 | 291,116 | 291,608.4375 |
| Four coupled cells, \(P=103{,}683\), decorated | 293,447 | 295,519 | 291,375 | 291,608.4375 |

The first line uses \(t=28\), adjusted baseline 362. Around the four-cell cycle the two trade types are \(0110\) and \(1001\). The bare input uses \(t=78\) with adjusted baseline 1,068, and the decorated input uses \(t=77\) with adjusted baseline 1,069. The nested bundle ordering depends on the received numbering. Both printers were checked down to every pivot and private name. The raw verifier was independently scored on the restored signed source rows with their actual multiplicities. The previous two-phase and parity-restricted two-phase constructors declined all eight inputs.

## An exact probability at an extensive verifier margin

Let \(L\) be any integral strict bound on the coupled increment \(F\). A common phase word guesses a specific trade in each of the \(h\) cells where its mask is 7 or 11. Its prices in such a cell are seven on a hit and nine on a miss. Every other cell costs at least eight on both types. The couplings have nonnegative price. Under a uniform type vector its increment is bounded below by \(8m-h+2X\) with \(X\) binomial \((h,1/2)\). This is attained for every \(h\): choose either guessing mask in any \(h\) cells and 63 in the others. All the site-zero bits equal one. Consequently the exact largest number of trade vectors passed by a common candidate is
\[
 \max_{0\le h\le m}2^{m-h}
    \sum_{\substack{0\le j\le h\\8m-h+2j<L}}\binom hj.
\]
Dividing by \(2^m\) gives both the optimum average success and, for a randomized common word, the optimum worst-case success. For the latter, independently exchange the two guess masks in the chosen cells with probability one half. The resulting success is constant across type vectors. A portfolio of \(s\) words gains at most a factor of \(s\). Exact enumeration checked the formula on all \(64^m\) words and every limit from \(7m\) to \(10m\) at \(m=1,2,3\), including the triangle coupling.

For even \(m\), take \(L=15m/2\). The maximal success is \(\exp[-mD(1/4\mathbin\Vert1/2)+O(\log m)]\), where \(D\) denotes binary relative entropy using natural logarithms. Indeed the advantage over \(8m\) is bounded by a sum of \(h\) fair signs. Its moment generating function is \(\cosh(\lambda)^h\le\cosh(\lambda)^m\). The Chernoff bound for exceeding \(m/2\) yields the exponent above. Guessing in all \(m\) cells matches it up to a polynomial by the binomial coefficient at the last strictly passing index. At \(m=16\), the exact maximum is 1,152 out of 65,536.

On growing even square grids take an original ornamented cubic circular ladder with \(N=38m\), large enough for all terms and neutral bundles. Perform the same calibration at \(K-2L\). The attained minimum \(7m\) has physical margin greater than \(R(m-2)\) below the original cutoff, while an uninformed word has mean physical loss at least \(Rm\) above it. Since \(P=19m(7R+6)\), these are linear margins in the number of pivots. Exponentially rare passage by common pair-data choices persists at this wider tolerance. The complete comparison covers measured planar inputs with the stated cubic structure. Acquiring a word on general SAT YES inputs remains open.
