# When repeated SAT cells recover passage with one shared bank

With fifteen original sites shared across all first rosters, the best one-draw probability first reaches two thirds at **six cells for odd vulnerable parity** and **seven cells for even vulnerable parity**. At three cells the sharp probabilities were 0.622797 and 0.594474, respectively. At even parity the verdict turns negative again at eight, nine and ten cells. The deterministic signed section passes at every size with zero literal loss. The probability requirement refers to an emitted word whose individual first rosters remain uniform at their prescribed parity. [Three-cell obstruction](sharing-original-sites-between-three-uniform-parity-sat-cells.md) · [Conditional packing and exact verifier](../experiments/finite_packing_of_shared_bank_sat_words.py)

## Exact finite verdicts

There are \(n\) connected cells, each with its four free stars, four contacts and three pinned frame stars. Fifteen first-bank names are shared, with coherent signs. Every remaining first site and every partner site is private. The \(n\) partner parities may differ. Conditional on the shared vulnerable pattern \(s\), every first group has the same fixed shell counts \(N_z(s)\) from the three-cell calculation. Every physical word pays at least \(5\sum_i Z_i\); the received cellwise signed maps attain equality on one global word. The strict integer budget for the shell sum is \(B_n=\lfloor(99n-1)/16\rfloor\).

| Cells | \(B_n\) | Best even passage | Best odd passage |
|---:|---:|---:|---:|
| 1 | 6 | 0.506655 | 0.523453 |
| 2 | 12 | 0.617324 | 0.622923 |
| 3 | 18 | 0.594474 | 0.622797 |
| 4 | 24 | 0.641904 | 0.660463 |
| 5 | 30 | 0.610897 | 0.637939 |
| 6 | 37 | 0.642625 | **0.685373** |
| 7 | 43 | **0.674354** | 0.705888 |
| 8 | 49 | 0.642625 | 0.678804 |
| 9 | 55 | 0.666422 | 0.695004 |
| 10 | 61 | 0.642625 | 0.675139 |

The first passing fractions are \(91989177/134217728\) at odd parity and \(543061255/805306368\) at even parity. At nine cells the even fraction \(715564717/1073741824\) is strictly below two thirds. If the common bank has \(a\) vulnerable bits, the other bank count \(j\) has \(a+j\equiv p\pmod2\). For \(p=0\) all the shell costs \(\min(a,j)\) have parity \(a\bmod 2\), even after arbitrary coupling. The conditional accepted budget can therefore depend on the parity of \(na\). At sizes divisible by sixteen the unrounded strict inequality also matters. [All exact fractions and exhaustive small-path comparison](../experiments/check_finite_restoration_on_numbered_shared_bank_sat_cells.py)

For each shared pattern, pack sorted \(n\)-tuples \(t\) of supported shell indices with \(\sum t\le B_n\). Each occurrence of \(z\) consumes one unit of the \(nN_z\) capacity per unit of tuple mass. Maximize total mass. Every coupling induces a packing by retaining its successful draws. Conversely randomly permute each packed tuple and put unused marginal mass on constant tuples. An optimal packing can leave unused mass only at \(z\) with \(nz>B_n\). Choose uniform private subsets conditional on each shell, keeping the actual shared bits fixed. The signed private bijections and the optimized pivots then attain the packed probability. This also preserves the full individual partner marginals.

The finite sum problem for supplied discrete marginals admits a polynomial linear program by Corollary 2.2 of Padmanabhan, Ahipasaoglu, Ramachandra and Natarajan, applied to \(15-Z_i\). The marginal counts used here are conditional on the common physical names. For these inputs, the executable keeps one candidate price \(y_z\ge0\) per supported shell and generates violating tuples as needed. The exact check minimizes \(\sum_i y_{z_i}\) by recursion on the number of chosen shells and their integer sum until \(n\) have been chosen. Every reachable accepted sum must have minimum price at least one. A feasible rational packing of value \(n\sum_zN_z y_z\) certifies optimality. Averaging these values over all actual shared assignments proves the entries in the table. No independence between the first groups is used. [Generic finite-sum bound](https://arxiv.org/pdf/2109.01591) · [Executable signed-word lift](../experiments/received_shared_sites_on_three_parallel_sat_cells.py)

## A limit that also bounds every finite size

Normalize the conditional shell masses to \(w_s\) and put \(t=99/16\). Let \(L_s(h)\) be the cost of the least expensive mass \(h\) of \(w_s\), splitting its last atom if necessary. If the conditional word passes on mass \(h>0\), the sum of the expected losses on that event gives \(L_s(h)<ht\). Thus \(h_s^*=\max\{h:L_s(h)\le ht\}\) bounds success at every \(n\). The upper bound is also asymptotically sharp. For each shared pattern allocate a common inexpensive branch of any mass below \(h_s^*\) having conditional mean below \(t\). Stratified quantiles of that branch put its total cost below \(nt\) for all sufficiently large \(n\). Fill the complement with its remaining conditional marginal. The finitely many shared patterns can use the same sufficiently large \(n\). Patterns with \(h_s^*=0\) contribute zero. When \(h_s^*=1\), this approximation from below still applies: a constant integer shell cannot equal the noninteger threshold. [Quantile bound and uniform private subsets](passage-probabilities-for-correlated-uniform-parity-sat-words.md)

| Shared sites in the two banks | Sharp limit, even | Sharp limit, odd |
|---|---:|---:|
| 15 and 0 | 2219866797/3162505216 ≈ 0.701933 | 289652739/395313152 ≈ 0.732717 |
| 15 and 6 | 4017865057/6325010432 ≈ 0.635235 | 8205392321/12650020864 ≈ 0.648647 |

Consequently growth cannot restore two-thirds passage at either parity when six additional sites of the second bank are shared. The input-derived deterministic perfect section remains available there. This is a statement about these displayed structural SAT families and their prescribed marginals. General SAT and the image of an unrestricted compiler remain open.

At six cells the two original encodings contained 37,620 and 49,500 clauses. The reader obtained the odd-parity incoming loss 282 and returned supported passing and failing words of losses 0 and 210 at cutoff 185.625. At seven cells it recovered the even incoming loss 357 and returned losses 0 and 245 at cutoff 216.5625 on 43,890 and 57,750 clauses. Literal scoring also verified ordinary, unconditioned draws. The input consists of numbered clauses, addresses and the incoming physical word. The code infers the cell count, both banks and their common names. [Native scores and input digests](../experiments/check_finite_restoration_on_numbered_shared_bank_sat_cells.py)

## Complete classification for every cell count

Odd parity admits two-thirds passage **exactly when \(n\ge6\)**. Even parity admits it **exactly when \(n=7\) or \(n\ge11\)**. A fixed list of conditional couplings suffices to produce passing laws throughout the two infinite ranges. [All-size constructor](../experiments/synchronizing_finite_shared_bank_sat_words.py) · [Finite rational certificates](../experiments/shared_bank_sat_packing_certificates.json)

Put \(d=6\) for odd parity and \(d=11\) for even parity. Every \(n\ge d\) has the form \(kd+r\) with \(k\ge0\) and \(d\le r<2d\). Given the actual shared pattern \(s\), let \(u_j(s)\) be the certified conditional probability of passage of a \(j\)-cell word. Use the \(d\)-cell law in each of the \(k\) blocks and the \(r\)-cell law in the last. Draw one common uniform phase \(U\). For a block of size \(j\), draw from its passing part when \(U<u_j(s)\), and from its remaining part otherwise. Each block still has its original conditional law, hence every individual first and second roster has its required full marginal. The strict physical costs add, so the whole word passes whenever all blocks pass. The following lower bound therefore works for every \(n\ge d\):
\[
  \min_{d\le r<2d}\ \mathbb E_s\min\{u_d(s),u_r(s)\}.
\]
For \(k=0\) the unused base block can only lower the displayed bound. Using a single common phase preserves it for arbitrarily many copies of the base block. The minimum is taken separately inside each conditional law before averaging over the shared sites.

| Parity | Base block | Least favorable residual | Guaranteed whole-word passage |
|---|---:|---:|---:|
| Odd | 6 | 10 | 45307831/67108864 ≈ 0.675139293 |
| Even | 11 | 15 | 1253024861/1879048192 ≈ 0.666840194 |

The 31,535-byte rational table contains all necessary nontrivial conditional certificates, with 277 distinct shell-count and size keys. Each stored line gives parity, number of vulnerable common names, block size, a common denominator, sixteen nonnegative price numerators and positive tuple-mass numerators. Each hexadecimal digit of a tuple records one shell index. The verifier recovers its original counts and checks the full price recurrence and capacity equality. Degenerate all-good or all-bad patterns need no stored solution. The block sampler therefore needs no numerical optimization. It reads the numbered input, chooses an exact phase on a common multiple of the two probability denominators, and fills every private roster. Its cost is polynomial in the size of the received file, with block computations bounded independently of \(n\). [Exact verification and same-input comparisons](../experiments/check_synchronized_shared_bank_sat_words.py)

On the fixed certified block distributions, conditional independence gives true aggregate native passage \(1916971215631/3848290697216\approx0.498136\) at the even \(11+15\) split and \(281715994463/549755813888\approx0.512438\) at the odd \(6+10\) split. Synchronizing the passing flags gives exactly the two higher probabilities in the table. The checker convolves the **actual integer block sums** on every shared pattern. For these two registered supports every pair with a failing block also fails the aggregate cutoff. This last equivalence is specific to the two tested block laws. The six-cell and seven-cell one-block lower bounds allow arbitrary conditional couplings.

The even physical pair has 286 pivots and 163,020 or 214,500 literal clauses. Its incoming score is 1,326 and its deterministic signed word costs zero. At sixteen odd cells both original encodings also realize a word exactly at the strict boundary: thirteen cells of shell six and three of shell seven cost 495 native clauses. Its loss equals the cutoff, so it fails. [Full-word reader and strict equality control](../experiments/check_finite_restoration_on_numbered_shared_bank_sat_cells.py)

Four Python suites and the Lean bank partition proof passed from a clean archive of signed 0cb4ccb7. The two new suites verified 178 complete returned words on twelve distinct original files, along with the incoming words, the conditional certificates and all 1,274 independently enumerated reachable-sum prices. The growing block reader ran from the registered tables without a numerical optimizer. This result contributes to family 947. [Catalogue](../catalogue/results/941.md#result-947)
