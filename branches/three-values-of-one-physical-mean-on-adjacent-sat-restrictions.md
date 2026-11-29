# Three values of one physical Gibbs mean on adjacent SAT restrictions

There is a uniform polynomial-time writer on **every SAT input** that sends one connected original side-thirteen print and decodes either endpoint of a SAT restriction edge from a three-valued reply. The reply comes from the unconditioned mean failed-clause fraction at \(t=2^{-256}\) with the original additive accuracy \(2^{-26}\). Both the bare and decorated printers work. Every underlying proper ternary source is either perfect or has minimum strictly greater than \(3m/32\), including the middle case. The writer supplies explicit matching tapes on every adjacent edge. Estimating the mean in polynomial time remains open.

The middle band is DP-complete on this promise. The same classification survives replacement of up to \(2^{-32}N\) microscopic rows. Compressing the three-valued reply to one shared bit, with efficiently computable private decoders that stay correct on every incident tape, is possible on this family exactly when \(P=NP\). These facts concern the number of values in the **reply**. The public query contains a single printed CNF. [Binary reply lemma and the SAT restriction interface](sat-restrictions-with-uncalibrated-matching-energy-queries.md)

## One weighted source for the two endpoints

Fix a proper formula \(F\), a prefix \(p\) of its variables, and a child \(c\). The satisfiability bits of parent and child are one of \((1,1),(1,0),(0,0)\). Fixed-size pin padding gives ordinary proper formulas for the two restrictions. Apply a deterministic polynomial-time perfect-completeness gap reduction separately to them. We use NO failure density at least
\[
                          q=1/8-1/4096 .
\]
Håstad's Theorem 6.5 gives an arbitrarily small fixed loss below \(1/8\). The published folded-test compiler uses repetition, finite-support rational approximation and fresh-dummy replacement to give distinct-name rows in a body with failure at least \(1/8-3\eta\) for any sufficiently small fixed \(\eta>0\). Take \(3\eta<1/4096\) and use the body itself, since connectivity is added below. All constants are independent of the SAT input. The upper bound on the minimum of each proper block is one eighth of its row count by the uniform random assignment. [Håstad, *Some Optimal Inapproximability Results*, Theorem 6.5](https://www.cs.umd.edu/~gasarch/TOPICS/pcp/hastadopt.pdf) · [Proper folding, collision handling and signed multiplicities](a-modular-reduction-to-the-numbered-physical-energy.md#gap-amplification-with-fixed-signed-multiplicities)

Give the two blocks disjoint old variable names. Repeat their rows so that their lengths become \(31u\) and \(97u\), with parent first. Start with the least common multiple \(u\) of the two block sizes. A further integer multiplier may be used to cover the joins. For every consecutive pair of original incidence components add one proper clause using one representative from each and a new common third variable. Setting that variable to one satisfies all joins at every old word. Increase \(u\) before adding the joins until their count is at most \(128u/256\). The least common multiple is at most the product of the block sizes, and the extra multiplier is polynomial. We retain the true optimum separately on each block. Write \(L=128u\) for the weighted body size and \(m\) for the total old row count. Below both counts also include any common repetition of this entire connected formula. Then
\[
           1\le\mu=m/L\le1+1/256,\qquad f=97/128
\]
where \(f\) is the child's share of the body. The three ranges for the minimum \(v\) of the old loss are
\[
\begin{array}{c|c|c}
 (z_p,z_c)&\text{symbol}& v/L\\ \hline
 (1,1)&0&0\\
 (1,0)&1&[f q,f/8]\\
 (0,0)&2&[q,1/8].
\end{array}
\]
In particular \(f q-3(1+1/256)/32>0.000425\). All nonperfect outputs are on the original far promise. For the weaker \(3/32\) guarantee, eight signed corners plus two repeated corners can have minimum one on ten rows. Coupling such a child to a perfect parent in the indicated proportions gives an intermediate old loss below \(3m/32\).

## Pricing the actual two printers

Complement each old variable when it has more positive than negative occurrences, transporting old assignments bijectively. If \(P_+\) is the positive-literal count, then \(P_+\le3m/2\). The number of logical gates is \(G=2m+P_+\). Each gate has six wire occurrences, with labels \((0,x,0,y,z,z)\). There are \(m+P_+\) derived wires, each with three occurrences and hence four square-padded hub sites. Every other wire is an old site or the reference. The latter has \(2G+2m\) occurrences. An old variable with \(b_+\) positive and \(b_-\) negative occurrences has \(2b_++b_-\) wire occurrences. Thus the **actual** hub count is
\[
 H=4(m+P_+) + \lceil\sqrt{2G+2m}\rceil^2
                   +\sum_{\text{old sites}}\lceil\sqrt{2b_++b_-}\rceil^2 .
\]
These are the original gate attachments and square paddings for both printers. [Indexed numbered printer](../experiments/arithmetic_routing_and_numbered_native_rows.py) · [Source gate order and hub incidence](numbered-decoder-loss-on-the-side-thirteen-lift.md)

If necessary, double the multiplicity of the entire connected formula until \(H\le24m\). After \(2^{14}\) copies, every nonderived wire present has at least \(2^{14}\) occurrences. Its square-padding excess at \(j\) occurrences is less than \(2\sqrt j+1\), hence at most \(j(2/128+2^{-14})\). The derived excess is exactly \(m+P_+\). Therefore
\[
          H/m\le21+5/2+21(2/128+2^{-14})<24.
\]
Doubling changes neither the old loss fraction nor \(\mu\), and one final variable gauge works for every multiplicity. The actual number of microscopic rows at \(a=19,25\) and the offset of the microscopic minimum are
\[
 N=16a(124G+156H)\le1,671,200m,\qquad O=4G,\qquad \min F_{\rm mic}=O+2v .
\]
All steps, including explicit emission of every numbered row, have polynomial cost. In concrete cases the computed hub inventory can already satisfy the bound before any doubling.

## The two calibrated cuts

The complete public query contains the numbered list and the two rational cutoffs
\[
              \tau_1=(O+3m/32)/N,\qquad \tau_2=(O+229L/1024)/N.
\]
The first is the original perfect/far decision threshold. A numerical oracle needs only the clauses. Define its three-valued reply by splitting the mean at the two cutoffs in increasing order. The earlier positive-temperature theorem applies to every proper connected parent here. At \(t=2^{-256}\) its excess above the microscopic minimum is at most
\[
           2(m+4v/3)/497 + s\,2^{-123}+8192\,2^{-256}N ,
           \qquad s=N/(4a).
\]
The last two terms sum to less than \(2^{-100}m\) using even the previous looser bounds \(s\le39920m,N\le3992000m\). [Unconditioned mean and exact minimum](the-unconditioned-energy-of-an-unordered-robust-reprint.md#relating-the-gibbs-mean-to-the-minimum-of-the-received-clauses)

Here is the comparison for adversarial substitutions. If \(d\) microscopic clauses change, use the union of old and new variable names. The two losses differ by at most \(d\) on each assignment. For the log partition \(\phi(u)=\log_2\mathbb E_{\rm fair}2^{u F_{\rm mic}}\), the perturbed pressure differs by at most \(|u|d\). Its derivative at \(-256\) is bounded by the forward secant to \(-192\). Comparison at those two endpoints and convexity of the clean pressure give
\[
 \mathbb E'_{-256}F'\le [\phi(-192)-\phi(-256)]/64+7d
                       \le \mathbb E_{-192}F_{\rm mic}+7d.
\]
The earlier native estimate at \(w=192\) bounds the warm excess by \(2(m+4v/3)/369+N(2^{-92}/(4a)+8192\,2^{-192})\). The second term is less than \(2^{-65}m\). Also \(\mathbb E'_{-256}F'\ge O+2v-d\) by the microscopic minimum. These comparisons allow any ternary replacements, including new names. The thresholds belong to the original query and the row count is unchanged. [Warm native inequality (2) and the perturbation comparison](the-received-gibbs-mean-after-adversarial-microscopic-clause-edits.md#six-warmer-estimates-on-the-genuine-law)

Let \(\widehat e\) have error at most \(2^{-26}\) on the **received** mean. In units \(Y=(N\widehat e-O)/L\), the following outward-rounded intervals use \(\mu\le1+1/256\), \(N/L\le1,671,200\mu\) and both printers. The checker uses rational inequalities before rounding.

| Reply | Clean interval for \(Y\) | Interval after \(d\le2^{-32}N\) changes |
| --- | --- | --- |
| 0 | \([-0.025001,0.029041]\) | \([-0.025391,0.033176]\) |
| 1 | \([0.164083,0.219002]\) | \([0.163692,0.223314]\) |
| 2 | \([0.224511,0.279711]\) | \([0.224120,0.284080]\) |

The two cuts in these units are \(3\mu/32\) and \(229/1024=0.2236328125\). Even after the edits and the full allowed estimation error, every boundary has slack greater than \(1/4096\). For example, the top of the edited middle interval is obtained by substituting \(v/L=f/8\) in the warm excess and adding \((2^{-26}+7\cdot2^{-32})N/L\). The exact minimum of the **received** clauses also lies in the corresponding interval because it is between \(O+2v-d\) and \(O+2v+d\). The stronger binary corruption theorem allows larger edits for the first threshold alone.

For comparison, assigning equal total weight to both blocks already separates three numerical levels at the original precision with the looser \(N\le3992000m\) inventory, \(m/L_0\le2+1/4096\) and \(L_0\) the length of one block. The cuts in units \(L_0\) are \(33/256\) and \(97/256\). Its middle source may be outside the registered old promise. The asymmetric weights and actual hub count above put that source back inside the promise.

## Uniform neighboring tapes and the role of the estimator

At an internal prefix give two of the four fair tapes to its incoming edge and one to each child edge. At the root give two to each outgoing edge, and at a leaf give all four to the incoming edge. Always build the query in the order parent then child using the deterministic gap compiler. The private table projects the decoded pair onto the appropriate coordinate. For every edge a specified parent tape and child tape therefore write the very same clauses and thresholds. Fix any bijection of tape positions carrying that designated parent tape to the designated child tape. Applying it to a uniform parent tape gives both uniform marginals and agreement at least \(1/4\). Independent tapes match on that edge with probability at least \(1/8\). The equality is between the original emitted queries. The numerical band tolerates separate edits to each received list. The overlapping distributions here concern adjacent restrictions of one input.

On a YES input, query the zero child of the current prefix, selecting it at symbol zero and the one child at symbol one. Symbol two says the parent is unsatisfiable. A correct path ends at an assignment satisfying the original clauses, which the algorithm checks literally. If each numerical estimate is accurate with probability at least \(2/3\) on each requested print, independent median amplification takes \(O(\log(n/\delta))\) estimates per edge for total failure probability \(\delta\). The construction itself evaluates no energy and supplies no uniform estimator. A BQP estimator would put SAT in BQP and imply \(P=NP\) under the external premise \(P={\rm BQP}\).

The ternary alphabet is a sharp uniform distinction for this writer. Suppose a polynomial-time scheme compresses it to one common binary reply per complete query, with polynomial-time private unary decoders correct on every node and every selected tape. Allow even an arbitrarily hard total function for the common bit. Use the two known edge tapes to form the relation of possible answers, which has size at most two and contains the true ordered pair. The parent/child OR recursion decides the root in at most \(2n\) deterministic tape comparisons without reading that bit. This gives \(P=NP\). Conversely, if \(P=NP\), each decoder can decide its source directly and the common bit can be constant. The result also covers a transformed binary public query when the known matching tapes remain valid and polynomially checkable. [One-path inference with arbitrary binary decoders](sat-restrictions-with-uncalibrated-matching-energy-queries.md#the-exact-recursion)

## The complexity of the middle band

For arbitrary proper ternary \(A,B\) on disjoint variable names, construct a new root formula with switch \(s\) first, expressing \(A\land(\neg s\lor B)\). Replace each gated clause \(\neg s\lor b_1\lor b_2\lor b_3\) by \((\neg s,b_1,w)\) and \((\neg w,b_2,b_3)\) with its own fresh \(w\). These two proper rows have exactly the stated existential semantics. The root is satisfiable exactly when \(A\) is. The child \(s=1\) is satisfiable exactly when both \(A,B\) are. The native middle band on this edge therefore decides SAT-UNSAT, the canonical complete problem for \({\rm DP}=\{L_1\cap\overline{L_2}:L_1,L_2\in{\rm NP}\}\). [Papadimitriou and Yannakakis, *The Complexity of Facets (and Some Facets of Complexity)*](https://doi.org/10.1145/800070.802199)

For the upper bound use the total extension
\[
         \{(W,a,b): Na\le \min F_W < Nb\}.
\]
Membership is the conjunction of a positive NP threshold test at \(b\) and the complement of one at \(a\). On the full promised output, including the stated bounded edits when the original thresholds are supplied, this language agrees with the actual middle-mean test. Thus the promised band has a DP extension and is DP-hard on clean legal prints. An NP verifier that certifies precisely the middle band on this promise would imply \({\rm NP}={\rm coNP}\). This proof gives no classification for thresholding an arbitrary Gibbs mean at a point with no separation promise.

## Reproduction

Use two eight-clause blocks with the same signed multiplicities. The YES block repeats twice the four corners of one parity. The NO block contains all eight corners. After weighting and joining, three old fixtures have 1,025 rows, 3,586 gates and 24,529 hub sites. Their verified old minima are 0, 97 and 128. Each level has exactly 1,298,441,152 bare or 1,708,475,200 decorated microscopic rows. Independent private-block printing matched all 17,688 sampled literal rows. Rigorous intervals for the true thermal mean placed all 24 extreme approximate readouts in the correct band. The larger middle examples have 10,243,733,568 and 13,478,596,800 rows and support two and three actual substitutions, respectively. All 320 assignments on the affected local names passed the direct edit comparison.

The restriction checker used a finite exhaustive gap compiler on its small original formulas. It exercised 240 private decoding tapes, 56 deterministic full-query matches, six verified SAT words and all 512 projected switch restrictions across the four SAT-UNSAT combinations. The growing all-SAT compiler uses the cited perfect-completeness theorem. The indexed tests and certified intervals avoid enumeration of billions of microscopic clauses or simulation of their Gibbs law.

    python3.13 -B experiments/check_three_gibbs_levels_on_adjacent_sat_restrictions.py
    python3.13 -B experiments/check_unordered_robust_reprint_energy.py
    python3.13 -B experiments/check_printed_row_substitutions_and_the_gibbs_mean.py
    python3.13 -B experiments/check_intersecting_physical_queries_on_sat_restrictions.py
