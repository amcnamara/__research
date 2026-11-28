# Three binary matchings put SAT on the first physical path edge

On the connected unsigned path let each of its \(K\) edge variables be the parity of the 24 printed outputs on that edge. A round observes disjoint binary truth tables on those parities. Consider the promise problem of identifying the more likely value of the first parity, conditioned on all rounds, when its odds exceed \(2^{K/30}\).

* Two rounds admit a deterministic polynomial-time decision algorithm.
* Three rounds are NP-hard, even for perfect matchings on a connected simple cubic graph. The first two matchings and their tables depend only on size. Every entry in the third matching uses the same positive OR. There is an explicit feasible syndrome for either first-bit value on both SAT promises.

Both conclusions hold at every original fixed compiler strength and every legal private-edge order, with all parents and microscopic variables free of pins. The SAT instance enters only through the pairs in the third matching. A uniform quantum algorithm for estimating this one conditional bit to additive \(1/4\) would put SAT in BQP. Constructing such an algorithm remains open.

A second reduction gives correct physical odds above $2^{K/600}$ with three edge-disjoint perfect matchings even when all admissible words have weight $K/2$. There the logical 2-CNF counts control the bit. [Constant-weight binary construction](sat-from-equal-weight-words-in-three-binary-matchings.md)

For the unguarded energy-gap list, fixing its truth assignment leaves only nonempty tables on contiguous intervals of up to twelve path edges. The full clamped law has an exact sampler and deterministic relative count at every original strength and order. A powered-expander family separates invariant quarter-size truth moves from a reversible move to a witness read from the signed counts. [Fixed-word sampler and global transition](a-density-barrier-for-the-three-matching-physical-truth-law.md)

## Physical input and the two-round decision

Write \(G(j)\) for the homogeneous reference probability of one specified syndrome of Hamming weight \(j\). It is a positive mixture of two products with odd-to-even odds \(q_b\le 2^{-89}\). Thus \(G(j+u)\le 2^{-89u}G(j)\). In common units, the unnormalized physical mass of any set of syndromes lies between the sum of its reference weights and \(\Phi\) times that sum, where \(\Phi<2^{K/200}\). This comparison includes the sum over the entire physical completion. The reference mixture and its parameters are computable in polynomial bit time. [Full physical comparison](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

For two binary rounds, intersect any repeated pair tables. Their union consists of paths, cycles and isolated vertices. In each homogeneous chart compute the two masses with the first parity fixed by a two-state transfer on each component, then combine the charts. The true odds differ from the reference odds by at most \(\Phi\) in either direction. Forced bits can be detected exactly. Since \(K/30>K/200\) for positive \(K\), the reference comparison decides the promised problem. Each individual round also admits exact full physical sampling. [Two-round transfer and its scope](two-rounds-of-observations-on-the-physical-xor-path.md#binary-tables-in-both-rounds) · [Single-round physical sampler](sampling-disjoint-tables-of-physical-path-parities.md)

## The three matchings

Start with any list of \(t\) signed triples. Allocate a truth quartet, a choice quartet and a padding quartet to each of the \(3t\) literal occurrences. Order the truth quartets first in clause and position order, followed by all choices and then all padding. Thus \(K=36t\). Number the sites within each quartet \(0,1,2,3\).

Round one pairs \(01,23\) and round two pairs \(12,30\) in every quartet. All four tables require inequality in a truth quartet, giving \((1-x,x,1-x,x)\). In the choice and padding quartets they require equality. The third round puts positive OR on each of the following pairs.

1. For each variable cycle through its truth occurrences. Pair port 0 of each with port 1 of its successor. The OR gives \(x_i\Rightarrow x_{i+1}\), so all occurrences agree.
2. Pair choice port 0 to truth port 3 for a positive literal or port 2 for a negative one. A choice equal to zero selects its literal and requires it to be true.
3. Within each clause pair port 1 of each choice with port 2 of the next choice cyclically. The three ORs permit at most one selection.
4. In each padding quartet pair ports 0 and 2. This forces the common padding bit to one. Pair its port 1 with the unused truth port of this occurrence and its port 3 with choice port 3. These last two tests now pass automatically.

Each site appears once in each matching. Two occurrences of the same variable can occupy distinct positions in the same triple. The guard below ensures that every variable has at least two occurrences, so every inter-occurrence pair has endpoints in different quartets. The padding diagonal differs from the two fixed matchings. The union is therefore a simple cubic graph. Inside each clause its truth, choice and padding quartets are connected. The guard shares its switch across the first clause of every guard pair and shares a helper between the two clauses of that pair. Consequently the union is connected even if the old clause incidence graph is disconnected.

Fix an assignment to all variables in the list. In each clause select any one true position, or select none. These decisions enumerate its entire fiber exactly once. If \(F\) clauses have no selection, the truth quartets contribute \(6t\) ones, choices contribute \(8t+4F\), and pads contribute \(12t\). Hence
\[
                   |z|=26t+4F .
\]
The minimum \(F\) at the fixed assignment equals its number of failed triples. Every satisfied triple can also decline a selection. If \(d_j\) of its positions are true, the exact homogeneous sum at odds \(q\), omitting the common even-site probability, is \(q^{26t}\prod_j(d_j+q^4)\). Counting at most four choices per clause includes all these extra completions.

## Conditional first-bit odds

Use Håstad's perfect-completeness E3-SAT gap with at least \(m/16\) violated old clauses on NO. Discard unused variables. Repeat the entire list 32 times when necessary to make \(32\mid m\) and give every old variable at least two occurrences. This preserves the loss fraction. Put \(r=m/32\). Print \(r\) calibration triples \((y,y,y)\) first, then replace each old triple \((a,b,c)\) by \((\neg y,a,h_j),(\neg h_j,b,c)\) with a private helper. Thus \(t=2m+r\). The first physical parity is \(1-y\). [Håstad, JACM 2001, Theorem 6.5](https://johanhastad.se/optimalinap.pdf) · [Signed switch and helper construction](sat-from-affine-observations-on-the-physical-xor-path.md#one-fixed-edge-reads-the-sat-answer)

With \(y=0\), setting every helper to zero attains loss \(r\), which the calibration forces. With \(y=1\), the minimum over helpers at each old assignment is its old loss. Indeed both guard triples can pass exactly when at least one old literal is true, and a false old triple always costs one. Selecting one true position in every satisfied triple attains these same values of \(F\). Choosing all choices one always gives a feasible word under either switch.

The correct switch has a single reference witness with \(F=0\) on YES and \(F=r\) on NO. Every incorrect switch costs at least \(4r\) extra odd parities on either promise. There are at most \(2^{4m+1}4^t\) syndromes from the old variables, switch, helpers and choices. Compare the sum of all wrong weights with that single correct witness before normalizing the physical law. Then
\[
 \frac{\Pr(\mathrm{wrong}\mid E)}{\Pr(\mathrm{correct}\mid E)}
 \le \Phi\,2^{4m+1+2t-356r}
 <2^{\,1-863m/320}<2^{-K/30}\qquad (m\ge32).
\]
Here \(E\) is the intersection of the three matchings. Even first parity is the YES answer. Odd first parity is the NO answer.

## Evidence probability and verified generation

Apply the same matchings to the unguarded old list with \(t=m\), \(K=36m\), and put \(B=G(26m)\). On YES a witness gives \(\pi(E)\ge B/\Phi\). On NO every word pays at least \(4m/16\) extra odd parities. At most \(2^{3m}4^m\) words can contribute, so \(\pi(E)<2^{-17m}B\), using \(36/200+5-356/16=-17.07\). Thus even an estimate of \(\log_2\pi(E)\) accurate to \(K/5=7.2m\) bits decides SAT, for example by comparison with \(\log_2 B-8.5m\). The computable reference and the remaining slack allow polynomial-bit rounding.

On YES compare the same high-loss numerator directly to the satisfying witness. The full target conditional gives probability at least \(1-2^{-17m}\) to a decoded old word passing the strict \(m/16\) verifier. A sampler of reverse second moment \(C=\sum_x\pi(x\mid E)^2/Q(x)\) therefore passes with probability at least \((1-2^{-17m})^2/C\). Reject incompatible words or malformed reports. A uniform polynomial-time sampler with polynomial \(C\) on YES would yield SAT in RP classically or SAT in BQP quantumly. The old loss can be verified from the truth occurrences. The same conclusion holds for a proposal on the complete physical state by reading its parities. Under the external premise \(P=\mathrm{BQP}\), the quantum algorithm would give \(P=\mathrm{NP}\). Its existence is the missing step.

## Finishing with any one of the three rounds

For any signed list of \(t\) triples, every joint word has weight at least \(26t\). Each pair of rounds contains a specified word of weight at most \(24t\).

* With the OR round omitted, set all choices and pads to zero and alternate every truth quartet. This gives weight \(6t\).
* With either fixed round omitted, begin with a coherent truth assignment, all choices one and all pads one. In each pad zero the entire retained equality pair containing port 3. The padding OR \(02\) joins the two different retained pairs. The external OR at port 3 sees a choice equal to one, and the external OR at port 1 still sees a one in the pad. This saves two ones in each of \(3t\) pads, giving \(30t-6t=24t\).

Since there are at most \(2^{3t}4^t\) joint words, the probability of satisfying the remaining round in an exact physical draw conditional on the other two is less than \(\Phi 2^{5t-178t}<2^{-172t}\). This holds for every last-round choice, all original strengths and every private order. For the special case of retaining the first two fixed rounds before testing the ORs, the larger weight gap gives the stronger exponent \(20\cdot89-5-36/200>1774\).

## Two executable full physical distributions

Let \(A\) denote the first two matchings together and \(B\) the positive OR matching. Both \(\pi(\cdot\mid A)\) and \(\pi(\cdot\mid B)\) admit exact full draws in expected polynomial bit time and deterministic relative counts. For \(B\) use the disjoint-pair sampler. For \(A\) each quartet is an independent *constraint* on four consecutive parity variables, accepting either the two alternating words or the two uniform words. Physical dependencies between these quartets still enter the sampler.

The disjoint-block sampler and its proof apply without changing the transfer calculation. For a block of \(s\) edges it sums the product of the actual marked parity tables over all allowed patterns. After merging the parent read sets, its published closed-neighborhood rate bound is
\[
 (960s^2+244s)2^{-96}+
 \frac{4s(2016s+2)+\max\{2016s,\,32J+1008s+2+2/96\}}
      {700\cdot1024 J}.
\]
The estimate uses \(aJ\kappa\le1/700\), \(a>96\) and \(\theta<\kappa/1024\). To extend it to \(s=4\), observe that the original integer coupling \(J\) is at least two. Indeed the square selector multigraph has maximum degree eight and \(N\ge144\). A uniform set of \(\lfloor N/2\rfloor\) vertices has expected crossing count divided by its size at most \(8\lceil N/2\rceil/(N-1)<6\), by summing the crossing probabilities of its nonloop edges. Hence its certified expansion \(h<6\) and \(Jh\ge6\) implies \(J\ge2\). Both branches of the displayed rate decrease in \(J\). At \(s=4,J=2\) the bound is below \(0.096<1/8\). The positive insertion recursion, exact component coins, chart selection, and full conditional completion from the disjoint-block proof therefore apply at every original strength, even to arbitrary disjoint four-edge tables at any separation. Enumerating their at most 16 local patterns has constant cost. [Parent and mark neighborhoods, sampler and counting proof](sampling-disjoint-tables-of-physical-path-parities.md#dependencies-at-arbitrary-separation) · [Four-edge implementation](../experiments/disjoint_xor_parity_blocks.py)

From the OR-only law, the probability of passing \(A\) is below \(2^{-706t}\). A word of weight \(18t\) satisfies \(B\) by choosing one endpoint from each OR, and every joint word costs at least \(8t\) more. Apply the same counting argument. From the exactly samplable \(A\) law the reverse acceptance is below \(2^{-1774t}\). For these two distributions the largest possible probability of identical full draws in any coupling is \(\pi(E)/\max\{\pi(A),\pi(B)\}<2^{-1774t}\). Their Hellinger affinity is the geometric mean of the two conditional acceptance probabilities, below \(2^{-1240t}\). Both identities follow by summing the common density on \(E\). Thus two full physical samplers can be supplied to an algorithm for the joint first bit. The cost of enforcing their intersection is exponential for rejection and for waiting for agreement.

### Hamming repairs of the incoming samples

Even a repair chosen after seeing the full draw must supply the missing odd parities. Start with an exact draw from any two rounds. Its support contains at most \(2^{18t}\) syndromes, since it includes a fixed matching with two allowed patterns per pair. It has a witness of weight at most \(24t\). Reaching the joint support after at most \(\lfloor7t/4\rfloor\) parity edits requires an initial weight of at least \(26t-7t/4=24t+t/4\). Its probability is below
\[
       \Phi\,2^{18t-89t/4}<2^{-4t}.
\]
For the two executable inputs \(A,B\), allow as many as \(\lfloor15t/2\rfloor\) edits. The required starting weight is at least \(18t+t/2\). The OR matching has \(3^{18t}<2^{29t}\) syndromes and an \(18t\)-weight witness. The fixed quartet law has \(2^{9t}\) syndromes and a \(6t\)-weight witness. Hence the success probability on either incoming law is less than \(\Phi\,2^{29t-89t/2}<2^{-15t}\). This covers all choices of which coordinates to edit, including exhaustive search for the best repair. A union bound multiplies these probabilities by the number of attempts when a fresh draw from the chosen input law is available at each attempt. Arbitrary microscopic completion preserves the syndrome obstruction.

## Executable checks

The four-edge checker rebuilds two interleaved four-edge tables from 28,874 relabeled, dispersed printed rows, with all 24 outputs per edge, and checks 29,898 actual host neighborhoods. A smaller two-copy path with all parents free exercises 12 opened-spacer coefficients, two count enclosures against separate parity-pinned sums, and six complete draws with independent literal atom-weight comparisons. [Four-edge physical checks](../experiments/check_four_edge_parity_blocks.py)

Run the checker with Python 3. To emit the actual matchings, pass `--print-guarded` and pipe a JSON list of signed triples into its standard input. The output records the old variable labels, the path length and each accepted truth-table mask in site order. The checker compared all 525,824 fixed-round words of five small formulas with their intended assignment-and-selection fibers, and all six pinned two-round transfer counts with independent enumeration. It checked 256 local helper sums. Two 32-clause fixtures with old optima zero and two have 2,340 path edges each. At the conservative test odds \(q=2^{-89}\), the floors of the base-two logarithms of the correct switch odds are 316 and 391. Four lifts to the 24 named outputs per edge reproduce the syndromes. The full physical bound uses the uniform mass comparison above. [Printer and exact controls](../experiments/three_binary_matchings_on_the_path.py)
