# Exact local Gibbs views on a succinct counting ring

Supply a Boolean circuit \(C\) on \(m\) bits, the tag-and-address construction of the signed packet ring, and one of the three printers. Put \(K=2^m\), \(H=\#C\) and \(L=4K\). The row-indexing algorithm, the succinct optimal word, and the physical activity \(t=2^{-256}\) are public. In this family the probability of **any specified polynomial list of physical bits** is computable exactly in deterministic polynomial time. A uniformly hidden address changes the complexity. A factor-two estimate of the probability of one explicit test on \(O(m+1)\) old data triples at that address decides CircuitSAT. The complete connected instances always have source loss above the original \(3/32\) cutoff. [Ring, literal addresses and partition identity](succinct-circuit-acceptance-in-the-full-native-partition.md)

## Exact named observations

Let \(W(z)\) be the local weight of the literal truth triple \(z\) at a fixed anchor, with the raw weight \(W(000)=t\) and other raw weights one. Use \(r(z)=W(z\oplus1)/W(z)\), where the first site is the low bit, and \(R=8^{-1}\sum_z r(z)\). After summing the private bits, the shared native anchor is fair. Every connector bit \(e_i\) is fair. The old triples \(z_i=(u_i,v_i,w_i)\), the connector bits and the anchor are mutually independent, with triple law
\[
       A(z)=1/8\quad\text{on an active cell},\qquad
       I(z)=r(z)/(8R)\quad\text{on an inactive cell}.
\]
For fixed old bits and anchor, the private blocks are independent. The distribution of one complete private word \(h\) on a block with signed truth triple \(\tau\) is \(t^{V(\tau,a,h)}/W(\tau)\). These statements follow by contracting each complete eight-corner bridge to the same constant and each inactive data packet to that constant times \(r(z)\). The physical pins may cross packet boundaries and may leave every old bit and the common anchor free.

**Theorem 1.** For any \(b\) named bit-value observations, their joint probability can be computed as a rational using time polynomial in \(b,m,|C|\). The numerator and denominator require \(O(b+1)\) bits at fixed rational activity. There is a consistent exact sampler for a transcript of \(b\) adaptively addressed bits with expected polynomial running time.

For each observed private block, sum \(t^{V(\tau,a,h)}\) over the private words consistent with its pins and divide by \(W(\tau)\). This uses at most \(2^{13}\) words per truth triple and anchor, independent of the succinct input. Mark the cells containing old or private pins. For each observed bridge block also mark its successor and the edge to that successor. For fixed anchor and fixed boundary bits \(u_i=p,u_{i+1}=q\), compute the local matrix entry by summing over \(v_i,w_i,e_i\). Multiply the old triple probability, the fair connector probability, the old pin indicators and the conditional private factors in that cell. At most \(2b\) cells need such a matrix.

If the marked edges are a union of paths, multiply along each component in its cyclic order. Sum its first boundary bit. At the terminal cell the matrix is independent of its successor, so take either one of its two identical columns. An isolated marked vertex is a one-cell path. If every edge is marked, take the trace around the entire cycle, whose length in this case is at most \(b\). Multiply the path contributions and average over the common anchor with its observation indicator. Every other unobserved cell sums to one. The factors belong to a finite set of rationals at fixed activity. A common denominator raised to \(O(b)\) suffices throughout, and the nonnegative numerators of probabilities have the same bit-length bound. The ordered addresses cost \(O(m+\log(b+1))\) bits apiece. [Sparse transfer implementation](../experiments/local_views_of_succinct_packet_rings.py)

To draw the next bit at an adaptive address, divide the joint mass with that bit set to one by the recorded prefix mass. A uniform integer below its denominator gives the exact Bernoulli draw with an expected polynomial number of fair random bits. Cache previously returned bits. The chain rule proves consistency with a single full Gibbs word. For a deterministic observer whose next address depends on the prefix, its transcript has the joint probability of the resulting pins. A randomized observer may first condition on its coins.

There is also an information bound on printing a short description of an entire typical word. The \(L\) fair connectors and the \(3(3K+H)\) fair bits of the active triples are independent, together with the fair anchor when present. Consequently a set of deterministic descriptions of length at most \(D\), each decoding to a single full word, has target mass at most
\[
 \min\{1,\ 2^{D+1-L-3(3K+H)-\mathbf1_{\rm native}}\}.
\]
Any output supported there is at least one minus this bound away in total variation. The adaptive sampler consumes fresh random bits as its requested transcript grows.

## A test at one uniformly chosen circuit input

Choose \(d\ge1\) and append \(\lceil\log_2 d\rceil\) unused bits to \(C\). In the fourth tag of the resulting ring, the first \(d\) cells with prefix \(y\) all have activity determined by \(C(y)\). Their old data triples in **one physical word** are independent given \(y\), even with the bridges, anchors and helpers free. Choose \(y\) uniformly. Given the \(d\) observed triples \(z_1,\dots,z_d\), accept when \(\prod_j r(z_j)<1\), reject when the product exceeds one, and toss a fair coin on equality.

**Theorem 2.** The test accepts at every active address with probability \(1/2\). Among all randomized functions of those \(d\) data triples with active acceptance at least \(1/2\), it attains the least inactive probability \(\alpha_d\). In particular
\[
 \alpha_d=\frac1{2R^d}\mathbb E_{A^d}
       \left[2^{-\left|\sum_{j=1}^d\log_2 r(z_j)\right|}\right]
       \le \frac1{2R^d}.
\]
Indeed, flipping the first bit of every observed triple inverts the product and preserves the uniform active distribution. This gives exactly half power, including the tie coin. The density of the inactive law relative to the active law is \(\prod_jr(z_j)/R^d\). Placing the acceptance mass on its lowest values minimizes inactive probability by exchanging any reversed pair. Summing contributions in reciprocal pairs gives the identity. The comparison can use rational arithmetic throughout. The optimality concerns the \(d\) data triples at the chosen address.

The probability averaged over the address is
\[
            p_C=(1-H/K)\alpha_d+(H/K)/2 .
\]
Take the first \(d\) with \(R^d\ge 16K\). It is found by comparing positive integer powers, has size \(O(m+1)\), and uses a ring index only \(O(\log(m+2))\) bits longer. If \(H=0\), then \(p_C\le1/(32K)\). If \(H>0\), then \(p_C\ge1/(2K)\). A factor-two estimate thus separates the cases, for example at threshold \(1/(4K)\). A uniform quantum estimator with this guarantee on **every** succinct input circuit in polynomial time would put CircuitSAT in BQP. Together with the external premise \(\mathrm P=\mathrm{BQP}\), that would give \(\mathrm P=\mathrm{NP}\). The missing step is computing this relative estimate for the address average. A single trial of the event can already be sampled in expected polynomial time by Theorem 1.

At a fixed known address its test probability can also be computed exactly in polynomial time for any \(d\) written in unary. Group words by their eight symbol counts, giving \(\binom{d+7}{7}\) terms with multinomial weights and one rational comparison per term. Thus the cost of averaging over \(2^m\) possible circuit inputs survives access to exact local evidence, samples, and the exact probability of the test at each individual address.

## Reproduction

    python3 -B experiments/check_local_views_of_succinct_packet_rings.py

The checker compares the sparse algorithm with full finite-cycle contraction, including wraparound and all-edge evidence. It also scores complete atoms against their actual signed clauses, reads adaptively at up to 512 address bits, directly sorts every observed word through three replicas to check the finite optimal test, and compares physical two-triple probabilities in a replicated circuit ring. [Independent finite controls](../experiments/check_local_views_of_succinct_packet_rings.py)
