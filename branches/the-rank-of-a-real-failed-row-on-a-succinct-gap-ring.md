# The rank of a real failed row on a succinct gap ring

Let \(K=2^m\) and let \(z_y=C(y)\) be the truth table of a supplied Boolean circuit. There are connected proper 3-CNFs in which the **entire optimal word is independent of \(C\)**, all signed clauses are distinct, and the indices of its failed clauses in the original printing order give the ones of \(z\) followed by known padding. This holds for the raw source and both numbered printers. The source minimum is strictly greater than \(3s/32\) even if \(C\) rejects every input. The question is to return a genuine row among the first \(b\) failures, with rank counted from one.

## The literal construction

Fix a positive integer \(R\) of consecutive copies per cell group. Arrange \(L=(4K+1)R\) cells cyclically, with bits \(u_i,v_i\) at cell \(i\). The group \(g=\lfloor i/R\rfloor\) is active exactly if \(g\ge K\) or \(C(g)=1\). There are \(3K+1\) padding groups after the \(K\) circuit inputs. At every cell print the eight signed corner clauses on \((u_i,v_i,u_{i+1})\) in little-endian order. In an inactive cell replace the row forbidding \(000\) by \((\neg v_{i+1}\lor v_i\lor u_{i+1})\).

The other seven signs preserve connectivity across every edge. Every variable occurs at most sixteen times. Each changed row uses two neighboring \(v\) sites and one \(u\), which distinguishes its scope from all original scopes and identifies its cell. There are at least five cells. All signed clauses are distinct and proper, including across the wraparound.

Write \(H=\#C\). Each active cell loses one row on every word. At the all-zero word each inactive cell loses zero. Hence the absolute source optimum is \((3K+1+H)R\), attained by the same word for every \(C\). With \(s=8(4K+1)R\) this is strictly larger than \(3s/32\).

For either numbered print, choose either anchor value \(a\). Within the block for corner slot \(j\ne0\), make the relative path jump exactly once at its first negative old literal, which is true on the all-zero word. For slot zero make the jump at the first port regardless of \(C\). Use right/helper bits one, final pad zero and each optional decoration the complement of the preceding path bit. These choices depend just on the slot, port, decoration mode and \(a\). The closing rows all pass because the endpoints are opposite. At the jumping port one guard fails precisely when its old literal is false. In slot zero this happens in the active cells. Every other native row passes. Each extension of a false original clause loses at least one numbered row by the pointwise lower bound. This proves optimality of the supplied complete word as well as its circuit independence. [Literal block and lower bound](lean-pointwise-loss-for-both-five-row-printers.md)

For zero-based row labels and \(c=1,19,25\), each active cell \(i\) has exactly one failed row with label
\[
                8ci+\mathbf1_{c>1}a.
\]
Its inactive counterpart has none. Row membership and any specified literal take at most one evaluation of \(C\), including wraparound. Every optimal bit takes none. Conversely querying the first slot of any early group reveals its activation from the sign or endpoint of the first literal, including in its first numbered guard. [Programs for actual integer rows and optimal bits](../experiments/early_failed_rows_on_a_succinct_dense_ring.py)

## Sharp query prices

For this section let \(R=1\) and \(1\le b\le K\). Count queries to the early activation bits \(z\). The circuits and word above implement the same asymptotic bounds for publicly known indexed row layouts with coherent access. The entries that give an exact number of calls use the standard bit oracle for \(z\).

| Output requirement | Classical queries | Coherent queries |
| --- | --- | --- |
| Return any of the first \(b\) failures with probability at least \(2/3\) | \(\Theta(K/b)\) | \(\Theta(\sqrt{K/b})\) |
| Produce a distinguished valid label on every table with probability at least \(2/3\) | \(\Theta(K-b+1)\) | \(\Theta(\sqrt{K-b+1})\) |
| Always respect the rank when returning a label, with positive heralded success on every table | \(K-b+1\) | \(K-b+1\) |

If \(b>K\), the first padding row is always a valid answer and costs zero queries. For \(b\le K\), the first line allows an incorrect rank on the error event. Its upper bounds can always return a physically failed row, including on that event.

**Theorem 1.** With at most \(q\le K\) classical bit reads, the optimal worst-case probability of meeting the rank bound among algorithms that always return a genuine failed row is exactly
\[
            1-\frac{\binom{K-b}{q}}{\binom Kq}.
\]
Read a uniformly random \(q\)-subset of the early positions. Return its earliest one if any, or the first padding row otherwise. If the table has fewer than \(b\) ones, every possible output meets the rank bound. Otherwise success is exactly hitting the first \(b\) ones. For the converse put a uniform \(b\)-subset of ones in the early table. Before the first hit the transcript agrees with all zero. On that transcript a sound algorithm returns padding. For each fixing of its coins, at most \(q\) different positions on this path can hit the hidden subset. This proves the upper bound including adaptive and repeated reads.

Allowing an unverified output still costs \(\Omega(K/b)\) classical or \(\Omega(\sqrt{K/b})\) coherent queries at bounded error. Classify the output according to whether it is in the early part. The all-zero table requires padding and every weight-\(b\) table requires early output. For the classical lower bound couple a uniform weight-\(b\) input to the all-zero run. For the quantum bound use the star with one center at zero and leaves all weight-\(b\) words. Its adjacency block has norm \(\sqrt{\binom Kb}\). The submatrix for query coordinate \(i\) has norm \(\sqrt{\binom{K-1}{b-1}}\). The positive adversary bound gives their ratio up to the constant for error \(1/3\). [Spectral adversary theorem](https://arxiv.org/abs/quant-ph/0611054)

For the coherent upper bound, address \(M=2^{\lceil\log_2(8K/b)\rceil}\) sampled early positions by a random affine map from \(\mathbb F_2^{\log_2 M}\) to \(\mathbb F_2^m\). Distinct sample indices have independent uniform images. When there are at least \(b\) marked positions, the number of samples among the first \(b\) has mean at least eight and variance at most its mean. The probability of missing them all is at most \(1/8\). Apply bounded-error quantum minimum finding to the \(M\) sampled values, ranking marked positions by their true address and putting unmarked positions last. Verify the returned mark and otherwise use the first padding row. With fewer than \(b\) early marks every genuine output meets the bound. When there are at least \(b\), amplifying minimum finding to error at most \(1/8\) gives total error at most \(1/4\). It uses \(O(\sqrt M)\) oracle calls. The sample list is computed coherently from its binary matrix and shift, requiring only polynomial overhead in \(m\) per query and polynomial initialization in \(m\). [Dürr and Høyer, quantum minimum finding, 1996](https://arxiv.org/abs/quant-ph/9607014)

**Theorem 2.** The middle line of the table already holds if the algorithm need only choose the bit “early or padding” with a \(2/3\) canonical probability on each table, while still returning an admissible label with probability \(2/3\). On the all-zero input the distinguished bit is padding. On every input of weight at least \(b\) it is early. Choose a maximum-weight table \(x\) with distinguished bit padding. It has weight at most \(b-1\). Every one of its at least \(K-b+1\) zero positions is sensitive, since adding a one makes the distinguished bit early. Coin coupling on this star costs a classical query with probability at least \(1/3\) on each coordinate. The same star's quantum adversary norm is at least \(\sqrt{K-b+1}\) and its single-query masks have norm one.

Conversely, inspect just the first \(K-b+1\) fixed positions, and return their earliest mark or the first padding row. If the fixed prefix is empty of marks, then at most \(b-1\) early marks remain. If it has a mark, its first mark is the first global failure. This is a deterministic canonical choice. Quantum minimum finding computes it with bounded error in \(O(\sqrt{K-b+1})\) queries. Its proposed row can again be checked for physical failure.

**Theorem 3.** The last line of the table holds even if success may be arbitrarily small and the algorithm may explicitly report failure. On all zero it must sometimes produce a padding row. At any fixed time \(q\) by which this has positive probability, defer measurements and project the final pure state onto the subspace recording a padding output by that time. Take its inner product with the normalized projected all-zero state. This gives a complex multilinear oracle amplitude of degree at most \(q\). Its value on zero is nonzero. On every input of weight at least \(b\) it vanishes because padding cannot be an admissible answer. Averaging over each Hamming layer gives a univariate polynomial of degree at most \(q\), using \(\mathbb E[x_S\mid |x|=h]=\binom h{|S|}/\binom K{|S|}\). Its \(K-b+1\) distinct roots \(b,\ldots,K\) imply \(q\ge K-b+1\). The fixed classical prefix procedure attains this price with certainty. The same argument excludes any earlier positive-probability answer at zero for a variable-time exact procedure. [Quantum query amplitudes as polynomials](https://doi.org/10.1145/502090.502097)

The lower bounds above concern black-box access to the input table. When the indexer's circuit description is available, a large value of \(K\) alone gives no running-time lower bound. The ordinary coherent upper bound, including its polylogarithmic addressing overhead, also works for general succinct row and word circuits on an ordered universe of \(N\) labels with at least \(b\) genuine failures. Embed the labels in the next power-of-two range and treat surplus addresses as unmarked. The cost becomes \(O(\sqrt{N/b})\) queries. A fixed genuine fallback is available on the displayed ring. On general inputs a failed search may report failure.

## Reproduction

    python3 -B experiments/check_early_failed_rows_on_a_succinct_dense_ring.py

The checker reads the integer clauses and complete words at both anchors, enumerates finite sample menus and rank budgets, compares the root count with a literal prefix test, and verifies pairwise independence and the single-query restrictions in the adversary. [Finite controls](../experiments/check_early_failed_rows_on_a_succinct_dense_ring.py)
