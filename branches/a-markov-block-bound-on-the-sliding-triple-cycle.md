# Raw Fourier degree on a cycle of overlapping positive triples

Let \(V=\sum_i F_i\) count the all-zero triples starting at the \(n\) sites of a cycle. The passing event is \(V<3n/32\). A normalized amplitude on the \(n\) individual bits has degree at most \(d\) when its expansion in the Walsh basis has support only on sets of size at most \(d\). Its squared amplitudes are the source-word probabilities. With \(g=3/32\), two explicit certificates give the following conclusions for all sufficiently large \(n\).

- Every amplitude of degree at most \(67n/50000\) passes with probability \(\exp[-\Omega(n)]\) or less.
- There are real amplitudes of degree at most \(\lfloor n/600\rfloor\) that pass with probability \(1-\exp[-\Omega(n)]\) or greater.

## A four-site lower bound

Write \(K_i=(I-X_i)/2\) for the one-site Fourier-degree operator and \(K=\sum_i K_i\). Set \(u=1/4\), \(d_0=67/50000\), and \(A_i=K_i+K_{i+1}+K_{i+2}+uF_i\). On four sites the matrix \(A_1+A_2-(2ug+6d_0)I\) is positive definite. The attached checker eliminates its 16 coordinates using rational arithmetic. Before the shift the diagonal is \(3+u(F_1+F_2)\). Entries for single-bit flips have values \(-1/2,-1,-1,-1/2\) in site order. All 16 pivots are positive.

The smallest eigenvalue of the shifted four-site matrix is a fixed \(\rho>0\). Summing its translates gives \(6K+2uV\ge n(2ug+6d_0+\rho)I\). Thus on the subspace of raw degree at most \((d_0+\rho/12)n\), the compression of \(V\) is bounded below by \(n(g+\rho/(4u))I\). The positive operator \(nI-V\) raises raw degree by at most three because each local loss is a cubic polynomial. Starting at degree at most \(d_0 n\), take \(m=\lfloor\rho n/36\rfloor\) successive applications. Each step has norm at most \(n(1-g-\rho/(4u))\) on these inputs, by compressing the positive operator to the larger subspace containing both input and output. On passing words \((nI-V)^m\) has eigenvalues at least \([n(1-g)]^m\). The squared norm comparison proves the exponential upper bound.

## A Markov construction with explicit seams

Take a stationary two-state chain with \(p=\Pr(0)=927/2000\), \(a=\Pr(0\mid0)=4497/10000\), and \(b=\Pr(0\mid1)=p(1-a)/(1-p)\). Partition the cycle into independent blocks of lengths 512 or 513. Every sufficiently large cycle has such a partition. The amplitude on each block is the positive square root of the probability of its complete Markov word.

An internal triple fails with probability \(pa^2\). Each of the two triples crossing a block boundary fails with probability \(p^2a\), since a single bit in one block is independent of the adjacent pair in the other. The total expected loss per site is at most

\[
pa^2+\frac{2}{512}(p^2a-pa^2)
=\frac{479973799503}{5120000000000}<g.
\]

Set \(B=\sqrt{ab}+\sqrt{(1-a)(1-b)}\le1\). The expectation of \(X_i\) is the sum, over complete block words, of the square roots of the probabilities of a word and its \(i\)-flipped partner multiplied together. Conditional on the central bit, the two neighboring chains are independent and the reversed transition matrix equals the forward matrix. Summing the tails leaves \(2\sqrt{p(1-p)}B^2\) at an interior site and \(2\sqrt{p(1-p)}B\) at an endpoint. Thus the expected degree per site is at most \(1/2-\sqrt{p(1-p)}B^2<1/600\). Rounding each positive square root down to a multiple of \(10^{-12}\) certifies the strict inequality.

In the computational basis the blocks are independent, and changing a block changes at most 515 triple losses. Bounded differences therefore gives exponentially small probability for \(V\ge gn\). In the Fourier basis the block degrees are independent random variables taking values in \([0,513]\). Their sum exceeds \(\lfloor n/600\rfloor\) with exponentially small probability by Hoeffding's inequality. Project onto the remaining Fourier degrees and normalize. This changes the probability of any computational measurement event by at most the square root of the discarded Fourier mass, which is still exponentially small. The projection is real and gives the stated hard-degree amplitude.

These bounds concern the verified source-word event. They give a bracket for the required degree and leave room for sharper bounds from larger local matrices and longer-memory source laws. [Rational certificates and literal block checks](../experiments/check_sliding_triple_markov_bound.py)
