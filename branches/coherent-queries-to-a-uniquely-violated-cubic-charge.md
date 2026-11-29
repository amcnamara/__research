# Coherent queries to a uniquely violated cubic charge

On a connected cubic expander with \(n\) vertices, locating the unique violated vertex takes \(\Theta(\sqrt n)\) coherent edge-bit queries. The lower holds for average bounded-error success under a uniform hidden vertex and a uniform word in its edge fiber. Earlier deterministic and randomized classical reads on this same distribution cost \(\Omega(n)\). On \(K_4\) the exact optimal vertex-identification probabilities at zero, one, two and three coherent queries are respectively \(1/4,1/4,3/4,1\). [Classical distribution and scope](randomized-query-lower-bounds-for-bounded-witness-relations.md)

We also give the cost when each edge bit is the parity of \(w\) independently addressed bits. At any odd number \(k\) of defects take the uniform \(k\)-element defect set and then the uniform complete raw word in its fiber. For \(w\ge2\), returning a failed vertex **and all three incident \(w\)-bit words** has bounded-error mean query complexity \(\Theta_h(w\sqrt{n/k})\) on this law, where \(h>0\) is a uniform lower bound on edge expansion. For the unique layer, \(w=1\) has the same order with or without its three local bits. The oracle permits a superposition of addresses. An ordinary input-independent computation can be freely interleaved with calls.

## A polynomial that vanishes at the missing layer

Let the edge incidence map over the binary field be \(B\), the odd charge vector be \(\alpha\), and the defect set of edge word \(b\) be \(D=\alpha+Bb\). Every odd set occurs with the same number of edge words. In a \(T\)-query quantum algorithm, the probability of output \(i\) is a real multilinear polynomial in the raw bits of degree at most \(2T\). This holds for bounded-query measurements by deferring observations and allowing internal randomness. The amplitudes before the final measurement have degree at most \(T\). If the required output includes private bits, group its probabilities by the reported vertex. Invalid or missing outputs may be discarded. [Beals, Buhrman, Cleve, Mosca and de Wolf, polynomial method](https://arxiv.org/abs/quant-ph/9802049)

Expand each vertex probability in the sign characters of the raw word. Conditional on the \(w\)-bit block parities, a character has mean zero unless its support in each block is either empty or the whole block. There are at most \(\lfloor 2T/w\rfloor\) whole blocks in a surviving character. Conditional further on \(D\), an edge character indexed by \(F\) has mean zero unless \(F\) is a cut, since the differences of words in the fiber form the cycle space, orthogonal to the cut space. For \(F=\partial S\), its conditional value is
\[
                     (-1)^{\alpha(S)}(-1)^{|S\cap D|}.
\]
The two shores give the same answer on every odd \(D\) since \(\alpha\) is odd. Choose the smaller shore separately for each cut. If \(|\partial S|\ge h|S|\) on the smaller shore, each averaged vertex probability has a polynomial extension \(a_i(y)\) in the defect indicators \(y\) of degree at most \(\lfloor 2T/(hw)\rfloor\). The extension represents the probability on odd words. Its even-word values need no probabilistic interpretation.

Form \(P(y)=\sum_i y_i a_i(y)\), reducing repeated indicator factors on the binary cube. On every odd word it is the probability of naming a member of the defect set, in \([0,1]\). Its value at the formal all-zero word is zero, for **any** of the chosen extensions. Let \(p(k)\) be the average of this multilinear polynomial over words of weight \(k\). A squarefree monomial of order \(j\) averages to \((k)_{\underline j}/(n)_{\underline j}\). Thus \(p\) is an ordinary real polynomial of degree
\[
                             d\le\lfloor 2T/(hw)\rfloor+1.
\]
We have \(p(0)=0\), \(0\le p(k)\le1\) at all odd \(1\le k<n\), and \(p(k)\) is the algorithm's actual average vertex success at each such \(k\). In particular the physical bounds at other odd sizes hold even when the algorithm claims correctness only at one size.

On \([0,n-1]\) write \(M=\max|p|\) and \(a=2d^2/(n-1)\). The classical Markov polynomial inequality on this interval gives \(\max|p'|\le aM\). Every point is within one of the grid \(\{0,1,3,\ldots,n-1\}\), with \(|p|\le1\) there. When \(a<1\), this gives \(M\le1/(1-a)\). Comparing with zero then gives \(p(k)\le ka/(1-a)\). The rearranged conclusion also holds if \(a\ge1\). At success \(p_k\) on an odd layer we have the finite bound
\[
       \big(\lfloor 2T/(hw)\rfloor+1\big)^2
           \ \ge\ \frac{n-1}{2}\frac{p_k}{k+p_k}.
\]
This supplies \(\Omega(h w\sqrt{n/k})\) when \(n/k\) is sufficiently large. A solver on the unique layer with variable query count and mean \(A\) can be capped after \(\lfloor 12A\rfloor\) calls, losing at most \(1/12\) average success. The same argument works at each fixed odd layer.

## Reporting the incident bits on a dense layer

Let \(m=\lfloor w/2\rfloor\). Sample a raw base word from the desired layer independently of a uniform \(m\)-bit string \(z\). At positions \(2j,2j+1\) of **every** block XOR the same \(z_j\). Each block parity is conserved. For every fixed \(z\) this translation preserves the uniform complete-word law on that layer. The base word is available to the reduction. A query to the translated word needs at most one coherent query to \(z\), with the public base values applied reversibly. Positions outside these pairs have a public response. A query branch may use an invariant \(\lvert+\rangle\) answer qubit there.

Any correct full name reports a whole block. Compare it to the corresponding base block to recover every bit of \(z\), even when the algorithm chooses its vertex adaptively. Its output computes the parity of \(z\) with at least the original average success. At fewer than \(m/2\) queries the output probability polynomial is orthogonal to that parity on the uniform cube, giving success \(1/2\). Capping a \(2/3\)-successful mean-cost algorithm as above leaves success above \(1/2\). This yields \(\Omega(w)\) for \(w\ge2\). Together with the grid estimate it proves the named lower on every odd layer, including those with many defects.

For the upper, a marked-vertex phase oracle computes the three incident parities using \(O(w)\) raw queries. Quantum search with an unknown positive marked count takes \(O(\sqrt{n/k})\) expected predicate calls on the \(k\)-layer. Read the three incident blocks and verify the output. On the unique layer these reads add \(3w\) to the same bound. The unaugmented full names have intrinsic width \(3w\) and the multiplicity can reach \(n-1\) on a single table. [Boyer, Brassard, Høyer and Tapp, quantum search](https://arxiv.org/abs/quant-ph/9605034) · [Named verify-and-project relation](optimal-query-lower-bounds-for-bounded-witness-relations.md)

## Exact coherent read curve on the simple four-vertex graph

For a \(T\)-query algorithm write its final pure state as \(\psi_b=\sum_{|F|\le T}(-1)^{b(F)}\eta_F\). Parseval and normalization on all edge words give \(\sum_F\|\eta_F\|^2=1\). Averaging over the cycle fiber of the hidden vertex removes all cross terms between different cosets modulo the cut space. In one coset there are at most \(m_T\) supports of size at most \(T\), where \(m_T\) is the maximum such count in any coset. If \(M_i\) is the final POVM element for vertex \(i\), Cauchy–Schwarz bounds the squared norm of the signed sum of \(M_i^{1/2}\eta_F\) in a coset by \(m_T\) times the sum of their squared norms. Sum over cosets and average over the uniform hidden vertex. Using \(\sum_i M_i\le I\) gives
\[
                         \Pr(\text{correct vertex})\le m_T/n .
\]
This includes adaptive circuits and arbitrary workspace. The full-table Parseval sum uses the normalized circuit on all raw words even though it is tested only at a unique defect.

In \(K_4\) the minimum nonempty cut has size three, so \(m_0=m_1=1\). At radius two, one coset has one support and seven cosets have three supports each. There are six single-edge cosets, each also containing the other two edges of either endpoint star, taken together as a two-edge set. The last coset holds the three perfect matchings. This bounds success by \(3/4\) at two queries.

For attainment start in a uniform superposition over those three perfect matchings. Two phase queries supply the sign of the two edge bits in the selected matching. For matching \(M_j\), let \(S_j\) be the two vertices of its pair containing vertex zero. Its complement as an *edge set* is \(\partial S_j\). Correct the known charge sign \((-1)^{\alpha(S_j)}\). Up to a common phase the three coordinates are \((-1)^{1_{\{r\in S_j\}}}/\sqrt3\). The resulting four possible states \(u_r\) have pairwise inner products \(-1/3\), with \(\sum_r |u_r\rangle\langle u_r|=(4/3)I\). The POVM with elements \(3|u_r\rangle\langle u_r|/4\) succeeds with probability \(3/4\) at each true edge word. A uniformly blind guess attains \(1/4\) at zero or one query. At three queries, phase each vertex by the three incident bits and its charge, then apply one Grover diffusion from the uniform state. With one defect among four this returns it exactly. These probabilities identify the vertex alone.

## Reproduction

The exact checker averaged 49,664 character/fiber pairs, including supports missing one member of a parity block. It compared 160 odd-layer probabilities of rational coherent circuits with the algebraic extension and verified 80 formal zero and degree conditions. The matching POVM and exact Grover output passed on 256 charge/word pairs, and 2,168 valid names recovered the shared report bits. The two-repetition fiber test enumerates all 4,096 raw words. [Checker](../experiments/check_coherent_search_for_a_cubic_parity_defect.py)

    python3 -B experiments/check_coherent_search_for_a_cubic_parity_defect.py

The coherent oracle is supplied as a query operation. The bounds measure uses of that operation. Efficiently constructing the state or oracle of a succinctly encoded hard ordinary input is a separate computational problem.
