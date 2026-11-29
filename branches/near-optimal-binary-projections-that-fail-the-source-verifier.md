# Near-optimal binary projections can fail the original SAT verifier

For every fixed incidence girth \(g\), there are connected satisfiable proper linear three-literal sources on \(n\) variables with the following property. Order the variables in any way, delete the earliest literal in each clause, and change the deletion arbitrarily in \(a\) clauses. **Every word within \(b\) losses of the minimum of this binary formula still fails the original strict \(3s/32\) verifier after \(n/192\) informed bit edits**, provided \(a+b\le s/2^{19}\). Here \(s=2^{25}n\) and the occurrence degree is the fixed constant \(3\cdot 2^{25}\). The choice of ordering, exceptional rows, optimizer and edits may use the entire signed input and a perfect source witness.

Two explicit dense examples allow an exhaustive check against every ordering. On 13 variables, all 14 words that pass the original verifier lose at least 58 binary clauses. An available word loses 52 in any ordering. On 17 variables the corresponding counts are 154 passing words, a floor of 132 and an available score of 119. All scopes in each example are distinct. The high-girth result uses a different host.

The earlier hard-family construction priced a *perfect* binary certificate. Here the original verifier rejects even a global optimum of the binary objective. These planted examples also admit a polynomial-time exact source witness from their signs. The original hard-promise witness problem remains open. [Earlier hard-family reduction](high-girth-hard-sources-without-ordered-binary-certificates.md) · [Original verifier and physical target](sat-loss-at-five-row-private-junctions.md)

## How many projections an ordering can choose

Let \(V(x)\) be the number of false original clauses and \(B_\pi(x)\) the number of false retained pairs under order \(\pi\). Put an edge between any two variables in a common clause. Orient each edge from earlier to later. Its orientation determines which literal is deleted in every row. An acyclic orientation is determined by its outdegree vector. Indeed, two orientations with identical outdegrees would have equal indegree and outdegree at each vertex on their differing edges when directed according to the first orientation. Any such nonempty graph contains a directed cycle. Thus a host with degrees \(d_i\) in this simple graph gives at most
\[
              \prod_i(d_i+1)\le(1+6s/n)^n
\]
distinct orientations, by the arithmetic-geometric mean inequality and \(\sum d_i\le6s\). This counts all priorities before revealing signs.

As a first control, independently forbid one uniform odd corner \(001,010,100,111\) in each original row, where a one denotes a negative literal. Zero satisfies every clause. For each fixed order and word, the retained pair has independent fair signs, hence \(B_\pi(x)\) has law \({\rm Bin}(s,1/4)\). Markov's inequality applied to \(2^{-B_\pi(x)}\) gives
\[
       \Pr[\exists\,\pi,x:\ B_\pi(x)\le s/8]\le
       [\,2(1+6L)\,2^{L/8}(7/8)^L\,]^n <2^{-5n},
       \qquad L=s/n=256.
\]
On the resulting signing even \(s/32\) exceptional deletions leave binary loss strictly above \(3s/32\). More generally, for fixed \(\epsilon>0\) the uniform bound with threshold \((1/4-\epsilon)s\) follows at sufficiently large fixed \(L\) from the binomial upper bound \(e^{-2\epsilon^2s}\). Every fixed projected formula has mean loss \(s/4\) on a fair word, giving the matching limiting upper bound. A binary score floor alone leaves open which original words its minimizers return.

## A signing that prices actual source passage

Give the all-negative row probability \(1/6\), and each of the three rows with one negative literal probability \(5/18\), independently across clauses. The all-ones word loses exactly \(D\) rows in the original formula and in **every** binary projection, for \(D\) the number of all-negative rows. Hoeffding's inequality gives \(D\ge5s/32\) except with probability at most \(\exp(-2s/96^2)\).

For a fixed order and word, let \(h\) be the number of retained pairs touching a zero. Each such row contributes \(-1,0,1\) to \(B_\pi(x)-D\) with probabilities \(1/6,5/9,5/18\). All other rows contribute zero. The exponential moment at \(3/4\) of a contributing row is \(71/72\). Independence and Markov's inequality therefore give
\[
   \Pr[B_\pi(x)-D\le h/64]\le[(4/3)^{1/64}(71/72)]^h\le e^{-h/128}.
\]
Here \(\log(4/3)<1/3\) and \(1/72-1/192>1/128\). These probabilities compare scores from the same signing.

Choose \(L=2^{25}\) independent permutation layers. Each contributes the \(n\) scopes \((i,\pi(i),\sigma(i))\) for two independent uniform permutations. With probability tending to one, every set \(Z\) of fractional size \(z\ge1/64\) contains at least two ports in at least \(z^2s/2\) rows. To see this, count only \(i\in Z\) with \(\pi(i)\in Z\). For one layer the count \(J\) satisfies \(\mathbb E2^{-J}\le(1-z/2)^{zn}\). Sampling \(zn\) entries without replacement from a population with weight \(1/2\) on \(Z\) gives this inequality by the elementary symmetric mean bound. Multiplying over layers, the probability of a total below \(z^2s/2\) is at most \(\exp[-(1-\log 2)z^2s/2]\). Summing over the \(2^n\) sets gives \(o(1)\) at the stated density.

For fixed \(g,L\), connectivity has probability tending to one and incidence girth greater than \(\max(g,4)\) has positive limiting probability in this same permutation model. The short-cycle factorial moment argument allows every fixed number of labeled layers. Intersect these events with the expansion event. Girth greater than four guarantees three distinct sites per row and at most one common site per pair of rows. Every site has degree \(3L\). [Permutation-lift and short-cycle proof](high-girth-hard-sources-without-ordered-binary-certificates.md#a-fixed-guard-with-a-linear-ordering-cost)

In such a host every order has \(h\ge s/8192\) for a word with at least \(n/64\) zeros. The probability that its binary excess is at most \(s/2^{19}\) is bounded by \(e^{-32n}\). The number of order/word pairs needed for a union bound is at most \([2(1+6L)]^n<2^{29n}\). Fix a signing that also has \(D\ge5s/32\). Changing \(a\) rows can lower the candidate score by at most \(a\), while the available score \(D\) stays exactly the same. Every \(b\)-suboptimal candidate under \(a+b\le s/2^{19}\) therefore has fewer than \(n/64\) zeros. Each bit can change at most \(3L\) original losses. Its raw score exceeds \(5s/32-3s/64=7s/64\), and another \(n/192\) edits leave it above \(3s/32\). The comparison to a common word also holds for any word-dependent choice or average of the globally ordered scores on this host.

## A growing family from one finite block

For a fixed \(g\), find one block with the proved finite properties by exhaustive search over sizes, hosts, signs, orders and words. Take \(s_0\ge2^{28}\) rows and \(n_0\) sites in this block. This terminating precomputation can be very large. Print \(m\) copies and move one designated clause port in each copy to the corresponding variable in the next copy around a ring. All degrees and the odd signing survive. Removing the chosen edge leaves each block connected. A bridge in its bipartite incidence graph would give a component in which the difference of the two degree sums is \(\pm1\), although every vertex degree is divisible by three. A simple cycle using new edges traverses the blocks through paths between the former endpoints of the removed edge. Each such path together with the removed edge is an old cycle, preserving the requested girth.

Write \(s=ms_0\), \(n=mn_0\). On a fixed order, the optimum of the disjoint union is the sum of the local optima. Moving the ports changes any word's binary score by at most \(m\), and changing \(a\) deletions by at most \(a\). A \(b\)-suboptimal word on the resulting instance thus has sum of excesses above the unstitched block optima at most \(2m+2a+b\). Every block with at least \(n_0/64\) zeros contributes more than \(s_0/2^{19}\) to this sum. If \(2a+b\le s/2^{24}\), fewer than \(m/16\) blocks can have that many zeros. All remaining blocks have original loss above \(7s_0/64\). After stitching and a further \(n/512\) bit edits the loss exceeds
\[
               (15/16)(7/64)s-m-3s/512>3s/32 .
\]
This gives a deterministic linear-time printer after fixed-girth precomputation.

For either microscopic printer the target probability of original verifier passage exceeds \(1-2^{-18s}\). A proposal supported on the described near-optimal words followed by the allowed edits gives this event probability zero, hence has infinite reverse second moment even with arbitrary private completion. For a fair independent source word, \(V\) has mean \(s/8\) and each bit changes \(V\) by at most \(3s/n\). The bounded-differences inequality gives pass probability at most \(e^{-n/4608}\), or \(e^{-n/18432}\) if this fallback also receives \(n/192\) informed edits. With \(T\) such fallback candidates an informed selector has full reverse moment at least \((1-2^{-18s})^2e^{n/18432}/T\), by Cauchy–Schwarz on passage. Dependence between candidates is allowed. Averaging consistent uniform sign changes gives the same worst-signing bound for candidates whose joint source proposals are blind to those changes before selection.

## Finite witnesses and constructive controls

For \(n=13,17\), take every three-element subset of \(\mathbb Z/n\) once. In lexicographic order visit the triples \((0,j,k)\) with \(0<j<k<n\), skipping an already visited translation orbit. A digit from 0 through 2 chooses the unique negative port in that cyclic port order. Digit 3 makes all three literals negative. Translate the signed row around its orbit. The digit strings are respectively \(\mathtt{2112312020303200030211}\) and \(\mathtt{1132202100022310032303012230201100202130}\).

For a fixed word, an original false row always contributes one binary loss. Among the other rows, a loss occurs exactly when the unique true literal is earliest. For remaining set \(S\), let \(c_v(S)\) count the rows with unique true literal at \(v\) and both peers in \(S\). The additional optimum over orderings satisfies \(F(\varnothing)=0\) and \(F(S)=\min_{v\in S}[c_v(S)+F(S\setminus\{v\})]\). The checker tabulates all original losses with a subset sum transform, applies this recurrence to every passing translation orbit, recovers an attaining order, and checks its literal pairs directly. Independent brute force checks 12,816 order/word choices, including repeated clauses.

| Variables | Original rows | Passing words | Passing translation orbits | Best binary score on any pass | All-ones binary score |
|---:|---:|---:|---:|---:|---:|
| 13 | 286 | 14 | 2 | 58 | 52 |
| 17 | 680 | 154 | 10 | 132 | 119 |

On the repeated-scope Fano plane, print each single-negative type five times and the all-negative type three times on each of its seven triples. A retained pair costs three on \(11\) and five otherwise. Every site except the globally earliest appears in a retained pair, since each pair of sites belongs to a triple. The only two minimizers have original losses 21 and 12 out of 126, both above the strict cutoff. Equal multiplicities for the four odd types instead give a constant binary score, including on the perfect source word. The checker exhausts all 645,120 order/word combinations for the biased comparator. On the earlier linear 31-site example there *is* an order giving a specified source word just eight binary losses out of 155. Its binary optimizers therefore pass the original verifier.

The full signs give a constructive control on every example here, even after consistent variable sign changes and relabeling. Solve \(\bigoplus_{v\in C}x_v=1\oplus\bigoplus_{\ell\in C}{\bf1}_{\ell<0}\) over \(\mathbb F_2\). Every row then has an odd number of true literals. A related control on any proper signed input allows each row to choose independently between one order and its reverse. The two available pairs cover all three literals, so the best per-row binary loss for each word is exactly its original loss. Optimizing these unrestricted row choices and the word together contains the original hard promise. Earlier planted-SAT research studied parity-completable and deceptively biased sign distributions. The simultaneous quantifier over all global orders and the verifier estimates above use the specific projection loss. [Barthel et al., Physical Review Letters, 2002](https://arxiv.org/abs/cond-mat/0111153) · [Jia, Moore and Strain, JAIR, 2007](https://arxiv.org/abs/cs/0503044)

Both five-row printers attain the actual source losses on the supplied complete extensions. The checker replays 409,376 printed clauses on the two cyclic examples, their gauge rotations, the passing orbit representatives and their all-ones competitors. It also exhausts 29,281 orientations on the 1,024 five-vertex labeled graphs, 1,274 hypergeometric moments and 192 stitched-score comparisons. [Literal generator and exact order optimizer](../experiments/near_optimal_binary_words_on_signed_sources.py) · [Executable checks](../experiments/check_near_optimal_binary_words_on_signed_sources.py)

    python3 -B experiments/check_near_optimal_binary_words_on_signed_sources.py
