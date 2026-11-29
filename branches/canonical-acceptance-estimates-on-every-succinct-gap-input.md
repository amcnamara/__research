# Canonical acceptance estimates on every succinct gap input

On the packet ring built from a Boolean circuit \(C\), a constant-additive estimate of the optimum **fraction** of failed clauses is obtainable by sampling. Requiring one distinguished answer on every input gives a different decision consequence. It is equivalent to pseudodeterministically estimating the acceptance probability of arbitrary classical circuits. Under the external premise \(\mathrm P=\mathrm{BQP}\), even a quantum procedure producing such distinguished answers exists exactly when every PromiseBPP problem has a total deterministic polynomial-time separator. This characterization applies to all three indexed printers, including the two physical ones. [Counting identity and original gap](succinct-circuit-acceptance-in-the-full-native-partition.md)

## Three affine observables

Put \(K=2^m\), \(h=\#C/K\), and let \(c=1,19,25\) be the number of numbered rows per source clause. On the raw ring or the chosen full print set \(a=1\) or \(2\) according to whether the common anchor is present. At \(t=2^{-256}\) the following quantities are affine in \(h\).

| Observable | Value |
| --- | --- |
| Optimum failed fraction \(s\) | \((7+h)/(64c)\) |
| \(K^{-1}\log_2 Z\) | \(K^{-1}\log_2 a+4\log_2 B+(1-h)\log_2 R\) |
| \(K^{-1}\log_2 P\) for the supplied optimal atom | \((7+h)\log_2 t-K^{-1}\log_2 Z\) |

All slopes are known, nonzero, and depend only on the printer. The log constants are those of the exact packet contractions. The input may consist of the row-indexing circuit in the specified labelling and \(m\). Its first row in the fourth-tag data packet at \(y\) has positive first literal exactly when \(C(y)=1\). In either numbered print, the third entry of the first guard row reproduces that signed literal. Hence a single evaluation of the indexer constructs an acceptance-bit circuit at any seed, even if the original circuit description is unavailable.

A pseudodeterministic estimate returns a distinguished valid rational encoded as a string with probability at least \(2/3\) on each input. The distinguished string may depend on the entire description. Constant repetition and selecting its most frequent string increase the success bound to \(7/8\). No rule for tie-breaking across different input descriptions is required.

**Theorem 1.** A classical polynomial-time pseudodeterministic estimator for \(s\) within \(1/(6400c)\) on this family exists if and only if the classical acceptance probability estimation problem (APEP) admits a polynomial-time pseudodeterministic algorithm within \(1/100\). Each log observable has the same equivalence at additive tolerance one two-hundredth of the absolute value of its slope.

For the first assertion apply \(h=64c\,s-7\) or its inverse, using exact rational arithmetic. For the log observables compute the fixed constants to enough deterministic rational precision that the rounding error after conversion is less than \(1/1000\) on the acceptance scale. The intercepts here are bounded independently of \(m\). A log estimator at the stated tolerance then yields an APEP estimate within \(1/100\). Conversely the published APEP precision reduction gives, in particular, a distinguished estimate within \(1/1000\), which can be transformed and rounded deterministically inside the log tolerance. Ordinary sampling of \(C\) gives a valid constant-additive estimate on all these scales, with a number of evaluations independent of \(m\). [Dixon, Pavan and Vinodchandran, Proposition 2 and Theorem 3.1, 2021](https://arxiv.org/abs/2103.08589)

## The total language and the missing inference

A separator of a promise problem \((Y,N)\) is a total language containing \(Y\) and disjoint from \(N\). The published APEP equivalence says that a classical pseudodeterministic APEP algorithm exists exactly when every PromiseBPP problem has a separator in BPP. For the forward direction, compile the verifier on input \(x\) into a circuit on its random tape and threshold the distinguished estimate at \(1/2\). On **every** \(x\), the estimator concentrates on one answer, so the resulting acceptance probability has a two-sided decision gap even when \(x\) is outside \(Y\cup N\). The reverse direction and the accuracy transformation are external inputs, classified ESTABLISHED here. [Dixon, Pavan and Vinodchandran, ECCC TR21-043, March 2021](https://eccc.weizmann.ac.il/report/2021/043/) · [STOC 2022 published version with Vander Woude](https://doi.org/10.1145/3519935.3520043)

**Corollary 2.** Assume \(\mathrm P=\mathrm{BQP}\) on total languages. The following are equivalent.

1. A polynomial-time quantum estimator returns one distinguished valid native failed fraction at the precision of Theorem 1 for every circuit-generated instance.
2. A polynomial-time deterministic estimator does so.
3. Every PromiseBPP problem has a separator in P.

To pass from the first item to the second, compile each unrestricted classical circuit into the indexed calibration. For each bit position of a padded, self-delimiting, polynomial-length distinguished answer, running the estimator and decoding that bit gives a **total BQP language on circuit descriptions and positions**. Malformed circuit descriptions can be rejected deterministically. The assumed equality gives a polynomial-time bit algorithm. Recover all bits to obtain deterministic APEP and use the known row extraction for arbitrary valid encodings of these rings. The second item implies a classical pseudodeterministic APEP algorithm, and BPP is contained in BQP. A P separator in the third item is also a BPP separator, so the published equivalence gives a classical pseudodeterministic estimator, which a quantum circuit can simulate. The elementary bit argument is an instance of the quantum search-to-decision characterization. [Aaronson, Gur and Li, Theorem 7, ICALP 2026](https://doi.org/10.4230/LIPIcs.ICALP.2026.3)

There is a direct separation target even without the external premise. If \(\mathrm P=\mathrm{NP}\), every PromiseBPP problem has a P separator. To see it, amplify its verifier on the two promises so that its accepting fraction is at least \(1-\eta\) or at most \(\eta\), using a polynomial random tape of length \(\ell\) and \(\eta<1/[2(\ell+1)]\). Logarithmically many independent runs in the original input and tape lengths suffice. Define a total language by the existence of \(\ell+1\) XOR shifts of the acceptance set whose union covers the entire tape cube. In the first case random shifts leave an expected \(2^\ell\eta^{\ell+1}<1\) uncovered tapes. In the second their union has measure at most \((\ell+1)\eta<1\). The predicate is in \(\Sigma_2^{\mathrm P}\), which equals P if \(\mathrm P=\mathrm{NP}\). The same collapse gives \(\mathrm{BPP}=\mathrm P\), so the bits of a classical distinguished APEP estimate can then be read deterministically. Proving the absence of a polynomial-time deterministic estimator **on indexed circuit descriptions** at this fixed additive accuracy would therefore already give \(\mathrm P\ne\mathrm{NP}\). A lower bound for an observer of the truth table leaves that description-level obligation open.

## How much the choice of answer can depend on the table

With oracle access to a \(K\)-bit truth table \(x\), rescale a distinguished estimate to \(v(x)\) within \(1/100\) of \(|x|/K\). Pick a table of weight \(K/2\) and a minimum-weight table \(y\) having the same distinguished answer. Its weight is at least \(0.48K\). Each deletion of a one from \(y\) changes its distinguished answer. A classical randomized algorithm must read each of these positions with probability at least \(1/3\) on \(y\), by coupling its coins before the first differing query. A quantum algorithm requires \(\Omega(\sqrt K)\) queries on this star, by the adversary bound on the event of outputting \(v(y)\). This is the Hamming-weight sensitivity argument, applied to the indexed physical scores. [Aaronson, Gur and Li, Section 4.2, ICALP 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.3/LIPIcs.ICALP.2026.3.html)

**Theorem 3.** Let \(K\) be divisible by four. Suppose that on each layer of weight \(j\), for \(K/4\le j\le3K/4\), at least a \(1/2+\gamma\) fraction of the tables share a distinguished output, where \(\gamma>0\). A bounded-error coherent algorithm producing those outputs on every table requires \(\Omega(\gamma K)\) oracle queries.

The modal answers at the endpoint layers differ by the accuracy requirement. Choose adjacent layers \(j,j+1\) with different modal answers. On these layers let \(U,V\) be the sets with the respective modal outputs and let \(p,q\) be their densities. The bipartite graph joining adjacent words differing in one bit is biregular with degrees \(K-j,j+1\). A uniformly chosen edge has uniform endpoints in their layers. At least a fraction \(p+q-1\) of the edges survive in \(U\times V\).

Use the surviving adjacency as the rectangular block of a symmetric quantum adversary matrix for distinguishing the two modal answers. Its spectral norm is at least
\[
       \frac{p+q-1}{\sqrt{pq}}\sqrt{(K-j)(j+1)}
\]
by testing the normalized constant vectors on \(U,V\). For every bit position the adjacency restricted to edges changing that position is a matching, with spectral norm at most one. The bounded-error positive adversary theorem gives the stated bound, since \(p+q-1\ge2\gamma\). Thus any \(o(K)\)-query quantum choice of canonical values would have some central layer on which every answer occurs on at most \(1/2+o(1)\) of its tables. The declared consensus condition concerns the canonical strings under relabelling of the truth-table positions. The Hamming layers need no graph automorphisms of the ring. [Høyer, Lee and Špalek, adversary bound, STOC 2007](https://arxiv.org/abs/quant-ph/0611054)

## Reproduction

    python3 -B experiments/check_canonical_native_acceptance_scales.py

The finite checks use the first signed literal from each raw and native indexer, actual complete-word losses, rational affine rescalings, independently computed shift covers, nonsymmetric distinguished values and arbitrary subsets of neighboring Hamming layers. [Executable checks](../experiments/check_canonical_native_acceptance_scales.py)
