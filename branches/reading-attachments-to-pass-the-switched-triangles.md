# Reading named attachments to pass the switched triangles

There are \(k=n/2\) independently switched pairs of triangles and \(m=117n\) printed clauses. A reader receives the retained core and the whole common ordered target law of the unnamed differences and private bits. It can adaptively read at most \(q\le k\) distinct named pair switches. Its final list consists of complete old words. The verifier can use all the printed clauses when it selects from that list. The generator receives no further layout information while forming the list. The growing connected family has \(n=22g\). The conditional independence of unread switches under a uniform layout follows from the invariance of the supplied law under every pair exchange. [Construction and exact named sweep](joint-parity-messages-for-ordered-cold-windows.md#sampling-named-core-words-from-an-unlabeled-ordered-law)

Put \(u=k-q\) and \(D=\lfloor(117k-1)/128\rfloor\). **One complete word guarantees strict passage on every layout exactly when \(u\le D\), or \(q>11k/128\).** A deterministic, polynomial-time list guarantees passage exactly in the asymptotic regime \((u-D)_+=O(\sqrt{k\log k})\). Outside this scale, along any subsequence with \((u-D)/\sqrt{k\log k}\to\infty\), even the best randomized polynomial list has vanishing worst-layout success faster than every inverse polynomial. At the first sure-pass read budget the full native second moment is still exponential for every polynomial list on some layout.

## The cost of a complete word

Write the three named geometric differences in edge order. Their feasible records are \(000,110,101,011\). The preferred records of the two triangles of a pair are \(A=000,B=110\) in the orientation specified by its switch. Any two distinct even records differ on exactly two edges. A wrong edge incurs eight failures among the 32 preference rows. For its unique disfavored endpoint corner, exactly one of the two opposite pads fails in each repetition. This count holds for every private word.

Every feasible record list has a simultaneous layout-independent completion attaining that lower bound. Set the first spine vertex to zero. On triangle \(j\), propagate the first and second differences from vertex \(2j+1\) through \(2j+2\) to \(2j+3\). Evenness gives the third difference and the rightmost vertex starts the next triangle. On each edge \((v,w)\) set its retained NAE site to \(1-x_v\), satisfying both retained clauses. Set every private cycle state and helper to one. The four head rows of each five-row link then contain a true state literal and the last row contains a true helper. This assigns all \(11n+1\) old variables using only the names of the retained core and the public private indices. The native loss is exactly 16 times the number of incorrect triangle records.

Pull each read pair to its observed orientation. On an unread triangle either of the two other even records is pointwise dominated by \(A\), since it mismatches both possible preferences. Consequently every output word has a canonically completed replacement that costs no more on every compatible layout. On each unread pair the remaining actions have the following costs in **wrong triangles**.

| Candidate records | Preferred \(A,B\) | Preferred \(B,A\) |
| --- | ---: | ---: |
| \(A,B\) | 0 | 2 |
| \(B,A\) | 2 | 0 |
| \(A,A\) or \(B,B\) | 1 | 1 |

With \(r\) guessed orientations and \(u-r\) constant pairs, \(X\) incorrect guesses give \(u-r+2X\) wrong triangles. Multiplying by 16 and imposing \(f<m/16\) gives the exact integer allowance \(D\). When \(128\) divides \(k\), one additional read above \(11k/128\) is necessary for a single word to guarantee passage.

## Exact minimax probabilities

Let \(p(u,D)\) be the best worst-layout passing probability with one randomized complete word. If \(u\le D\), use a constant pair on every unread position for \(p=1\). Otherwise set \(h=u-D>0\) and \(r_*=u-(D\bmod 2)\). Then
\[
 p(u,D)=2^{-r_*}\sum_{i=0}^{(r_*-h)/2}\binom{r_*}{i}.
\]
Indeed, conditional on any adaptive transcript and the random seed under a uniform layout, its unread switches are uniform and independent. A reader using fewer than \(q\) distinct queries can pad its transcript. For each candidate using \(r\) guesses, the passing event is \(S_r\ge h\) for a fair sign walk of length \(r\). If \(r\) and \(h\) have opposite parity and \(r\ge1\), this probability is the average of the length-\((r-1)\) tails at \(h\) and \(h+2\), bounded by the former. At correct parity the change from \(r\) to \(r+2\) is
\[
 \tfrac14\big[\Pr(S_r=h-2)-\Pr(S_r=h)\big]\ \ge\ 0
\]
by binomial symmetry and unimodality. The zero-step tail is zero for positive \(h\). The largest correctly paritied length is \(r_*\). Averaging gives the upper bound on some layout. Guessing \(r_*\) orientations with independent fair bits after any fixed \(q\) named reads attains it on each layout.

There is also a finite characterization for every list length \(T\). For an action \(a\) with guessed coordinates \(G_a\) and guessed signs \(g_i\in\{-1,1\}\), let
\[
 K_a=\{x\in\{-1,1\}^u:\ \textstyle\sum_{i\in G_a}g_i x_i\ge u-D\}.
\]
The optimal worst-layout success is the largest fraction of the unread cube covered by the union of \(T\) such sets. The transcript argument bounds the fraction by this maximum at every leaf. Conversely, uniformly translating a best list on a fixed unread set makes its success on each layout equal to its covered fraction. The replacement by canonical complete words gives equality in the literal problem.

In particular, for \(u>D\) the best two-word success is exactly \(2p\). Using opposite guesses on the same \(r_*\) coordinates makes their successful sets disjoint. Independent random translations of such pairs give the following finite bounds for general \(T\).
\[
 1-(1-2p)^{\lfloor T/2\rfloor}(1-p)^{T\bmod2}
 \ \le\ P_T\ \le\ \min(1,Tp).
\]
An absent factor has value one. At \(u=D+1\) a fixed pair of opposite candidates covers the whole cube because \(r_*\) is odd. The named verifier only needs their completed words.

## The width of the polynomial retry window

For \(u>D\) the binomial type bound gives
\[
 -\log_2 p=u[1-H_2(D/(2u))]+O(\log(u+1)).
\]
Here \(H_2\) is binary entropy in bits. The binomial sum lies between its last term and \((r_*+1)\) times that term. Stirling estimates for that term, including the one-index rounding, give the display. With zero reads the exponent is \(1-H_2(117/256)=0.0053339113\ldots\) bits per pair. A fixed shortfall in the fraction of reads below \(11/128\) costs exponentially many trials.

The fair-walk bound \(p\le\exp[-h^2/(2u)]\) follows from \(\cosh z\le e^{z^2/2}\). For a more precise randomized boundary, take a polynomial list of length \(k^{a+o(1)}\) with \(a>0\). If \(h/\sqrt{2u\log k}\to c>0\) with natural logarithm, then \(p=k^{-c^2+o(1)}\). Indeed \(r_*=u+O(1)\) and \(u=\Theta(k)\). At each reachable \(j=O(\sqrt{u\log k})\), Stirling gives mass within absolute constant factors of \(u^{-1/2}e^{-j^2/(2r_*)}\), since \(j^4/u^3=o(1)\). Sum from \(h\) over a width of order \(\sqrt u/(1+h/\sqrt u)\). The exponent changes by \(O(1)\) on this interval, giving a lower bound within an \(O(1+h/\sqrt u)\) factor of the exponential upper bound. Thus worst-layout success tends to one for \(c^2<a\) and to zero for \(c^2>a\). The finite formula also applies at the boundary.

### An explicit deterministic list

For \(1\le h\le u\) take \(b=\lceil 6h^2/u\rceil\) balanced blocks of unread coordinates. If \(b\ge u\), enumerate all switch words. Otherwise use **one common seed** on all blocks. For a largest block of length \(d=\lceil u/b\rceil\), choose binary columns \(v_i\) greedily so that no sum of one to four distinct columns is zero. Exclude the sums of at most three existing columns at each choice. A space of size at most \(2(1+\sum_{i=0}^3\binom di)\) suffices. Enumerating it and the exclusions takes polynomial time in \(u\).

A uniform seed \(s\) makes the signs \((-1)^{s\cdot v_i}\) four-wise independent. Use a prefix of the same columns in each block. Against any fixed layout the signed correlation \(Z\) within a block of length \(l\) obeys \(\mathbb E Z^2=l\) and \(\mathbb E Z^4=3l^2-2l\). Hölder gives \(\mathbb E|Z|\ge(\mathbb E Z^2)^{3/2}/(\mathbb E Z^4)^{1/2}\ge\sqrt{l/3}\). Expectations add across blocks despite the shared seed. Some seed therefore has
\[
 \sum_{\rm blocks}|Z|\ \ge\ b\sqrt{\lfloor u/b\rfloor/3}\ \ge\sqrt{bu/6}\ \ge h .
\]
Enumerate all seeds and all \(2^b\) choices of a blockwise sign. The list includes the orientations that make all those correlations nonnegative. Its canonical complete word passes. The list has \(O((d+1)^3\,2^b)\) entries and takes polynomial time to generate whenever \(h=O(\sqrt{k\log k})\), since then \(u>D=\Theta(k)\). The exponential tail and the list union bound give the converse for every fixed polynomial length.

## Passing and full native sampling on the same query budget

Let \(P_\sigma\) be the cold native law with weight \(2^{-256f}\), and let \(A_\sigma\) be the event that at most \(n/16\) named first-edge differences disagree with their preferred values. Its complement incurs at least \(8n/16\) failures. There is a perfect word and at most \(2^{11n+1}\) complete words, so \(P_\sigma(A_\sigma)\ge 1-2^{1-117n}\). For any candidate and uniform unread switches, the expected factor \(2^{-d}\) for its first-edge distance on a pair is \(1/2\) for equal proposed bits, \(5/8\) for opposite proposed bits. Distances on read coordinates are nonnegative. Thus the list's chance of reaching \(A_\sigma\), averaged over layouts and all adaptive transcripts, is at most \(T\,2^{k/8}(5/8)^u\). Even choosing the reported old word after seeing the full layout, on some layout its full native relative second moment obeys
\[
 C\ \ge\ \frac{(1-2^{1-117n})^2(8/5)^u}{T\,2^{k/8}} .
\]
This follows by Cauchy–Schwarz on \(A_\sigma\), and extends to completions preserving this marginal. At \(q=\lfloor11k/128\rfloor+1\) its base-two exponent before the list loss is \(((117/128)\log_2(8/5)-1/8)k+O(1)=0.4948001\ldots k+O(1)\). One canonical word always passes there. With all attachments available the preferred records lift directly to a perfect old word, and the named finite-width block sweep samples the exact uncut target with \(C=1\). [Full named block sweep](joint-parity-messages-for-ordered-cold-windows.md)

The checker scores every even-record word on all two- and four-triangle layouts, solves all small adaptive subproblems through five pairs, tests two-word lists and checks the deterministic cover on every layout through nine unread bits. At \(n=2816\) the printed instance has 329,472 clauses. Taking 121 correct reads and constant pairs elsewhere gives loss 20,592, exactly at the strict cutoff. One more correct read gives 20,576. [Complete-word generator and exact probability](../experiments/attachment_reads_on_switched_triangles.py) · [Literal, adaptive and covering checks](../experiments/check_attachment_reads_on_switched_triangles.py)
