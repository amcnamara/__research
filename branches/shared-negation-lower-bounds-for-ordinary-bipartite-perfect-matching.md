# Shared negation lower bounds for ordinary bipartite perfect matching

**Theorem 1 (version 1, December 6, 2026).** Let \(L_q(n)\) be the minimum size of a deterministic AND/OR/NOT circuit deciding perfect matching on **every** Boolean \(n\)-by-\(n\) matrix, with at most \(q\) internal NOT gates. Gates may have arbitrarily many outgoing wires. AND and OR have fan-in two, constants are available, and even a fixed final output complement may be free. For absolute \(c,C>0\), whenever \(n/2^q\ge C\),
\[
                      L_q(n)\ \ge\ 2^{c\sqrt{n/2^q}}.
\]
In particular, a circuit of size at most \(n^D\) needs
\[
             q\ \ge\ \log_2 n-2\log_2\log_2 n-O_D(1).
\]
Here \(n\) counts vertices **on one shore**. For \(N=n^2\) ordinary input bits the leading term is \(\tfrac12\log_2 N\). There is one output and the circuit gets no edge-count information. The quantitative theorem uses Rao's September 2026 preprint. A weaker bound below uses the published STOC monotone lower bound alone.

The target circuit still has a uniform polynomial-time augmenting-path algorithm. Fischer's construction gives polynomial-size circuits with \(\lceil\log_2(n^2+1)\rceil\) NOT gates. Kardeş, Theorem 5.2, can save any fixed number of gates from that generic budget for a total monotone family in P/poly, with the polynomial depending on the saving. The lower bound concerns the number of inversions a small circuit must actually use. [Ordinary augmenting circuit](../experiments/kleene_matching_on_partial_permissions.py) · [Fischer](https://publications.csail.mit.edu/lcs/pubs/pdf/MIT-LCS-TM-065.pdf) · [Kardeş, arXiv v1, §5](https://arxiv.org/html/2612.00464v1#S5)

## A full free matrix above a low-rank graph

Write \(\nu(G)\) for the cardinality of a maximum matching. Suppose \(Z\) has side \(k\) and a maximum matching \(F\) of size \(r\le k-m\). There are \(k-r\) unmatched names on each shore. Choose \(m\) on each for an arbitrary \(m\)-by-\(m\) matrix \(Y\). Match the remaining unmatched names in pairs \(J\). Keep every edge of \(Z\) and add \(J\) and the entries of \(Y\). All these new positions were zero in \(Z\), since an unmatched row and column joined by an old edge would extend \(F\). The new graph satisfies
\[
              \nu(Z\cup J\cup Y)=r+|J|+\nu(Y)=k-m+\nu(Y).
\]
For the lower inequality combine \(F,J\) and a maximum matching of \(Y\). For the upper inequality split any matching by which of the three graphs supplies each edge. Its old part has size at most \(r\), independently of which old edges it uses. In particular, cross edges incident to old matched vertices need not be erased. The installation only increases the old input coordinatewise. The additivity statement with supplied maxima and disjoint new endpoints is formalized in the repository's pinned Lean 4.19.0. [Lean declaration](../lean/UnmatchedRowsAndColumns.lean)

## Removing the first NOT

Let \(B(k,p)\) be the size of the smallest monotone circuit on \(k\)-by-\(k\) matrices that accepts every graph with a perfect matching and rejects every graph of matching size less than \(p\). For integers \(2\le m\le k\) put \(p=k-m+1\). Then
\[
        L_{q+1}(m+k)\ \ge\ \min\{B(k,k-m+1),\ L_q(m)\}. \tag{1}
\]

Take a circuit for the left side with size less than \(B(k,p)\). Fix cross-block entries to zero to obtain a block diagonal graph with matrices \(X_m,Z_k\). With no internal NOT, fixing \(Z_k\) to an identity already leaves \(\mathrm{PM}_m\) within the smaller budget. Otherwise let \(g\) be the input of the first NOT in topological order. It is computed by an AND/OR subcircuit. With \(X\) complete, \(g(\mathbf1,Z)\) is a monotone circuit of size less than \(B(k,p)\). At least one of the following restrictions exists.

1. It equals zero on a graph \(Z\) with a perfect matching. Fix that graph and vary \(X\) below the complete graph. Monotonicity keeps \(g=0\) and the entire matrix has a perfect matching exactly when \(X\) does.
2. It equals one on a graph \(Z\) with \(\nu(Z)<p\). Keep \(X\) complete and install the arbitrary matrix \(Y_m\) on unmatched names in \(Z\) as above. Every new input dominates the one with \(g=1\). The target is exactly \(\mathrm{PM}_m(Y)\).

Both are constant-and-wire substitutions on the original adjacency matrix. On the surviving inputs the first NOT can be replaced by a constant at every use. All later gates and the fixed choice of output polarity are inherited. This gives the second term of (1). For \(q=0\), an optional output complement of a monotone circuit is antitone and cannot itself agree with the nonconstant increasing perfect matching decision. The zero-internal-NOT base therefore has the usual monotone lower bound.

## Iterating in the original side length

Rao, Theorem 1, gives \(B(k,p)\ge\exp(\Omega(p/\sqrt k))\) for \(p<k\), taking \(2k\) vertices. His Corollary 2 supplies \(L_0(s)\ge\exp(\Omega(\sqrt s))\). Both results are used as external preprint theorems. [Rao, *Monotone circuit lower bounds from spread matchings*, September 3, 2026, p. 1](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf) · [ECCC revision history](https://eccc.weizmann.ac.il/report/2026/129/)

Start at side \(m_0=s\ge2\). At each level take \(d=\lceil\sqrt{s m_i}\rceil\), \(k=m_i+d\), \(p=d+1\), and \(m_{i+1}=2m_i+d\). Since \(s\le m_i\), we have \(d\le m_i\) and \(k\le2m_i\), so \(p/\sqrt k\ge\sqrt{s/2}\). Also \(p<k\) because \(m_i\ge2\). Equation (1) now gives \(L_i(m_i)\ge\exp(\Omega(\sqrt s))\) with a uniform absolute exponent constant.

Since \(d\le2\sqrt{s m_i}\), we have \(\sqrt{m_{i+1}}\le\sqrt2\sqrt{m_i}+\sqrt s\). Summing the geometric progression gives \(m_q\le(2+\sqrt2)^2 2^q s<12\cdot 2^q s\). Choose \(s=\lfloor n/(12\cdot2^q)\rfloor\) and pad the constructed matrix with an identity to side \(n\). This proves the theorem. The initial constant \(C\) absorbs the minimum size in the asymptotic monotone theorem. The inputs retained after each restriction range over **all** smaller matrices.

## An independent construction using exact matching hardness alone

There is a second restriction with a larger graph. Start with two independent side-\(m\) blocks \(X,Y\) and \(m\) disjoint copies of a common side-\(s\) graph \(Z\). Append \(m\) universal rows and columns, including the edges between the new rows and columns. If the sum of the old blocks' deficiencies is \(D\), the new deficiency is \(\max(0,D-m)\). A maximum old matching leaves \(D\) unmatched rows and columns. The new rows and columns absorb \(\min(D,m)\) of each and pair the surplus new names. Conversely at most \(2m\) matching edges can touch new vertices.

At \(X\) complete and \(Y\) empty, the resulting graph has a perfect matching precisely for perfect \(Z\). The first monotone input of a circuit smaller than \(L_0(s)\) therefore misses a positive or accepts a negative in this calibration. In the second case add edges until \(Z\) is maximal negative. Its deficiency is one, since adding any missing edge creates a perfect matching. Keeping \(X\) complete and this same \(Z\) in every copy spends the entire reserve and leaves exactly \(\mathrm{PM}_m(Y)\). In the first case fix \(Y\) empty and \(Z\) positive and vary \(X\) downward, leaving \(\mathrm{PM}_m(X)\). Copies are ordinary repeated wires to distinct graph edges. Monotonicity fixes the first NOT in each case.

The side is \((s+3)m\), giving \(L_q(s(s+3)^q)\ge L_0(s)\). With only the published \(2^{s^{1/3-o(1)}}\) exact-matching lower bound this already excludes polynomial size on total matching at \(q\le(1/3-\epsilon)\log_2 n/\log_2\log_2 n\) for any fixed \(0<\epsilon<1/3\) and sufficiently large \(n\). Choose \(s\) a power \((\log n)^{3+\delta}\) rounded to an integer with \((1/3-\epsilon)(3+\delta)<1\), then pad with an identity. A single shared copy of \(Z\) in that construction can leave unused reserve. [Cavalar, Göös, Riazanov, Sofronova and Sokolov, STOC 2026](https://doi.org/10.1145/3798129.3800824)

## What the graph restriction adds

Kardeş's Lemma 2.1 removes a first NOT in a recursive majority of independent matching decisions. Section 4 embeds that majority into CLIQUE. Andrades, Theorem 2.3 and §5, uses Rao's rank gap in the other direction to bound monotone separation of clique and colouring distributions. Equation (1) retains **one ordinary perfect matching instance** on both outcomes of the first-gate test. It needs the unmatched ends of a maximum matching only to establish the existence of a restriction. The circuit receives the original bits alone. [Kardeş, arXiv:2612.00464v1](https://arxiv.org/html/2612.00464v1#S2) · [Andrades, arXiv:2611.41792v1](https://arxiv.org/html/2611.41792v1#S5) · [Earlier project result on promised matching products](sharing-negations-across-promised-matching-decisions.md)

The checker enumerated every graph through side four and every choice of its maximum matching. Among 226,312 such choices, it checked 633,886 literal installations, including 307,994 perfect completions. In the reserve construction it independently augmented all 4,096 graphs for three two-by-two inputs. At side eight a version with one copy wrongly accepted a remainder with matching size one. A shared first wire in an 11,815-gate ordinary five-by-five matcher stayed fixed on all 32 inputs to the two surviving two-by-two matrices. Further tests covered 455 integer recurrence steps and 787 installations on side-five graphs, including original cross edges. The pinned Lean file builds with `lean UnmatchedRowsAndColumns.lean` from `lean/`. Its declaration reports only `propext` and `Quot.sound`. The circuit restriction and Rao's theorem are paper arguments. [Executable checks](../experiments/check_first_negation_on_total_bipartite_matching.py) · [Lean source](../lean/UnmatchedRowsAndColumns.lean)

Small circuits with unrestricted negations decide this language. To deduce a separation of P from NP through a bounded-negation lower bound one would still need an NP language and a valid conversion from unrestricted polynomial-time computation into the excluded model for that language. Catalogue family 040.

An independent minimum-cover proof checks both restrictions on the entire smaller cube, including the case with exactly \(m\) unmatched names. It also extends the lower bound to perfect versus deficiency \(d\), with exponent \(\Omega((b-d)/\sqrt b)\) at \(b=\lfloor n/2^q\rfloor\). The literal tests checked 400,464 small free matrices and 131,072 saturated cross-edge examples. [Independent audit at 3bdfa62e](first-inversion-restrictions-preserve-the-matching-deficiency.md)
