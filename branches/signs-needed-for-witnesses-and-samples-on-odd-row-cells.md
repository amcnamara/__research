# How many literal signs buy a witness or a full sample?

On one connected high-girth source family, the full parity syndrome is public and every cell has two hidden sign bits. With \(k\) cells, reading one literal sign in each of \(\lceil k/4\rceil\) cells suffices for the original \(3S/32\) verifier with probability \(1-e^{-\Omega(k)}\) on every signing. The exact minimax success probability for a *perfect* witness after \(r\le k\) local sign reads is \((3/4)^{k-r}\). For the complete native law, as many as \((2-1/1024)k\) arbitrary binary observations still leave exponential second moment on some signing. Two specified signs per cell give an exact full sampler. All constants below concern a fixed cell and either original five-row printer. [Uniform parity-basis obstruction and high-girth cell construction](odd-source-row-bases-on-satisfiable-high-girth-clauses.md)

## A source with one public syndrome

Use a three-partite cell of \(m\) triples with unsigned binary incidence \(A\) and odd right side \(b\) at distance \(d\ge7m/16\) from \(\operatorname{im} A\). The preceding construction has \(q/m\le1/128\) and \(m\ge384\). Replace \(b\) by its difference from a nearest image point, so \(|b|=d\) and zero is a nearest word. The complement of every source word reverses every ternary parity, giving \(d\le m/2\). This fixed finite computation is part of preparing the public cell.

In part order \(A,B,C\), use false corner \((1,b_j,0)\) on row \(j\). In cell \(i\) XOR all its corners with the same unknown even vector \(h_i\in H=\{000,110,101,011\}\). The row scopes, printed order, base corners, and *all* odd right sides are public. The \(h_i\) can vary arbitrarily. In each cell join a designated **part B** site to the corresponding site of the next cell by the public clause \((\neg u,v,z)\) with fresh private \(z\). Hence \(S=km+k-1\); setting all bridge variables to one always satisfies those clauses. A single first-literal sign in a cell determines the value that satisfies every part A literal there. The incidence bound, linearity and girth survive this signing. The public and private data specify an ordinary signed source, so a fully informed witness algorithm may simply read its signs.

## Exact minimax source risks

Allow arbitrary randomized computation and candidate words. In this experiment each local probe returns the sign of one chosen literal. The signs in the public bridges are already given. For \(0\le r\le k\), the minimax expected number of failed source clauses after at most \(r\) adaptive probes is exactly
\[
                            (k-r)d/4 .
\]
To see the lower bound, give the hidden orientations their independent uniform law and fix the algorithm's random coins. Conditional on a query transcript, at least \(k-r\) cells retain independent uniform orientations. For each proposed internal word \(x\), summing its four possible losses gives the number of mismatches between \(Ax\) and \(b\), which is at least \(d\). Queries in a touched cell may be arbitrarily useful. For the upper bound read an A sign in each of \(r\) cells and set their A literals true. In each unread cell independently apply a uniform even translation to the zero word. For any fixed hidden signing, a row with \(b_j=0\) always passes, and all \(d\) rows with \(b_j=1\) fail together in precisely one of the four relative orientations. The **literal loss on every signing** has the exact law
\[
                   d\,\operatorname{Bin}(k-r,1/4).
\]

On any unread cell some orientation has positive loss for every proposed word, because \(d>0\). Independent hidden orientations therefore give perfect success at most \((3/4)^{k-r}\), and the displayed construction attains it on every signing. More generally let \(V(x,h)\) be the ordinary loss of a single cell and \(P_x(z)=\sum_{h\in H}z^{V(x,h)}\). For any integer or real strict cutoff \(G\), the exact worst-signing optimal probability equals
\[
   4^{-(k-r)}\max_{x_1,\ldots,x_{k-r}}
       \sum_{j<G}[z^j]\prod_{i=1}^{k-r}P_{x_i}(z).
\]
For the upper bound condition on the full transcript and retain any \(k-r\) untouched cells. Dropping all other nonnegative losses only enlarges this event. The conditional words are then fixed, and averaging yields the bound on some signing. For attainment, make the read cells perfect, set all bridge bits true, and independently translate the optimizing words by uniform even vectors. This gives the same polynomial on every signing. Thus adaptivity cannot increase this minimax success probability at a fixed local budget.

Take \(G=3S/32\). The critical fraction of cells to read for exponentially likely passage is
\[
    \beta_* = 1-\frac{3(m+1)}{8d},\qquad
    \frac17-\frac{6}{7m}\le\beta_*<\frac14 .
\]
At a fixed fraction below \(\beta_*\), the \(k-r\) untouched cell losses, conditional on any transcript, have means at least \(d/4\), lie in \([0,m]\) and are independent. Hoeffding's inequality puts passage below \(e^{-\Omega(k)}\) on some fixed signing. At a fixed fraction above it, the binomial construction passes with probability \(1-e^{-\Omega(k)}\) on every signing. At \(r=\beta_* k+O(1)\), that construction passes with probability tending to \(1/2\) by the binomial central limit theorem, including the strict threshold and the one-clause endpoint correction. In particular \(\lceil k/4\rceil\) reads suffice for high-probability verified passage. Below the threshold the same averaged bound applies to a polynomial menu of candidates when the total sign information used for each candidate obeys its cap. Choosing a candidate by final verification costs at most the menu size in the probability bound. A sequence that retains previous sign answers must include them in its read budget.

## Two observable bits per cold cell

Write \(H_j\) for the exact native factor of a source triple with \(j\) true literals at \(t=2^{-256}\). Substitution in the four finite rational tables gives \(H_{j+1}>2H_j\) for \(j=0,1,2\), for either bare or decorated printing. Take a site of maximum degree in each of parts A and C. Each has degree at least \(m/q\ge128\), and neither occurs in a bridge. In its cell **every** occurrence of that site has the same sign. Even after fixing every other source bit, the odds for satisfying that sign exceed \(2^{128}\). Therefore one can decode \(h_{i,A}\) from the observed A site and \(h_{i,C}\) from the observed C site, each with conditional error below \(p=2^{-128}\). For A report the observed bit, for C report its complement. These two hidden bits determine \(h_i\). The stated odds come from the complete microscopic marginal. [Literal contraction of the native factors](sat-loss-at-five-row-private-junctions.md)

For any \(p<\tau<1/2\), let \(E_h\) be the event that at most \(2k\tau\) of the decoded orientation bits are wrong. Under the physical target \(P_h\), revealing the \(2k\) bits in any order preserves the preceding upper bound on the next conditional error, by averaging over unexposed sites. Thus \(P_h(E_h)\ge1-\exp[-2k D(\tau\Vert p)]\) by the exponential-moment binomial bound, with \(D\) the binary relative entropy in nats.

Now allow a proposal \(Q_h\) to see \(\ell\) adaptive binary answers to **arbitrary questions** about the complete hidden signing. Its output and any further coins may depend on the answers. Fixing the coins gives at most \(2^\ell\) decoded strings at its leaves. A radius-\(\lfloor2k\tau\rfloor\) ball contains at most \(2^{2kH_2(\tau)}\) of the \(4^k\) equally likely signings, where \(H_2\) is binary entropy in bits. Hence some fixed signing obeys
\[
  Q_h(E_h)\le 2^{\ell-2k(1-H_2(\tau))},\qquad
  \sum_y \frac{P_h(y)^2}{Q_h(y)}
  \ge (1-e^{-2kD(\tau\Vert p)})^2\,2^{2k(1-H_2(\tau))-\ell}.
\]
This bound already uses only the two named source outputs in each cell. It holds with arbitrary conditional completion of all remaining bits. A polynomial choice among candidate draws costs at most the number of candidates if each has the stipulated total information. For \(\tau=2^{-16}\), \(H_2(\tau)<18/65536\). Even \((2-1/1024)k\) answers leave a positive exponential rate. For any prescribed \(\epsilon>0\), increasing the fixed cell degree cap to \(6L\) with \(L\ge128\) makes \(q/m\le1/L\) and \(p\le2^{-L}\). Choosing \(L\) large enough gives the same lower bound at \((2-\epsilon)k\) answers on a bounded-degree family depending on \(\epsilon\).

Two specified literal sign reads per cell recover its A and C gauge bits and hence every signed clause. The exact sampler enumerates all internal source words conditional on its designated B bit. For bridge endpoint bits \(u,v\) the summed factor is \(B(u,v)=H_{1-u+v}+H_{2-u+v}\). Multiply each cell's two conditional weights by their incoming two-entry sum across \(B\). Their final sum times \(2^{S+1}\) is the full native partition. Sample ports backwards, interiors at fixed ports, and each bridge's private bit with its two original weights. The existing conditional native sampler then draws the shared anchor, path differences, private helpers, optional decorations and free pads. At fixed girth the cell enumeration is constant with respect to \(k\); all subsequent integer bit lengths and work are polynomial in \(S\). The full proposal has second moment one. [Witness and exact full source sampler](../experiments/sign_queries_for_odd_source_cells.py) · [Conditional microscopic draws](../experiments/winding_at_signed_five_row_junctions.py)

The finite controls exhaust 2,673 adaptive local-query states and compare 45 minimax probabilities with the formula. They check all 256 read-budget/signing combinations on three cells, four exact chain partitions against 32,768 source atoms, and the actual generating probability of twelve complete microscopic draws against their normalized printed weights. The general SAT witness operation remains open. [Reproducible checks](../experiments/check_sign_queries_for_odd_source_cells.py)

    python3 -B experiments/check_sign_queries_for_odd_source_cells.py
