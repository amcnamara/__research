# Probing one hidden interval for an exact winding repair

One exact trivial-sector draw on the four-row periodic torus at \(t=2^{-256}\) can be edited to the **exact full twisted native law** at hard axis distance
\[
                            (2+1/1140)w+41
\]
in expected polynomial bit time. This improves the earlier upper coefficient \(2+1/90\). The exact-marginal lower bound is \(2-1/256\) with any fixed additive allowance. [Original residual transport and capacity cut](exact-winding-transport-near-twice-the-circumference.md)

Use the pinned words, sector masses \(m_s\), excess energies \(L_s\) and interval construction of the original transport. A high word has excess above \(w/2\). Write \(b=1+1/1140\) and \(B=\lceil bw\rceil+20\). The high-source parent still clears a prefix at this budget. Its distance is within the claimed cap and its excess drops by at least \(w/5\). Indeed clearing the entire word costs at most \(w+B\) if all charges fit and yields a zero-excess parent. Otherwise clearing a prefix of charge in \([B,B+6]\) saves at least \(B-8\).

## Where a target child can differ from its parent

For a high target \(x\) let \(L=L_1(x)\), let \(a\) be the fraction of columns with three vertical defects, and let \(k_i\) count the horizontal defects on join \(i\). Define
\[
 j=w^{-1}\sum_i\left[(3-k_i)_++3{\bf1}_{k_i=4}\right].
\]
Choose a straight height \(g\) whose crossing row occurs the most. The baseline source \(x\oplus g\) has energy \(L+\delta'w\), where \(\delta'\le\delta=3/2-a\). The alternate source consists of uniform columns. Toggle its sign on the first
```math
 2\min\left(\left\lfloor\#\{i:k_i=4\}/2\right\rfloor,
            \left\lfloor(L-2w)_+/8\right\rfloor\right)
```
full joins. If \(C\) is the cost of replacing the entire baseline by this alternative beyond the initial \(w\) edits, then $`C=L-4\#\{\text{toggles}\}`$. When the second floor limits the number, \(C\le2w+8\). When the first floor limits it, at most one full join remains and \(C\le(3+2a-j)w+4\). In particular
\[
 C\le cw+8,\qquad c=\max(2,3+2a-j).
\]
Also \(C\ge\min(L,2w)>w/2\). If \(C\le B\), the uniform-column alternate is within budget and reduces the excess by \(C\).

Otherwise switch to the alternate on the best cyclic interval of cost at most \(B+12\). Each column costs its vertical excess plus \(k_i\) minus four for a selected toggle. The saved energy is this charge plus two when the chosen crossing row is absent. The weighted-arc average and the two boundary errors of the original proof give distance at most \(w+B+20\) and excess drop \(D\) satisfying
\[
 D\ge B-\delta' w(1-B/C)-8
    \ge w\gamma+8,\qquad \gamma=b-\delta+b\delta/c.
\]
For the last inequality use \(C>B\), \(B\ge bw+20\) and \(8b\delta/c^2<4\). The interval length \(n\) satisfies \(3n\le B+12+jw\) because its total deficit in column charges below three is at most \(jw\). Outside the interval the child can be recovered from its parent using only \(g\) and the overall complement offset.

At \(c=2\) we have \(\gamma\ge1/4\). If \(a\ge1/2\), the same bound follows by first setting \(j=0\), which can only reduce \(\gamma\), and then \(a=1/2\), since the derivative at \(j=0\) is \(1-6b/(3+2a)^2>1/4\). Thus any parent with \(D<w/5\) comes from \(a<1/2\) and \(c=3+2a-j>2\). Throughout the interval from zero to this \(j\), the derivative with respect to \(j\) is at least \(1/16\), using \(\delta\ge1\) and \(c\le4\). Integrating first in \(a\) at \(j=0\), then in \(j\), gives
\[
                  \gamma\ge \tfrac32(b-1)+a/4+j/16 .
\]
Every high-to-parent edge therefore reduces the excess by at least \(w/760\).

## Sampling the incoming mass

Specify one label for each parent-child edge. A drop of at least \(w/5\) uses a uniform probe of the whole pinned child. Every smaller drop uses the deterministic interval, encoded by its start, length, straight height and global complement offset. Fix start zero for the full interval. To test incoming mass at any vertex, choose the uniform or interval branch with equal probability. The uniform branch draws one uniform pinned child. The interval branch guesses a uniform label among \(8w(w+1)\) choices and fills the child outside that interval from the given parent. It can return immediately on the side where an interval label is unavailable.

Fill the first interval column uniformly. After a nonground height use another uniform column. After a ground height take a uniform column with probability \(1/512\) and otherwise choose one of the two ground successors of Hamming distance three uniformly. The atom probability \(p\) of this labelled probe is exactly computable. Discard an unpinned child, a low child, or a child whose computed parent and designated label differ from the guess. If the comparison succeeds, keep the candidate provisionally with probability
\[
                              m(\text{child})/[p\,m(\text{parent})].             \tag{1}
\]
For a uniform label, \(p=1/(2\cdot2^{4w-1})\) and the drop of \(w/5\) gives (1) below \(1/4\) for \(w\ge16\).

For an interval label set \(q=257/256\). A favored transition costs at most \(q\) bits of negative log probability because \((1024/511)^{256}<2^{257}\). Every transition costs at most thirteen bits. At most \((2a+j)w\) transitions in the full word either touch a nonground column or have horizontal size other than three. Including the first-column cost gives
\[
 -\log_2 p\le \log_2[16w(w+1)]+4+q[(b+j)w+33]/3+13(2a+j)w .
\]
The normalized sector partition ratio costs at most \(3+4w\log_2(1+t)\) bits. In (1), \(256D\) pays these charges. The constant per-column margin at \(a=j=0\) is \(384/1140-qb/3>1/550\). The coefficients of \(a\) and \(j\) available from the drop are respectively 64 and 16, exceeding the required 26 and \(13+q/3\). Finally \(4\log_2(1+t)<1/100000\), \(w(w+1)\le2^{24+w/1024}\), and the additional eight units in \(D\) pay 2,048 bits. These bounds give (1) below \(1/4\) at all covered widths. The polynomial factor for selecting the position and length is included.

Given a provisional child, continue sampling incoming probes at that child. Keep the first child exactly when the number of consecutive provisional successes is odd. The increasing excess bounds this chain by 6,081 and the uniform success bound gives constant expected length. Induction from the highest excess assigns each child precisely its residual atom mass. The unused part of a high source goes to its parent. The unused low source mass pairs with the low target residual by exact rejection as in the original transport. Every edge obeys the hard budget, including low pairs at distance at most \(2w\). For \(3\le w<16\) the original replica exchange already fits the stated allowance. The uniform restoration of the spin and free pads gives the desired full native law. [Exact editor](../experiments/interval_proposals_for_exact_winding_transport.py)

The checks enumerate all pinned inputs of widths three and four, then test random and directed records through width 4,096. A forced incoming interval on the width-248 fast wall uses the two actual cold sector traces, computed independently by streaming integer transfer. All 65,536 ground-transition coins and both parities of the residual recursion are checked, together with full lifted draws. [Geometry, exact probabilities and native checks](../experiments/check_interval_proposals_for_exact_winding_transport.py)
