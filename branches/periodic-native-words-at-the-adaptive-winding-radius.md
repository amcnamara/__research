# Periodic winding words at a hard repair radius

On the connected four-row frustrated torus at \(t=2^{-256}\), adding \(127w/512\) edits to the minimum sector-changing distance \(w\) still gives exponentially growing reverse importance moment. At the smaller radius \((1+13t)w\), where clipping an independent draw gives exponentially small total variation error, the best possible asymptotic log moment per column is within \(2^{-116}\) bits of 384. The lower bounds allow an editor to inspect all of its \(R\) exact trivial-sector candidates, use the whole formula, and output any native lift within the stated axis-edge distance of any candidate. The candidates can have arbitrary dependence. The rates at the smaller radius assume polynomial \(R\). [Connected native clauses and exact sampler](cold-clause-histograms-in-the-periodic-winding-sector.md) · [Clipped law and finite full-word scores](rare-native-words-after-an-adaptive-winding-repair.md)

## The least input energy needed to reach a moving wall

Represent a defect record by periodic four-bit spin columns, pinning the first spin. The vertical mask of a column \(z\) is \(\nu_s(z)_i=z_i\oplus z_{i+1\bmod4}\oplus s\,{\bf1}_{i=3}\) in sector \(s\). Each horizontal mask is the XOR of neighboring columns. Let \(D_s\) be total axis defect count and \(H\) the horizontal count. The complete target assigns probability \(P_1(x)=t^{D_1(x)}/Z_1(t)\) to the event that its defects are \(x\), including both global spin lifts and every assignment of the \(48w\) free pad bits. The input law \(P_0\) has the same form with trivial vertical period. The physical clause loss of every target lift is \(8w+D_1(x)\). [Column law and partition functions](straight-walls-on-the-cold-four-row-torus.md)

Fix an integer \(L\ge1\). For \(8L\mid w\), use the following cyclic spin masks with \(L\) consecutive columns per mask.
\[
                           0,\ 1,\ 3,\ 7,\ 15,\ 14,\ 12,\ 8.
\]
Call the resulting defect \(x\). There is a single vertical defect in every column. Its row advances once every \(L\) columns and visits all four rows equally. Each advance changes exactly one horizontal bit, including at the periodic join. Thus \(D_1(x)=w+w/L\). At all other widths use the same sequence for \(m=8L\lfloor w/(8L)\rfloor\) columns and pad to \(w\) with zero columns. Then \(H(x)=m/L\).

For a possible source \(y\), the corrective word \(h=x\oplus y\) has vertical mask \(\nu_1(h_j)\), horizontal count \(H(h)\) and distance \(D_1(h)\) from \(x\) to \(y\). If this distance is at most \(w+r\), every corrective vertical mask is odd and \(H(h)\le r\). On a contiguous segment of \(d\) regular columns with a constant corrective spin, a singleton corrective mask agrees with the target row at most \(d/4+3L/4\) times. Indeed, full periods each give \(L\) matches and a remainder of \(a<4L\) columns gives at most \(\min(a,L)\le a/4+3L/4\). The input vertical cost is two per mismatched singleton. A three-bit corrective mask costs at least two on every column. Thus each constant segment contributes at least \(3d/2-3L/2\) input vertical defects. Also \(H(y)\ge H(x)-H(h)\).

On the full periodic sequence, any nonconstant \(h\) has at most \(H(h)\) cyclic constant segments. If \(h\) is constant the four row totals balance exactly, giving vertical cost at least \(3w/2\). Consequently
\[
 D_0(y)\ \ge\ (3/2+1/L)w-(1+3L/2)r.                             \tag{1}
\]
For an arbitrary width the regular prefix has at most \(H(h)+1\) constant pieces. Discarding its complement costs at most \(12L\) in the vertical bound, and \(H(x)\ge w/L-8\). Therefore (1) holds with an additional subtraction of \(22L\) for all widths. This is a fixed boundary cost for each chosen \(L\).

On the full periods the linear profile (1) is attained for every multiple of eight \(r\) from zero to \(w/L\). At \(r=0\) take \(h=0\). For \(r>0\), divide the cycle into \(r\) blocks of length \(L(4q_i+1)\) with integers \(q_i\ge0\) summing to \((w/L-r)/4\). Give block \(i\), starting at zero, the corrective spin in position \(i\bmod8\) of the cycle. Its row matches the target throughout the first run and then on one run per full four. The different possible spin complements after four advances have the same vertical mask and the same next horizontal flip. All \(r\) joins of the corrective word therefore cancel target flips, including its closing join. Direct summation gives \(D_1(h)=w+r\), vertical input cost \(6L\sum_i q_i\), and \(H(y)=w/L-r\). This proves equality in (1). Rounding \(r\) down to a multiple of eight costs at most \(8(1+3L/2)\) in this minimum for fixed \(L\).

## Pricing the event under an arbitrary editor

Let \(Q\) be the actual complete output law. Cauchy–Schwarz on the set of lifts with defect \(x\) gives \(C=\sum P^2/Q\ge P_1(x)^2/Q(x)\), where \(Q(x)\) is the whole event mass. A missing target atom has infinite cost. The untilted target transfer gives \(Z_1(t)\le8[t(1+t)^4]^w\). Hence
\[
                    P_1(x)\ge \frac{t^{w/L}}{8(1+t)^{4w}}.
\]
Write \(B_x\) for the trivial words within the hard radius \((1+b)w\). The union bound \(Q(x)\le R P_0(B_x)\) uses only the specified single-candidate marginals. There are at most eight choices for the pinned first column of \(h\). Its horizontal bit flips determine its remaining columns. For \(0\le b\le2\) this gives at most \(8\,2^{4H_2(b/4)w}\) candidates in \(B_x\), by the binomial tail sum on \(4w\) bits. Here \(H_2\) is binary entropy. With \(Z_0(t)\ge1\), (1) gives
\[
 C\ \ge\ \frac{t^{22L}}{512R}
 \left[\frac{t^{-[3/2-1/L-(1+3L/2)b]}}
 {2^{4H_2(b/4)}(1+t)^8}\right]^w .                             \tag{2}
\]
At \(8L\mid w\), the prefactor is \(1/(512R)\). This calculation includes all allowed backtracking, source selection and formula-dependent editing.

Take \(b=13t\), \(L=2^{126}\), independent of \(w\). The entropy cost is at most \(b\log_2(4e/b)<256b\). Also \(8\log_2(1+t)<16t\). The deficit in the per-column log base of (2) from 384 is at most
\[
                256[1/L+(1+3L/2)b]+256b+16t <2^{-116}.
\]
Let \(C^*_w\) be the infimum over admissible editors with at most \(R(w)\) candidates, where \(1\le R(w)\le\operatorname{poly}(w)\). A single uniformly chosen straight repair is admissible even at distance \(w\). Its rate gives the following enclosure.
\[
 384-2^{-116}\ \le\ \liminf_w\frac{\log_2 C^*_w}{w}
 \ \le\ \limsup_w\frac{\log_2 C^*_w}{w}
 \ \le\ 384+8\log_2(1+t).
\]
The lower limit accounts for the fixed padding cost at every width. With this choice of \(L\) it is an asymptotic estimate at very large widths. The finite width-four clipped calculation is separate. [Straight-wall rate](straight-walls-on-the-cold-four-row-torus.md) · [Width-four clipped law](rare-native-words-after-an-adaptive-winding-repair.md)

## A quarter-width scale at the printed activity

Choose \(L=2\), \(b=127/512\), and write \(k=2-4b=129/128\). The target has excess at most \(w/2\). Every accessible trivial source has \(D_0\ge kw-44\). To bound the mass of all such sources, use the auxiliary activity \(s=2/5\). Its transfer is \(T_{ab}=s^{|\nu_0(a)|+|a\oplus b|}\). The rational vector \(v=T^8{\bf1}\) satisfies \(Tv\le(13/10)v\) entrywise. This sixteen-row certificate and the periodic trace bound give \(Z_0(s)\le8(13/10)^w\). Since \(t<s\),
\[
 P_0(B_x)\le8(13/10)^w(t/s)^{kw-44},\qquad
 C\ge\frac{(t/s)^{44}}{512R}
       \left[\frac{t^{1-k}s^k}{(13/10)(1+t)^8}\right]^w.          \tag{3}
\]
The base-two log of the bracket is \(2-(129/128)\log_2(5/2)-\log_2(13/10)-8\log_2(1+t)>1/4\). The strict gap absorbs the fixed factor for sufficiently large \(w\). Thus every adaptive editor at any \(b\le127/512\) has \(C\ge2^{w/4}/(512R)\) for all sufficiently large widths, and already on every full period \(16\mid w\). Finding the minimum sufficient radius for polynomial full moment remains open.

The checker independently minimizes the input energy on the closed sixteen-state strip while retaining the exact edit count. It compares the resulting profiles to exhaustive enumeration of 67,584 source words, verifies 72,960 constant-segment inequalities and 190 budget controls, certifies all sixteen positive-vector ratios and both rate estimates with rational arithmetic, and checks the printed clause losses of ten complete 32-column words. [Exact checker](../experiments/check_periodic_winding_repair_profiles.py)

    python3 -B experiments/check_periodic_winding_repair_profiles.py
