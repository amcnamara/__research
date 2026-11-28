# Exact winding transport at twice the circumference

At \(t=2^{-256}\), given one exact trivial-sector draw on the connected four-row torus of circumference \(w\), an expected-polynomial-bit-time editor produces the **exact complete twisted native law** and changes at most
\[
                                  2w+52
\]
axis-edge defects on every outcome, for every \(w\ge3\). Both input and output include all thermal defects permitted in their respective sectors. A previous capacity cut excludes \((2-1/256)w+O(1)\) even with polynomially many trivial candidates. The final section tightens the constructive upper bound to $(2-2^{-22})w+53$. The minimum radii at widths three and four are seven and ten. [Capacity cut and finite optimal transports](exact-winding-transport-near-twice-the-circumference.md) · [Complete editor](../experiments/twice_the_circumference_for_exact_winding_transport.py)

Pin the first spin to zero to represent each axis record exactly once. Column \(z\) has four bits and vertical defect mask \(\nu_s(z)_i=z_i\oplus z_{i+1}\oplus s{\bf1}_{i=3}\). The joining mask is the XOR of adjacent columns. Write \(D_s\) for the total, \(L_s=D_s-sw\) for excess, and \(m_s=t^{L_s}/\bar Z_s\). The edit cost from \(y\) to \(x\) is \(D_1(x\oplus y)\). There are \(M=2^{4w-1}\) pinned records per sector, with \(1\le\bar Z_s\le8(1+t)^{4w}\). The twisted normalized partition is at least four from its four pinned straight words. A record is high if \(L_s>w/2\). Any two low records in opposite sectors are within \(2w\) by summing their axis weights.

We give the construction for \(w\ge128\). At smaller widths the published \((2+1/1140)w+41\) editor fits the stated cap. Three-step reversals of the moving vertical defect supply the extra energy saving in the construction below. [Earlier interval editor](short-interval-probes-for-exact-winding-transport.md)

## Fixed allocations for nearly regular target paths

The eight one-defect heights in cyclic order are \((0,1,3,7,15,14,12,8)\). A regular eight-join tile has all nine heights on this cycle and every step advances by \(+3\) or \(-3\). Put \(w=8m+r\), \(0\le r<8\), and partition the first \(8m\) joins into full tiles. Reserve the set \(A\) of targets with at most \(K=\lfloor m/2048\rfloor\) exceptional full tiles. Its targets are all high because each regular tile contributes excess 24.

Use the ordinary seven-choice table on each regular tile. Every one of the 2,048 possible local paths has seven distinct zero-ended source fillings of energy at most 24 and cost at most 16. The source lists of different target paths are disjoint, including the initial height label. For an exceptional tile with target endpoints \(a,b\), take the source with zero endpoints and interior equal to the target XOR a ground height minimizing \(|a\oplus h|+|b\oplus h|\). This costs at most 14 edits and increases energy over the target excess by at most 18. Choosing the two endpoints and knowing the source determines the target interior. These are literal finite results proved and checked in the earlier tile construction. [Seven-choice tables and exceptional tiles](exact-target-mass-around-the-fast-winding-paths.md)

Set every source column on the remaining tail to zero. Its \(r\) joins cost at most \(7r\), and its source energy is zero. Given the full tile endpoints, the remaining free target columns number \((r-1)_+\). A reserved target with \(k\) exceptional tiles has exactly \(7^{m-k}\) assigned source words. Each pair costs at most \(16m+7r\le2w+35\) and satisfies \(D_0(y)-L_1(x)\le18k\). Permanently assign mass \(m_1(x)/7^{m-k}\) to each such pair.

This allocation can be sampled from a given source. In the reserved half of an incoming-mass test, guess a uniform exceptional subset of size at most \(K\) among \(N=\sum_{j=0}^K\binom mj\) choices, two uniform endpoint columns for each exception, and the uniform tail interior. If the source seams and tail are zero, invert every tile, checking the guessed exception status, endpoint agreement, periodicity and pin. For a valid pair accept within this half with probability
\[
         2N256^k16^{(r-1)_+}\frac{\bar Z_0}{\bar Z_1}
                          \frac{t^{L_1(x)-D_0(y)}}{7^{m-k}}.              \tag{1}
\]
This is below \(1/4\). Indeed \(N\le2^{m/128}\), \(\bar Z_0/\bar Z_1\le2(1+t)^{4w}\), and the tail costs at most 24 bits in the inverse probe probability. For \(k=0\), \(m\ge16\) already suffices. For \(k>0\), \(m\ge2048\) and the per-tile exponent beyond a factor \(2^{27}\) is bounded by
\[
 1/1000+1/128+(8+256\cdot18)/2048-(2047/2048)(14/5)<-1/2 .
\]
Here \(\log_2 7>14/5\) and \(32\log_2(1+t)<1/1000\). Multiplying (1) by the half-branch probability, the guess probability and the source atom gives exactly the fixed allocation.

## Lowering the excess of every other high record

For a high trivial source, use the original parent that clears a prefix of the twisted copy at extra budget \(w+20\). Its drop is at least \(w/5\) and its cost at most \(2w+40\). This target parent lies outside \(A\). Either the entire word was cleared, or at least \((w+20)/6\) initial columns were cleared, since the column charges are at most six. The resulting zero run has more than \(K\) exceptional full tiles at \(w\ge128\).

Fix a high target \(x\notin A\). Let \(a\) be the fraction of its columns with three vertical defects and define
\[
 j=w^{-1}\sum_i[(3-k_i)_++3{\bf1}_{k_i=4}],\qquad
                         k_i=|x_i\oplus x_{i+1}|.
\]
Every exceptional tile contains a nonground column or a join of size other than three. A column belongs to at most two full tiles and each join to at most one. Thus
\[
                        2a+j>\frac{m}{2048w}\ge\frac1{17500}.            \tag{2}
\]

Use the uniform-column alternate of the earlier interval editor. It toggles sign on an even number of joins of size four. Its extra cost above \(w\) from replacing the baseline \(x\oplus g\) everywhere is \(C\), independent of the straight height \(g\). We have
\[
 \min(L_1(x),2w)\le C\le w\max(2,3+2a-j)+8 .
\]
Specifically choose the first \(2\min(\lfloor\#\{k_i=4\}/2\rfloor,\lfloor(L_1-2w)_+/8\rfloor)\) full joins and write \(c_i=|\nu_1(x_i)|-1+k_i-4{\bf1}_{i\text{ toggled}}\). Then \(C=\sum c_i\), \(0\le c_i\le6\), and \(\sum(3-c_i)_+\le jw\). The latter follows entrywise since a selected full join has charged horizontal cost zero and vertical excess is nonnegative.

Take \(B=w+32\). If \(C\le B\) use the alternate throughout, with drop \(C>w/2\). Otherwise write \(\ell=C/w\). For a straight crossing row at height \(g\), the baseline has edit cost \(w\) and source energy \(L_1+\delta_g w\), with \(\delta_g=2(1-\text{fraction of columns containing that row})\). The four-row average is \(\delta=3/2-a\), since the mean number of vertical defects is \(1+2a\).

First try the straight row with the most occurrences and switch to the alternate on the best interval of cost at most \(B+12\). The cyclic-arc argument gives a drop at least \(w[1-\delta+\delta/\ell]+24\): the arc charges total \(C\), saves \(C+\delta_gw\) in total, has expected saving at least \(B(C+\delta_gw)/C\), and the two boundary joins cost at most eight. If the observed drop is at least \(w/60\), use the uniform whole-child probe below. This already handles \(\ell\le2.9\), since the coefficient is then at least \(1/58\). It also handles \(a\ge1/20\). When \(\ell>2.9\), set \(c=3+2a-j\), so \(c\ge\ell-8/w>2.8\). Replacing \(\ell\) by \(c\) in the lower bound loses less than two energy units. The function \(1-\delta+\delta/c\) is increasing in \(j\) and, at \(j=0\), has derivative \(1-6/(3+2a)^2\ge1/3\) in \(a\). At \(a=1/20,j=0\) it exceeds \(1/60\).

## A saving at every three-step reversal

The remaining case has \(a<1/20\), \(\ell>2.9\). Let \(R\) count cyclic positions whose two incident joins are regular three-steps in opposite directions. The two neighbors are the same ground column. Omit positions zero and \(w-1\) when modifying the source, ensuring nonadjacency within either remaining index parity at odd and even widths.

At each of those \(R-2\) or more eligible positions some straight row \(g\) has the following property. The baseline source at the center is a single spin flip from a uniform column, and that bit changes in both incident target joins. Of the two straight heights neighboring the center's crossing row, their single-bit changes involve different bits, and a three-bit join misses only one. Flipping a qualifying bit makes the source column uniform. It removes two source vertical defects and one horizontal defect on each incident join. In the edit record it merely moves the single vertical crossing and adds one horizontal edit on each join. The local change thus saves four units of energy for two edits.

For each of four rows and two parities take **all** qualifying centers of the specified parity. Write \(s\) for their number in that choice. Their mean over the eight choices is at least \((R-2)/8\). The modified baseline has distance \(w+2s\) and energy \(L_1+\delta_gw-4s\). To switch a column to the uniform alternate, subtract one from its original cost for each affected outgoing join, and subtract the same unit and two per modified center from its energy saving. The resulting charges and savings are nonnegative. An affected join originally had size three and no toggle, and a modified center's original column saving was at least five. The total additional cost and total saving are now \(C-2s\) and \(C+\delta_gw-4s\).

Use the best cyclic interval of modified cost at most \(B-2s+12\). A uniformly placed arc of charged length \(B-2s\), expanded at both endpoints, proves this interval saves at least the corresponding fraction of total saving. Zero-cost columns remain eligible. The two mixed boundary joins add at most eight to either estimate. Hence the parent costs at most \(2w+52\), and its excess drop \(D=L_1(x)-D_0(y)\) obeys
\[
 D\ge w[1-\delta_g(1-1/\ell)]+24
       +2s(1-1/\ell)\frac{\ell-\delta_g}{\ell-2s/w}.                 \tag{3}
\]
This follows by expanding \(4s-\delta_g w+(B-2s)(C+\delta_gw-4s)/(C-2s)-8\). Replacing \(B\) by \(w\) there deducts at least 32 because \(\delta_gw\ge2s\). With \(\ell>2.9\) and \(\delta_g\le2\), the coefficient of \(s\) in (3) is at least \(342/841\). The interval length \(n\) satisfies \(3n\le (1+j)w+44\). The modified charges have total deficit below three at most \(jw+2s\), and the interval costs at most \(w+32-2s+12\).

Choose the row and parity maximizing \(256D-3s\), breaking ties deterministically. Averaging (3) over the choices and using \((256\cdot342/841-3)/8>12\) gives
\[
             256D-3s\ge256w(a/3+3j/20)+12R+5000.                    \tag{4}
\]
Indeed the averaged base is \(1-\delta+\delta/\ell\). Replacing \(\ell\) by \(c\) loses less than two energy units. At \(j=0\) the derivative in \(a\) is at least \(1/3\). The derivative in \(j\) throughout the relevant interval is at least \((29/20)/(31/10)^2>3/20\). The 24-unit allowance in (3) covers the two-unit replacement and the two omitted reversal sites, leaving more than 5,000 bits. In particular every high generic child exceeds its parent's energy by at least \(w/120000\), by (2) and (4). A realized drop of at least \(w/60\) may again use a uniform child probe.

## Paying for a specified child

The other half of the incoming-mass test proposes a generic edge. Split this half equally between a whole pinned child, drawn uniformly, and a labelled interval. For a uniform child the elementary probability is \(p=1/(4M)\). When the child is high and unreserved and has exactly the current parent and designated label, accept provisionally with probability
\[
                          \frac{m(\text{child})}{p\,m(\text{parent})}.       \tag{5}
\]
The \(w/60\) drop makes (5) smaller than \(1/4\) on the uniform branch for \(w\ge128\).

For the interval branch choose one of four heights, an index parity, a cyclic start, a length from zero through \(w\), and a global offset from \(\{0,15\}\). Outside the interval XOR the given source with the height and offset. At the selected parity, excluding the two omitted endpoints, mark positions next to the interval and any position whose two neighbors are an identical ground height, whose present column is \(g\) or its complement, and whose Hamming distance to that neighbor is two. A genuine modified center outside the interval is always marked. At an unmodified marked center away from the interval the original outgoing join has size two. There are at most \(s+jw+2\) marks. At each choose uniformly to leave the bit pattern alone or to flip one of the four bits. This gives every required outside reconstruction and costs at most \(3(s+jw+2)\) bits. Its decisions are independent at the nonadjacent positions.

Fill the interval interior from its start. Begin uniformly. A nonground predecessor also uses a uniform next height. After a ground predecessor with no three-step direction available, give the two regular successors equal shares of probability \(1-1/4096\) and use uniform noise otherwise. With a known direction use uniform noise with probability \(1/4096\), reverse with probability \(1/2048\), and otherwise keep that direction. The first column costs four bits. Each continuation costs at most \(1/900\) bits, each reversal at most eleven, and every step at most sixteen. Each transition failing to be a regular three-step can force one subsequent direction initialization at cost at most two more bits. There are at most \((2a+j)w\) failing transitions. Thus the negative log probability of the labelled candidate, including both branch choices, is at most
\[
 \log_2[64w(w+1)]+3(s+jw+2)+6+n/900
                                      +11R+18(2a+j)w.                \tag{6}
\]
The single prescribed outside choice and the exact transition probabilities of the inside path determine its elementary probability \(p\) in polynomial bit work. Reject a noncanonical pin, parent or label.

Subtract (6) from (4), using the length bound. After paying for the outside marks, the remaining coefficients of \(a,j\) are at least 34 and 17, respectively. By (2) this leaves at least \(17w/17500\) bits before paying the \(w/2700\) continuation cost and the normalization of at most \(3+w/100000\) bits. Their difference exceeds \(w/2000\). Finally \(w(w+1)\le2^{28+w/4096}\), since \(2^{w/8192}\ge(w+1)/16384\). The additive allowance in (4) covers the fixed terms. This bounds (5) by \(1/4\) for every valid interval probe. The one representation checked for each child prevents multiple labels from charging the same edge.

## The joint law and the complete draw

The reserved allocations use up part of each source atom. On the remaining high vertices direct each edge from child to its lower parent and process them in decreasing excess. Send each high vertex's own mass minus its reserved and incoming allocations to its parent. A generic parent always lies outside the reserved target set. A designated child's unreduced weight divided by its parent is exactly its elementary probe probability times (5). The reserved half and generic half each have conditional success at most \(1/4\), so all incoming allocations together leave at least \(3/4\) of each generic atom. This also establishes nonnegative residuals in the abstract transport. After all high and reserved vertices have been matched, the two residual low sets have equal total mass. Couple them by their normalized product.

This transport has an exact conditional sampler given a specific source. At a generic vertex, a successful reserved test immediately supplies its leaf. A provisional generic child is retained if a fresh incoming test at that child returns empty. If the first generic child leads to further provisional successes, keep the first child precisely when the number of consecutive successes, including any final successful reserved leaf, is odd. Induction on excess gives each generic child's residual mass divided by the parent's mass and each reserved pair exactly its fixed allocation. The generic recursion climbs by at least \(w/120000\), and the provisional success bound gives constant expected depth. Use the parent at an unmatched high source. At an unmatched low source draw exact targets until a low one has an empty incoming test. The low mass is at least \(1-2^{-124w}\), and each low incoming test is empty with probability at least \(3/4\). Therefore the only unbounded retry has bounded mean. All output distances obey the claimed cap.

The two homogeneous cold transfers use integer periodic return columns. The implementation multiplies the horizontal Hamming weight one bit at a time and caches return columns at square-root spacing, rebuilding just one short interval during each draw. The transfer integers, exact probabilities and random-integer operations all have polynomial bit complexity. Finally choose the global spin and the \(48w\) private pads uniformly, which gives the precise conditional native law on each axis record. [Printed model and native lifts](cold-clause-histograms-in-the-periodic-winding-sector.md)

The checker replays all sixteen local three-step reversals and 1,048,576 direction coins. It tests 329 generic parents, including ten specified interval reconstructions through width 8,193. These recover 113 changed outside spins among 119 possible marks. It checks 32 reserved and generic stopping paths, six exact periodic transfer comparisons, and eleven complete native words, including widths 128 and 133 with the new transport active. [Reproduction suite](../experiments/check_twice_the_circumference_for_exact_winding_transport.py)

## A strict improvement in the leading coefficient

The same construction actually keeps
\[
              d_{\rm axis}\le2w-\lfloor w/2^{22}\rfloor+52
                        \le(2-2^{-22})w+53 .                           \tag{7}
\]
The implementation uses this budget. Here is the accounting when \(h=\lfloor w/2^{22}\rfloor>0\). The original bounds above apply unchanged at \(h=0\).

* Use low excess cutoff \(2L_s\le w-h\) in both sectors. The previous low-pair triangle inequality now gives distance at most \(2w-h\). A newly high word with \(w-h<2L_s\le w\) may use the opposite zero word as its parent. The distance is at most \(w+L_s\le3w/2\), the drop is \(L_s\), and the target parent of a source is outside the reserved family. Rejection at a low source still has bounded mean, since the excluded target mass is at most \(Mt^{(w-h)/2}\).
* On the first \(c_h=\lceil h/2\rceil\) reserved tiles use the compressed seven-choice table for each regular tile. It costs at most twelve edits and at most 32 source energy. An exceptional tile costs at most fourteen, so every one of these positions saves at least two from the previous sixteen-edit budget. The reserve meets (7), including the short tail. Its extra energy charge is at most \(8c_h\). Since \(c_h\le m/4096\), the per-tile exponent in (1) for \(k>0\) increases by at most \(1/2\). The explicit exponent before the increase, using the preceding displayed fractions, is below \(-1/2-1/32\). Thus the reserved factor still fits even with the tail. For \(k=0\) the exponent is at most \(1/1000+1/128+1/2-14/5<-2\). Here \(m\ge2^{19}\).
* Reduce both the high-source prefix budget and the high-target interval budget by \(h\). The cleared source prefix still excludes the reserved family. In the target calculation trim each parity's ordered list of qualifying centers to at most \(\lfloor(w-h)/2\rfloor\) before switching the interval. The latter budget stays positive. At most \(h/2+1\) centers are removed per choice. For \(C>B\), reducing the unmodified baseline budget deducts at most \(3h\) from its drop since \(C>w-h\). The two uniform-probe tests \(\ell\le2.9\) and \(a\ge1/20\) continue to clear the \(w/60\) threshold, using \(1/58-3/2^{22}>1/60\) and \(-9/20+29/62-3/2^{22}>1/60\). If \(C\) falls between the old and new budgets, the same arc argument applies with the new budget because it is strictly below \(C\).
* In the remaining case \(\ell>2.9\), reducing \(B\) deducts at most \(3h\) from the switched-parent drop before endpoint errors. Its coefficient is \(1+(\delta_g-2s/w)/(\ell-2s/w)\le1+2/1.9<3\). In the eight-choice average the trimming costs at most \((256\cdot342/841-3)(h/2+1)\) bits. Consequently (4) holds with its constant 5,000 replaced by \(4800-820h\). The interval upper length and outside-mark code still hold, including any genuine centers left unmodified. In particular such unmodified regular reversals have outgoing size three and do not create spurious marks of size two.
* The available per-column margin after the label-selection price remains positive because
\[
       \frac{17}{17500}-\frac1{2700}-\frac1{100000}
                         -\frac1{4096}-\frac{820}{2^{22}}>0 .
\]
The parent drop is at least \(w/150000\) using \(3/(20\cdot17500)-820/(256\cdot2^{22})>1/150000\). Thus the conditional residual sampler terminates with the same output law and bounded expected number of probes.

The strict-radius checks use exact rational inequalities, integer budget thresholds through width \(10^{12}\), three prescribed finite compressed decodes and 27 finite parent replays with positive budget deductions. The full native draws listed above were run at smaller widths where \(h=0\). [Executable coefficient and finite controls](../experiments/check_twice_the_circumference_for_exact_winding_transport.py)
