# A hard winding repair with almost unit reverse moment

On the connected frustrated four-row torus at \(t=2^{-256}\), one exact trivial-sector draw suffices for a polynomial-time proposal \(Q\) satisfying
\[
 d_{\rm axis}\le\lfloor1.27w\rfloor\quad\text{on every draw},\qquad
 C(\pi,Q)=\sum_{z}\frac{\pi(z)^2}{Q(z)}=1+O(2^{-w}).
\]
Here \(\pi\) is the complete twisted native law, including the spin lift and all private pads. Both drawing and exact proposal-atom scoring take polynomial bit work, with expected polynomial cost for drawing random integers. Every twisted word has positive proposal mass. The known exponential obstruction to polynomial reverse moment reaches \((1+127/512)w\). Exact sampling from one trivial input has a different obstruction reaching \((2-1/256)w+O(1)\). [Shorter-radius lower bound](periodic-native-words-at-the-adaptive-winding-radius.md) · [Exact-marginal bounds](exact-winding-transport-near-twice-the-circumference.md)

## A nearby source for a rare target

Pin the first spin in column zero to zero by overall complementation. Write \(m_0(y)=t^{D_0(y)}/\bar Z_0\) and \(m_1(x)=t^{L(x)}/\bar Z_1\), where \(L(x)=D_1(x)-w\) is the excess over the least possible twisted axis energy. The number of pinned records per sector is \(M=2^{4w-1}\), and \(1\le\bar Z_s\le8(1+t)^{4w}\). The edit distance from \(y\) to \(x\) is \(D_1(x\oplus y)\). Put \(b=27/100\). Call a target high when \(L>bw/2\).

For every high target and every \(w\ge200000\), there exists a pinned source \(y\) satisfying
\[
 d_{\rm axis}(x,y)\le w+\lfloor bw\rfloor,\qquad
                       2L(x)-D_0(y)\ge w/25.                     \tag{1}
\]
All candidates used here come from the same polynomial-size menu. Choose one of the four pinned straight heights \(g\) and any cyclic interval \(I\), including the full and empty intervals. Set the source columns to zero on \(I\) and to \(x_j\oplus g\) elsewhere, then restore the overall pin. Write the result as \(P_{g,I}(x)\).

If \(L\le\lfloor bw\rfloor\), take \(I\) to be the entire circle. Otherwise choose the straight crossing row occurring in the most vertical target defects. Its number of occurrences is at least \(w/4\). The unmodified source \(x\oplus g\) is at distance \(w\) and has energy \(L+\delta w\), where \(\delta=2(1-\text{occurrences}/w)\le3/2\). For column \(j\), let \(c_j\) be the excess vertical target energy plus the number of horizontal defects at the next join. Thus \(0\le c_j\le6\) and \(\sum c_j=L\). Clearing columns spends \(c_j\) additional edits and saves \(s_j=c_j+2{\bf1}_{\text{crossing row absent}}\) in source energy, counting joins with both endpoints under the same choice. Across the two endpoints, either total incurs an error of at most eight.

Set \(B=\lfloor bw\rfloor-20\). A uniformly placed arc of length \(B\) on a circle with successive segment lengths \(c_j\), enlarged to include each touched column, costs at most \(B+12\). Each column, including any with zero charge, is included with probability at least \(B/L\). Some interval therefore saves at least \(B(L+\delta w)/L\) before endpoint errors. Its distance is at most \(w+B+12+8\). For \(l=L/w>b/2\), since \(B<L\), this gives
\[
 2L-D_0(y)\ge
 w\left(l+b-\frac32+\frac{3b}{2l}\right)
    -21\left(1+\frac{3}{2l}\right)-8 .
\]
The coefficient is at least \(2\sqrt{3b/2}+b-3/2>0.042\). The additive deduction is less than 300, so (1) holds for the stated widths. In the whole-circle case \(D_0(y)=0\) and high targets have \(2L>bw\).

## The proposal and its full moment

Use the given exact source \(Y\) once. With probability \(1-2^{-w}\) draw an independent exact target \(X\) by the periodic sixteen-column-state transfer. Emit \(X\) if its distance from \(Y\) is within the cap. Otherwise emit the pinned columns of \(Y\) in the twisted sector. This last operation inserts a straight seam and costs exactly \(w\).

With the remaining probability draw a uniform pinned candidate \(x\), a uniform straight height, a uniform start column, and a uniform length in \(\{0,\ldots,w\}\). This indexes \(F=4w(w+1)\) equally likely menu choices, counting repeated full and empty intervals. Emit the candidate when \(Y=P_{g,I}(x)\) and its distance meets the cap. On every other outcome insert the same straight seam. The independent branch gives every target positive probability, since the source with the same pinned columns is always in its ball.

For a low target \(x\), every source with \(D_0\le bw/2\) is in the edit ball by the triangle inequality on binary edge records. The excluded source mass is at most \(Mt^{bw/2}\le2^{-30w}\). Thus
\[
 Q(x)\ge(1-2^{-w})(1-2^{-30w})m_1(x).
\]
For a high target choose the witness in (1). The uniform branch gives \(Q(x)\ge 2^{-w}m_0(y)/(MF)\), even if only one menu entry supplies that witness. The sum over high targets consequently satisfies
\[
 \sum_{x\ {\rm high}}\frac{m_1(x)^2}{Q(x)}
 \le 2^wM^2 F\,8(1+t)^{4w}t^{w/25}=O(2^{-1.2w}).
\]
The low contribution is at most \([(1-2^{-w})(1-2^{-30w})]^{-1}\). Cauchy–Schwarz gives \(C\ge1\). After either branch, draw a fair overall spin and the \(48w\) independent fair pads. Both target and proposal have the identical uniform lift conditional on the axis record, so the displayed moment is also the full native moment. [Printed clauses and native loss](cold-clause-histograms-in-the-periodic-winding-sector.md)

## Exact probability of the emitted word

For each fixed pinned target \(x\), the primary branch has mass \(m_1(x)m_0(B_x)+m_0(x)[1-m_1(B_x)]\), using the edit ball in the appropriate opposite sector. A transfer with one running edit budget computes both ball masses. In the secondary branch sum \(m_0(P_{g,I}(x))\) over menu entries with a feasible edit to \(x\), and divide by \(MF\). This is the candidate-emission probability. For the fallback add \(m_0(x)(1-N(x)/(MF))\), where \(N(x)\) counts all candidate and menu pairs that would match source \(x\) within budget.

For one menu entry and an overall offset \(c\in\{0,15\}\), a preimage requires \(x_j=c\) everywhere in \(I\). The difference between candidate and given source then has constant column \(g\oplus c\) outside \(I\) and is free inside. Count those pinned periodic difference words with total twisted energy at most the cap. The two offsets describe disjoint raw parent equalities. The same sixteen-state transfer with an integer budget gives the exact count. Summing over the polynomial menu computes the entire marginal proposal atom, including fallback coincidences. For a complete native word divide its pinned-record score by \(2^{48w+1}\). All transfer integers have polynomial bit length. [Sampler and scorer](../experiments/short_winding_repair_with_full_moment.py)

The checker tests 35,524 high records against the hard distance and finite additive energy estimate, including every pinned word of widths three and four that meets the threshold. At width three it constructs all 2,048 mixture atoms by direct counting, with 8,192 eligible independent pairs and 98,304 uniform candidate and menu pairs. It compares twelve resulting atom probabilities with the independent budget transfer and verifies sixty complete native proposals on the printed clauses. [Reproduction suite](../experiments/check_short_winding_repair_moment.py)
