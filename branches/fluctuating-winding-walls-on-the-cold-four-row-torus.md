# Fluctuating winding walls on the cold four-row torus

On the frustrated four-row NO torus of even width \(w\), draw a simple directed dual wall with probability proportional to \(t^{|W|}\), enforcing both target periods. Draw the exact trivial defect sector independently and toggle the wall. At the native activity \(t=2^{-256}\), the resulting complete old-word proposal has reverse importance second moment \(e^{\Theta_t(w)}\). Every target word has positive proposal probability. The statistic separating the measures counts columns containing three vertical defects. In the long-strip limit its density starts at \(4t^4+O(t^5)\) for the target and \(2t^4+O(t^5)\) for the proposal. [Native clause printer and four-Pfaffian sampler](cold-clause-histograms-in-the-periodic-winding-sector.md)

In fact for every \(0<t\le1/100\) and **any independent wall with exactly one vertical primal crossing in each column**, the full moment is at least
\[
       \frac{(1-16e^{-t^4w/40})_+^2}{16}\,e^{t^4w/8}.
\]
The wall law may correlate its entire route and use the printed formula. Choosing among \(R\) candidate repairs with the specified independent wall and trivial-input marginals costs at most a factor \(R\) in this lower bound. Individual candidates can have different wall laws and be dependent across the menu. The exponent involves \(t^4=2^{-1024}\) at the printed activity. Small strips exhibit a much smaller cost than the straight-wall repair. [Straight-wall moment and edit-budget comparison](straight-walls-on-the-cold-four-row-torus.md)

## Exact wall, defect and old-word laws

Represent a column by four spin bits \(x\). Its vertical defect mask is \(\nu_s(x)_i=x_i\oplus x_{i+1\bmod4}\oplus s{\bf1}_{i=3}\). The target uses \(s=1\) and the trivial law uses \(s=0\). Horizontal masks are \(x_j\oplus x_{j+1}\) with cyclic column indices. Write \(D_s(x)\) for the total axis defect count. Every defect has two spin lifts and \(48w\) free pad bits. Each lifted NO word fails exactly \(8w+D_1(x)\) of the \(96w\) printed clauses. The spin and pad multiplicities are common to every defect.

Let \(G=\{h:|\nu_1(h)|=1\}\). Its eight words encode four crossing rows together with the choice of spin lift. A directed wall is a cyclic sequence in \(G\) with \(h_{j+1}\ne\overline h_j\). Its horizontal dual crossing in column \(j\) is the one in \(\nu_1(h_j)\). The vertical dual arc to the next crossing uses the rows in \(h_j\oplus h_{j+1}\). At unequal crossing heights the two possible lifts give the two simple arcs. At equal heights only the empty arc is allowed. The excluded complement transition would traverse an entire vertical cycle. Closing at the same lifted word enforces the even vertical dual period as well as the one horizontal winding. Equivalently, lift each signed vertical increment in \(\{0,\pm1,\pm2,\pm3\}\) to the integer line. Their sum must be zero modulo eight. The initial height is a labeled column's crossing, so each wall has exactly the two global spin lifts.

Put \(H_{xy}=t^{|x\oplus y|}\), \(K_{hk}=H_{hk}{\bf1}_{k\ne\overline h}\) on \(G\). The wall mass is \(Z_W=t^w\operatorname{tr}(K^w)/2\). The other partition functions are \(Z_s=\operatorname{tr}(T_s^w)/2\), with \(T_s(x,y)=t^{|\nu_s(x)|}H_{xy}\). Pick the initial spin word with its first bit fixed to zero and with probability proportional to its powered diagonal entry. At each step select the next column with its transition weight times its remaining transfer back to the chosen start. This draws both factors exactly with polynomial bit work at the fixed rational activity. XOR the two spin records, add a fair global bit and draw every free pad fairly. The diagonal defects follow from the triangular faces. [Height sampler and exact marginal score](../experiments/directed_walls_on_the_cold_torus.py)

Writing \(z\) for the target defect, its law is \(P(z)=t^{|z|}/Z_1\). The proposal law satisfies
\[
 F(z)=\sum_W t^{2|W\setminus z|},\qquad
 \frac{Q(z)}{P(z)}=\frac{Z_1 F(z)}{Z_W Z_0},\qquad
 C=\mathbb E_P F\,\mathbb E_P(1/F).
\]
Each admissible wall contributes because its difference with \(z\) is in the trivial sector. The formula follows from \(|W|+|z\mathbin\triangle W|-|z|=2|W\setminus z|\). An eight-state trace with the observed adjacent columns fixed evaluates each atom. With the exact lifts the complete-word moment equals \(C\). Every other lift preserving the emitted defects has moment at least \(C\). The four straight walls have combined probability at least \((1+2t+2t^2+2t^3)^{-w}\), by the common row sum of \(K\). Their conditional law is uniform, so the straight-wall upper bound also supplies \(C\le e^{O_t(w)}\).

## A statistic observable on the native output

Write \(N_3\) for the number of columns with three vertical defects. For a fixed wall crossing row \(r\) and an untwisted column \(y\), the indicator is
\[
             I_r(y)={\bf1}_{|\nu_0(y)\oplus 2^r|=3},
\]
where \(2^r\) denotes the corresponding one-bit mask. Row-rotation symmetry gives \(\mathbb E_0 I_r=\mathbb E_0|\nu_0|/4\) for every row, even at a fixed finite circumference. Indeed a zero mask contributes zero, a two-bit mask contributes for two of the four crossing rows, and a four-bit mask contributes for every row. A wall chosen independently of the trivial draw has this same mean for each observed column.

To obtain finite exponential tails, use the symmetric transfer \(S_s(x,y)=t^{(|\nu_s(x)|+|\nu_s(y)|)/2}H_{xy}\). The horizontal matrix is the fourth tensor power of the two-by-two matrix with diagonal one and off-diagonal \(t\), hence positive definite for \(0<t<1\). The symmetric transfer and any positive diagonal rescaling retain this property. If a state indicator \(I\) receives weight \(\alpha\), rescale both sides of the transfer by the diagonal \(\alpha^{I/2}\). The derivative of its log Perron eigenvalue with respect to \(\log\alpha\) is the probability of \(I\) under the squared normalized Perron vector. This follows by differentiating its simple eigenvalue and using the eigenvector equation on both sides.

### The target

The eight columns outside \(G\) all have three defects. In either class the sum of horizontal weights to its own class and to the other class, respectively, is
\[
 A=1+2t+2t^2+2t^3+t^4,\qquad B=2t(1+t)^2.
\]
The two-class symmetric transfer, after removing a common \(t\) and tilting the three-defect columns, is
\[
 \begin{pmatrix}
 A & \sqrt\alpha\,tB\\
 \sqrt\alpha\,tB & \alpha t^2 A
 \end{pmatrix}.
\]
Its positive vector lifts to a positive eigenvector of the full matrix by the two class row sums. For \(4/5\le\alpha\le1\) the eigenvalue \(L\le(1+t)^4\) by the row sums. The ratio of the second amplitude to the first is \(r=\sqrt\alpha\,tB/(L-\alpha t^2 A)\ge(19/10)\sqrt\alpha\,t^2\). Thus the tilted probability \(r^2/(1+r^2)\) is at least \((7/2)\alpha t^4\). At \(\alpha=1\) this ratio gives the claimed leading probability \(4t^4+O(t^5)\).

Integrating the derivative from \(4/5\) to one gives a log eigenvalue decrease of at least \(7t^4/10\) on tilting down. A sixteen-state positive-definite trace lies between its largest eigenvalue to the power \(w\) and sixteen times that value. Exponential Markov on \((4/5)^{N_3}\) therefore gives
\[
                P(N_3<3t^4w)\le16e^{-t^4w/40},
\]
using \(7/10-3\log(5/4)>1/40\).

### Any fixed sequence of crossing rows

Tilt the trivial sector by \(I_r\) at one fixed crossing row, with \(1\le\alpha\le5/4\). Its Perron amplitudes at both uniform spin columns are equal by complementation. Set them to one, let \(M\) be the largest other amplitude, and let \(M_2\) be the largest amplitude at Hamming weight two. The top eigenvalue is at least one by a uniform diagonal entry. Every nonuniform column has a vertical amplitude factor at most \(\sqrt\alpha\,t\). Its horizontal sum to the two uniform states is at most \(t+t^3\), and equals \(2t^2\) at Hamming weight two. The eigenvector equation gives
\[
 M\le\sqrt\alpha\,t(t+t^3)+\alpha t^2(1+t)^4M,\qquad
 M_2\le\sqrt\alpha\,t\,[2t^2+\sqrt\alpha\,t(1+t)^4 M].
\]
For \(t\le1/100\) these imply \(M\le1.01\sqrt\alpha\,t^2\), \(M_2\le2.1\sqrt\alpha\,t^3\). The indicator marks four columns of Hamming weight one or three and four of weight two. The two uniform amplitudes contribute two to the normalization, so the tilted probability is at most \(2M^2+2M_2^2\le2.1\alpha t^4\). At \(\alpha=1\) each column of weight one or three also has amplitude at least \(t(t+t^3)/(1+t)^4\) by its two uniform neighbors and the Perron row-sum upper bound. These estimates give the leading proposal probability \(2t^4+O(t^5)\).

For a varying prescribed sequence \(r_j\), rearrange the tilted cyclic trace as the trace of the product of \(S_0^{1/2}\alpha^{I_{r_j}}S_0^{1/2}\). Each positive-definite factor has the same operator norm by row rotation. This is the fixed-row tilted eigenvalue, since switching the order of the two square factors gives the same spectrum. The trace of the product is bounded by sixteen times the product of the norms. The unweighted trace is at least the unweighted Perron eigenvalue to the power \(w\). Integrating the fixed-row derivative bounds the log eigenvalue increase at \(\alpha=5/4\) by \(21t^4/40\). Thus uniformly over every crossing sequence,
\[
             Q(N_3\ge3t^4w\mid W)\le16e^{-t^4w/8},
\]
since \(3\log(5/4)-21/40>1/8\). Averaging over independent walls preserves this estimate. A union bound covers any selection from the stated menu. Cauchy–Schwarz on \(N_3\ge3t^4w\) proves the full-moment lower bound.

## Exact small strips

The integer Walsh convolution on the \(2^{4w-1}\) pinned spin words computes the full pushforward. Summing \((P-Q)^2/Q\) by equal atom weights gives an exact rational excess \(C-1\), including at \(t=2^{-256}\). The width-three control has odd circumference and the width-four control is in the asserted even family. At the cold activity each displayed coefficient of \(t^4\) is within \(10^{-8}\) of its exact value. Drawing the exact twisted transfer gives \(C=1\) at both widths and activities.

| Width | Directed walls | Directed \(C\) at \(t=1/2\) | Straight \(C\) at \(t=1/2\) | Directed \(C\) at \(t=2^{-256}\) | Straight \(C\) at \(t=2^{-256}\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 172 | 1.20119532 | 1.44877808 | \(1+(1\pm10^{-8})t^4\) | \(9\pm10^{-8}\) |
| 4 | 1,204 | 1.27246251 | 1.83507386 | \(1+(6\pm10^{-8})t^4\) | \([1.99999999,2)\,2^{512}\) |

The checker enumerates the two homology conditions independently from signed arcs. It rejects 168 and 1,200 vertically odd paths at widths three and four. It compares the hidden eight-state atom score with the convolution, directly pushes all 172 walls over every trivial input at width three, and checks both periods, all plaquette parities and literal loss on 32 complete old-word draws. The larger exact cold excess has numerator and denominator of 3,444,566 and 3,445,588 bits. [Exact finite moments and comparison controls](../experiments/check_directed_walls_on_the_cold_torus.py)

    python3 -B experiments/check_directed_walls_on_the_cold_torus.py
