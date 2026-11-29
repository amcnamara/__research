# How many clause orders must a witness producer read?

On the connected \(r\)-prism source there are \(m=6r\) clauses and \(2^r+1\) verified occurrence words. Independently rotate the three named ports of every clause. Suppose a producer must supply the ordered occurrence registers and pays for indexed access to the rotations. With coherent ternary reads, its best probability of producing **any** verified word exceeds its optimum for learning the **entire layout** by at most \(O(r^{-2})\), uniformly over all hard query budgets. The largest improvement over budgets is \(\Theta(r^{-2})\). Classical coordinate reads, classical linear measurements and arbitrary compressed instructions have different exact costs. These are acquisition results for the ordered registers. The logical formulas have identical unordered triples, and an algorithm with the explicit input can read and arrange a known solution in linear time. [Connected source](recovering-cubic-sat-words-from-independent-clause-tables.md) · [Decoder for a supplied circuit](affine-charts-of-measured-clifford-witness-circuits.md)

## The actual words and the access convention

In a single base cell the three source assignments are the masks \(12,34,17\), with the interface occupied only for \(17\). At each of its six clauses their true ports are three distinct positions. On the joined instance the zero interfaces leave the first two choices independent in each cell. The remaining solution uses the third everywhere. Every permutation of three trits is affine over \(\mathbb F_3\), so a public affine relabeling at each clause sends these three named positions to \(0,1,2\) respectively. In these coordinates the reference target is
\[
 C=\{(b_1^6,\ldots,b_r^6): b_i\in\{0,1\}\}\ \cup\ \{2^m\}
 \ \subseteq L=\{(b_1^6,\ldots,b_r^6):b_i\in\mathbb F_3\}.              \tag{1}
\]
Here \(b^6\) means a constant six-coordinate block. A cyclic rotation translates the target, with a publicly known choice of sign at each coordinate. Write \(\alpha+C\) for the new target. A nonsingleton raw output can always be changed to a fixed singleton at that clause without increasing distance to any target.

One coherent call is \(|j,z\rangle\mapsto|j,z+\alpha_j\rangle\) in a ternary response register. The public sign convention is implemented by local negations. A classical read of the first named variable identifies the rotation, since the three names are distinct. The precise coherent constants below use the stated addition oracle. All other operations and advice of a query algorithm are independent of the unknown layout. The verifier may judge the finished raw word or allow \(h\) informed clause edits. A producer of circuit descriptions is subject to the same upper bounds if the described circuit is run without further input-dependent calls. Any such producer supplying near mass \(\rho\) with probability \(\eta\) would have raw success at least \(\eta\rho\).

## Classical reads and compressed acquisition

For \(q\) adaptively chosen scalar *coordinate* reads and \(u=m-q\), the optimal randomized worst-layout probability of exact success is
\[
  \frac{2^r+1}{3^m}\quad(q=0),\qquad
  \frac{2^{\lfloor u/6\rfloor}}{3^u}\quad(1\le q\le m).                 \tag{2}
\]
Under the uniform prior the unexamined offsets remain independently uniform after every fixed transcript. A known clause output selects either the exceptional phase or one of the two cube choices in that cell. Thus if any coordinates have been read, at most \(2^t\) completions are compatible with the known outputs, where \(t\le\lfloor u/6\rfloor\) counts wholly unread cells. This bound includes arbitrary output laws. Leave as many whole cells unread as possible. Use the zero cube choice on the read coordinates and independent fair trits on the rest. This achieves (2) on each layout. At zero reads, fair trits throughout attain the stated count.

If a scalar query may return **any linear form** in \(\alpha\) over \(\mathbb F_3\), the exact answer for \(u\ge1\) is \((2^{\min(u,r)}+1)/3^u\), and for \(u=0\) it is one. One may pad to full possible rank since additional information is free within the cap. Each transcript leaves a uniform affine \(u\)-flat. Its translate meets \(L\) in dimension at most \(\min(u,r)\). Projection on pivot coordinates bounds its number of binary cube points by \(2^{\min(u,r)}\). There is one exceptional point. For \(u\ge r\), use a kernel containing \(L\). For \(1\le u<r\), group the \(r\) cells into \(u\) nonempty classes and keep as kernel the cell-constant words that are constant across each class. This has \(2^u\) binary points and contains the exceptional word. Sample uniformly in the observed coset to attain the count on every translation. In particular one unknown trit costs a factor of three under coordinate reads, while \(m-1\) suitable linear reads suffice for certainty.

With \(h\) edits, a query-free probability is exactly \(|B_h(C)|/3^m\) for the ternary Hamming neighborhood \(B_h(C)\). Its size is computed by a two-variable transfer. At one cell with local counts \(a,b,c\) of the three trits, record costs \(6-\max(a,b)\) to the cube and \(6-c\) to the exceptional point with multiplicity \(6!/(a!b!c!)\). Convolve over cells and accept when either total is at most \(h\). The cube cost per clause has mean \(130/243\), while the exceptional cost has mean \(2/3\). Independence of cells gives the sharp asymptotic zero-read threshold \(130/243\) away from its equality point. After \(q\) coordinate queries the cube phase needs at most \(h\) failures among the \(u\) unknown trits, each of which misses the two allowed symbols with independent probability \(1/3\). The exceptional phase has failure probability \(2/3\) per unknown. Consequently \(u\ge6h\) bounds the success by \(2e^{-u/24}\). Inverse-polynomial mass with logarithmically many edits still requires \(m-O(\log m)\) classical coordinate reads.

For comparison, a fixed-length unrestricted **message** of \(b\) bits may select one of \(2^b\) laws after the encoder inspects the input. If each layout has a selected law of repairable mass at least \(\rho\), averaging and the union bound give
\[
  2^b(2^r+1)\sum_{j=0}^h\binom mj2^j\ \ge\ \rho\,3^m .
\]
At inverse-polynomial \(\rho\) and \(h=O(\log m)\), this requires \(m\log_2 3-r-o(r)\) bits. There is a polynomial-time matching first-order encoder producing an exact basis-state witness with certainty. In each cell transmit its five differences from the first trit. It remains to choose an output leading trit \(w_i\) differing from the true leading trit \(t_i\) by 0 or 1. In blocks of \(k=\max(1,\lfloor\log_3 r\rfloor)\) cells cover \(\mathbb F_3^k\) by translates \(w-\{0,1\}^k\). Averaging shows a greedy step covers at least \((2/3)^k\) of the uncovered words. At most \(\lceil(3/2)^k(1+k\ln3)\rceil\) steps suffice. All rows and uncovered sets are of polynomial size for this \(k\). Transmit one covering index per group, packing the messages by mixed radix. Together with the five differences per cell this costs \(5r\log_2 3+r\log_2(3/2)+o(r)=m\log_2 3-r+o(r)\) bits. The decoder adds the known leading trits to their cell differences and uses the public inverse port relabelings. [Encoder and exact finite prices](../experiments/acquiring_the_clause_port_orders_of_connected_sat_witnesses.py)

## Exact coherent success at any budget

Let \(W_T\subseteq\mathbb F_3^m\) consist of the frequencies of weight at most \(T\), and \(H\) be the normalized ternary Fourier matrix. For any reference target \(E\), the optimal worst-translation success with \(T\) indexed calls is \(\|1_E H1_{W_T}\|_{\mathrm{op}}^2\). After purification and moving to the Fourier basis in the response register, a call adds a character on at most one coordinate. Every final amplitude as a function of the layout has spectrum in \(W_T\). Averaging the squared amplitudes of outputs \(y\) over \(\alpha=y-e\), \(e\in E\), gives a mixture of squared Fourier polynomials supported on \(W_T\). Parseval normalizes the mixture, so the operator norm bounds its success. Conversely prepare a maximizing spectral vector. For each frequency, list its nonzero coordinates, use the corresponding ternary response characters in at most \(T\) phase-kickback slots, and uncompute the schedule. A final Fourier transform yields the optimal translated error law on every layout. This is the ternary version of the earlier binary signed-row argument. The quotient target \(L\) is also an abelian oracle-classification problem. [Earlier signed-row proof](quantum-row-queries-for-switched-source-words.md) · [van Dam, quantum oracle interrogation](https://arxiv.org/abs/quant-ph/9805006) · [Zhandry, group-structured oracle classification](https://arxiv.org/abs/1510.08352)

For \(E=C\), define the integers
\[
 k_T(l)=\sum_{j=0}^T[z^j](1+2z)^{m-l}(1-z)^l,\qquad
 a_j=\sum_{d=0}^r k_T(6d)\,[z^d](1+z)^{r-j}(1-z)^j .
\]
The Gram matrix on \(C\), multiplied by \(3^m\), has entries \(k_T(d_H(x,y))\). On its binary cube part the level-\(j\) Walsh eigenvalue is \(a_j\), and the exceptional word has the same entry \(k_T(m)\) against every cube point. Thus the exact answer is the larger of \(a_1,\ldots,a_r\) and the larger eigenvalue of
\[
 \begin{pmatrix}a_0&2^{r/2}k_T(m)\\2^{r/2}k_T(m)&k_T(0)\end{pmatrix},
\]
divided by \(3^m\). This takes polynomial bit complexity to calculate, with only one quadratic radical. The associated left singular vector can be prepared efficiently to inverse-polynomial precision. It is a binary Walsh character on the repeated cube or a weighted combination of its uniform vector with the exceptional word. Prepare this vector, Fourier transform back and retain weights at most \(T\). The switch-independent preparation succeeds with precisely the optimal success probability. At inverse-polynomial success this gives expected polynomial preprocessing, or a polynomial cutoff with arbitrarily small inverse-polynomial loss. Fully reading the layout has success \(P_{\rm all}(T)=k_T(0)/3^m=\Pr[\operatorname{Bin}(m,2/3)\le T]\), attained with the uniform spectral ball. These algorithms may output a Fock circuit for the raw word they choose.

## How much the other witnesses actually save

**Theorem 2.** For \(P_C(T)\) the exact coherent optimum on (1),
\[
    0\le P_C(T)-P_{\rm all}(T)\le O(r^{-2})\quad\hbox{for every }T,\qquad
    \max_T\big(P_C(T)-P_{\rm all}(T)\big)=\Theta(r^{-2}).                 \tag{3}
\]
In particular any fixed success level \(0<\eta<1\) has threshold
\(T=2m/3+\sqrt{2m/9}\,\Phi^{-1}(\eta)+O_\eta(1)\), by the usual binomial normal approximation with \(O(m^{-1/2})\) error. Certainty requires all \(m\) coherent queries.

For the upper bound relax \(C\) to its linear hull \(L\). The Fourier compression of \(1_L\) splits frequencies according to their \(r\) cell sums \(s_i\) modulo three. The positive matrix \(1_{W_T}H^*1_LH1_{W_T}\) has constant entries \(3^{r-m}\) within each class and zero entries between classes. Its largest eigenvalue is the maximum fraction of a full class with weight at most \(T\). Equivalently this is a lower-tail probability of \(r\) independent cell weights, with their sums pinned separately. Every class contains a full-weight word, proving the certainty claim. The cell probability generating functions are
\[
 B(z)^6+d_i D(z)^6,\quad B(z)=(1+2z)/3,\quad D(z)=(1-z)/3,\quad
 d_i=2\ \hbox{if }s_i=0,\ \ d_i=-1\ \hbox{otherwise}.
\]
The formula follows by the three-character sum filter. All classes match the first five factorial moments of six unconditioned trits. Their probabilities at weights 3 and 4 are bounded below by \(40/243\) and \(75/243\), respectively. On the unit circle each cell characteristic function, and any convex combination of the two types, has modulus at most \(\exp[-c\sin^2(t/2)]\) at \(z=e^{it}\), for a common \(c>0\). This follows by expanding the squared modulus and retaining the two ordered contributions of adjacent weights. The same bound holds for \(B^6\).

Telescope a product of these \(r\) characteristic functions against \(B^{6r}\). Its difference is bounded by \(2r|D|^6\exp[-c(r-1)\sin^2(t/2)]\). Fourier inversion of a cumulative coefficient up to \(T\) costs at most \(1/|\sin(t/2)|\) from the geometric sum. Since \(|D|=(2/3)|\sin(t/2)|\), integration gives \(O(r^{-2})\) uniformly in \(T\). Indeed the integral of \(|\sin(t/2)|^5e^{-c(r-1)\sin^2(t/2)}\) on \([-\pi,\pi]\) is \(O(r^{-3})\), by comparison with \(|t|^5e^{-c'rt^2}\). The lower inequality in (3) follows by aiming at any one witness.

For the matching order, use unit vectors on the accepted cube with amplitudes either all equal or signed by the parity of its logical bits. Their restricted Fourier energies up to \(T\) are the cumulative coefficients of \((B^6+\theta D^6)^r\), \(\theta=+1,-1\). Both are Rayleigh lower bounds for \(P_C(T)\). Expanding in \(\theta\) around zero gives their difference from \(P_{\rm all}(T)\) as
\[
 \theta r\,3^{-6}[z^T](1-z)^5 B(z)^{6(r-1)} + O(r^{-4}) .
\]
For the remainder differentiate the characteristic product twice. Its absolute value is at most \(r(r-1)|D|^{12}e^{-c(r-2)\sin^2(t/2)}\), since every \(-1\le\theta\le1\) gives a convex combination of the two conditional cell types. The same cumulative inversion now integrates the eleventh power of the sine and gives \(O(r^{-4})\).

Put \(n=6(r-1)\), \(\sigma^2=2n/9\) and \(T=\lfloor2n/3+\sigma\rfloor\). Then \(\sigma^6[z^T](1-z)^5B(z)^n\to\phi^{(5)}(1)=-6\phi(1)\ne0\), with \(\phi\) the standard normal density. To verify it, substitute \(t=u/\sigma\) in the coefficient integral. The centered binomial characteristic function tends to \(e^{-u^2/2}\), the factor \(\sigma^5(1-e^{iu/\sigma})^5\) tends to \((-iu)^5\), and the residual phase tends to \(e^{-iu}\). The absolute integrand is dominated by \(C|u|^5 e^{-c'u^2}\) from \(|B(e^{it})|^2=1-(8/9)\sin^2(t/2)\). Dominated convergence gives the asserted derivative. Choosing the sign \(\theta\) proves a positive \(\Omega(r^{-2})\) improvement.

There is also an acquisition bound for logarithmically many informed edits. The repaired target lies in at most \(\sum_{j\le h}\binom mj2^j\) translates of \(L\). In each conditional Fourier class the independent cell weights lie in \([0,6]\) with mean four. For \(T<4r\), Hoeffding bounds each translated-subspace success by \(\exp[-(4r-T)^2/(18r)]\). Union over translations. Thus inverse-polynomial repairable mass at \(h=O(\log m)\) still needs \(T\ge2m/3-O(\sqrt m\log m)\). Ordinary interrogation of all trits attains fixed success at \(2m/3+O(\sqrt m)\). At \(h=0\) the corresponding inverse-polynomial window is \(2m/3-O(\sqrt{m\log m})\), with sufficiency from a single binomial term in that window.

The exact checks price 4,160 classical address menus, 532,170 whole edited words, 163,296 explicit qutrit output amplitudes and 132 finite spectral and quotient bounds. The constructive message decoder produces raw words on genuinely rotated clauses and two complete lifts across 13,435,764,672 numbered native rows. A lower bound linear in the number of independently encoded layout trits remains polynomial in the explicit input length. It gives no separation of unrestricted complexity classes. [Independent finite controls and physical outputs](../experiments/check_acquiring_the_clause_port_orders_of_connected_sat_witnesses.py)
