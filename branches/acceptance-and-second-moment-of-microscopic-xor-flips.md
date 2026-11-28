# Acceptance and second moment of microscopic XOR output flips

Fix the original single-output Margulis XOR ring at any admissible \(a,J,K\) and any private-edge order. Start with the exact full law at a prescribed output word \(y^0\), and toggle \(d\) of its output bits to obtain \(y\). Keep all other bits and all microscopic colors. The largest possible one-candidate rejection acceptance probability for this transport obeys
\[
     e^{-ad/32}\ \le\ \alpha_{\rm opt}\ \le\ e^{-ad/45}.
 \tag{1}
\]
The image of the unrejected draw also has exponentially large full relative second moment as \(ad\) grows. This second conclusion follows from the right-color laws even if an algorithm freely chooses the entire Boolean and private-left-color marginal. It applies when the algorithm keeps the pre-flip conditional distribution of the right colors. Both results hold for any output pair. There are explicit words with \(d\) much larger than \(\log n\), a known nearest cut and pairwise separation growing with \(n\). [Original transport and pointwise optimum](conditioning-the-xor-expander-near-a-cut.md#transporting-a-complete-microscopic-configuration)

## Comparing the mean ratio with its maximum

Use \(A=341,\ W=1024,\ \lambda=(2559/2560)^a,\ \rho=1+3/(W^K-1)\). The unnormalized mass ratio at a microscopic configuration \(z\) of the reference is \(R(z)=W_y(Tz)/W_{y^0}(z)\), where \(T\) is the output toggle. Its maximum \(B=[(A+1)/A]^{9ad}\) is attained. At each changed packet the output pin and at most eight guard control types change. Setting all five relevant selectors to zero and its four private helpers to one changes all nine. At each changed private pair choose the right color one and the left color equal to the new control. The two atoms then give the maximal factor on every such letter at once. All intervening spacer weights are positive.

Let \(Z_y\) be the full physical partition at \(y\). Bijection gives \(\mathbb E_{y^0}R=Z_y/Z_{y^0}\). For any exact accept/reject rule using a fresh candidate \(Tz\), its conditional acceptance probability must be a constant times \(R(z)\), since the source gives positive weight to every candidate. The largest such constant is \(1/B\). Thus \(\alpha_{\rm opt}=Z_y/(B Z_{y^0})\).

Now fix every Boolean variable, including the gate helpers, selectors and rewards. Its integrated color weight in true-letter units is \(\lambda^V U\), with \(V\) the number of false body clauses before their \(a\) repetitions. A pin changes \(V\) by at most one. For each of the four guard truth tables at most one row can be false at a given setting, so its **net** change in \(V\) is at most one even when two row types change their truth values. The four tails stay fixed. This bounds \(|V(Tz)-V(z)|\) by \(5d\), while at most \(9ad\) individual private controls change. Removing the spacers incident to those private pairs makes the normalized bridge expectations identical, and reinstating them changes their ratio by a factor between \(\rho^{-18ad}\) and \(\rho^{18ad}\). Summing over paired Boolean words gives
\[
    \lambda^{5d}\rho^{-18ad}
       \le Z_y/Z_{y^0}\le
    \lambda^{-5d}\rho^{18ad}.
 \tag{2}
\]
[Original isolated weights and local bridge comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

There are at least \(aN\) reward letters, so \(D_0\ge M/N\ge a\). The original choice \(\rho^{D_0}\le1.01\) gives \(\log\rho<1/(100a)\), with \(a>96\). Use \(1/342<\log(342/341)<1/341\) and \(\log(2560/2559)<1/2559\). Substituting in (2) and dividing by \(B\) proves (1), since
\[
  \frac9{342}-\frac5{2559}-\frac{18}{100\cdot96}>\frac1{45},
  \qquad
  \frac9{341}+\frac5{2559}+\frac{18}{100\cdot96}<\frac1{32}.
\]
In particular the inverse-polynomial acceptance range of this procedure is exactly \(d=O(\log n)\) at fixed strengths in this linear-size compiler family.

A separate entrywise calculation already gives a strict gap between mean and maximum. Integrate each private right color and its following spacer while fixing the adjacent left colors. The effective table is proportional to \(H_c(u)(1+\theta f)\), where \(\theta=3/(W^{K+1}-1)\) and \(0\le f\le1\). At left color zero the two \(H\)'s have ratio at most \((W+2)/W\) in either direction, and at other colors the bound is \(W/(W-1)\). Thus the integrated ratio per changed letter is at most \((1+2/W)(1+3/(W^2-1))<342/341\), already for \(K\ge1\). This yields an exponential bound after summing all the left colors and Boolean words. [Private-right-color formula](obtaining-the-physical-parents-on-the-printed-xor-path.md)

## A full second-moment obstruction inside the right colors

Let \(X\) consist of every Boolean value in the target and every private left color. At fixed \(X\), different right colors are independent after summing the interiors of their following spacers. At left color \(u\), following left color \(v\), and spacer shift \(s\), the distribution at a false control is just the normalized spacer column. Its probability of right color \(u\) is
\[
       p=\frac{W^K-1+3\mathbf1\{u=v+s\bmod3\}}{3W^K}
           \in[1/4,1/2].
\]
Indeed the false private factor is constant over the right color. A true control multiplies the \(u\) entry by \((A+1)/A\), giving probability \(p'=p(A+1)/(A+p)\) there. The other two colors have identical conditional relative proportions. If \(P_0,P_1\) denote the respective right-color laws, their directed relative second moments minus one are
\[
 C(P_1,P_0)-1=\frac{p(1-p)}{(A+p)^2},\qquad
 C(P_0,P_1)-1=\frac{p(1-p)}{A(A+1)} .
\]
Each is at least \(\nu=1/[8(A+1)^2]\). This is a conditional calculation inside the exact positive ternary model.

At a toggled packet its output pin changes whenever that selector is passive. Each of its four guard tables changes one control whenever its own selector is active. All these letters are distinct. Fixing the observed outputs preserves the original minority bound. In detail, at any fixed compatible nonselector Boolean word and chosen selector majority, resetting the connected minority component \(C\) of a named site changes its integrated weight by a ratio at most \(\zeta^{|C|}\) from the flipped state to its reset image, where \(\zeta=\lambda^{Jh-5}\rho^{2D_1}\le1/(100\Delta^2)\) and \(\Delta=8\). The map is injective at fixed component, preserves the observations, and retains the majority including its fixed tie convention. At most \(\Delta^{2(j-1)}\) connected \(j\)-sets contain the site. Therefore each site's conditional minority probability is at most \(\delta=\zeta/(1-\Delta^2\zeta)\le1/(99\Delta^2)\), also after averaging. In the passive majority the pin therefore contributes at least \(1-\delta\) changed control types in expectation per packet. In the active majority the four guards contribute at least \(4(1-\delta)\). Linearity of expectation gives
\[
   \mathbb E_{\pi_y} L(X)\ge a(1-\delta)d,
\]
where \(L(X)\) counts all individually repeated private letters whose control changes under the toggle. This argument needs no independence of different packets or selectors. [Connected selector comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

Consider any proposal with arbitrary marginal \(Q_X\) and the joint pre-flip right-color conditional at those coordinates. Later microscopic completion can be arbitrary. If \(Q_X\) misses positive target mass its second moment is infinite. Otherwise projection onto \(X\) and the right colors, conditional product structure, Cauchy–Schwarz and Jensen give
\[
 \begin{aligned}
 C(\pi_y,Q)&\ge \sum_x\frac{\pi_X(x)^2}{Q_X(x)}
                           (1+\nu)^{L(x)}\\
 &\ge \left(\mathbb E_{\pi_X}(1+\nu)^{L(X)/2}\right)^2
 \ge (1+\nu)^{a(1-\delta)d}.
 \end{aligned}
\]
This includes the original transported proposal. If at most \(r\) letters are selected using \(X\) and refreshed, while the other right coordinates retain their pre-flip joint marginal, the same argument gives exponent at least \((a(1-\delta)d-r)_+\). A choice made after seeing right colors changes the premise. Refreshing **all** right colors conditional on \(X\) costs polynomial time by the three-entry tables above. Sampling each spacer interior given its endpoints then gives the exact conditional on the remaining colors. The unresolved marginal for such a replacement is \(X\).

## Separated errors with a known nearest cut

On a side-\(s\) Margulis square with \(n=s^2\), \(s\ge6\), take a deterministic packing of at least \(n/32\) vertex-disjoint printed four-cycles. Keep a maximal subcollection with every pair of cycles at graph distance greater than \(r\). A radius-\(r\) ball in a degree-eight graph has at most \(b_r=1+8(7^r-1)/6\) vertices. Each selected cycle excludes at most \(4b_r\) of the original disjoint cycles. This leaves at least \(n/(128b_r)\) selected cycles. [Packing on the printed square](physical-xor-sampling-with-an-extensive-set-of-free-outputs.md#recognizing-the-observed-graph)

Starting from a known consistent output cut, flip one named edge in each selected cycle. The new parity around each cycle is wrong. Every coherent parent word must then err on at least one edge of each disjoint cycle, while the supplied starting cut has exactly that many errors. It is a nearest cut. Fixed \(r\) gives \(d=\Omega(n)\). Taking \(r=\lfloor(\log_7 n)/4\rfloor\) still gives \(d=\Omega(n^{3/4})\) as separation diverges. The attempt count and the full moment above grow superpolynomially on both families at every original strength and private order.

The checker sums the complete microscopic mean for seven finite comparisons and computes four full second moments by integer transfer with local factors \(D_{\rm new}^2/D_{\rm old}\). For a short-repeat two-parent control with four parallel outputs and two errors it gives \(Z_y/Z_{y^0}=0.9996095657\), \(B=1.0541225092\), optimal acceptance \(0.9482859506\), and full moment \(1.0000302741\). Independent checks cover 8,192 literal gate changes, 216 directed right-color moments, 324 spacer endpoint sums, 338 protected frustrated squares and 20 dispersed Boolean weight comparisons. The original-strength growth follows from the uniform estimates. [Reproducer](../experiments/acceptance_of_microscopic_xor_flips.py)

    python3 -B experiments/acceptance_of_microscopic_xor_flips.py
