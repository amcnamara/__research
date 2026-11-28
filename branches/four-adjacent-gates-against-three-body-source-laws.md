# Four adjacent gate clauses defeat three-body source laws

On the connected joined zero-sign equality expanders with \(n=2s^2\) raw sites, \(8\mid s\), fix any originally permitted compiler strengths \(a,J,K\). For all sufficiently large \(s\) there is a legal layout on which **every single visible Gibbs law with arbitrary potentials on sets of at most three raw sites** has full physical relative second moment at least \(e^{cn}\), \(c=c(a,J,K)>0\). The potentials can depend on the entire printed instance and can connect sites in different tested groups. The conditional law of every hidden coordinate given the raw word is unrestricted.

The layout puts four existing trailing clauses next to one another. With physical probability \(1-e^{-\Omega(n)}\), linearly many disjoint raw quartets have strictly positive alternating log odds even after every other raw site is observed. The uniform lower bound below depends on the fixed strengths. The corresponding coefficient in a cubic log density is zero. [Three-letter construction and its local cubic fit](a-three-body-obstruction-to-dense-pairwise-source-laws.md)

## The sixteen probabilities

Use \(t_i=1-x_i\) for each tested raw bit. Give its seed one distinguished incoming implication with padded literals \((\neg y_i,x_i,x_i)\). The exterior eligibility test sets \(y_i=1\). Of its five-row gate pick one of the \(a\) private copies of the actual trailing clause \(\neg s_i\lor x_i\), where \(s_i\) is that gate's private Boolean bit. Put one marked copy from each of four distinct seeds consecutively in the order \(1,2,3,4\).

Consider first the local reference with true buffers replaced by their Perron projections and outside selectors fixed to one. Treat the four marked copies as singles when forming this baseline. The four seed systems are independent. Write \(k=(F/\Lambda)^a\in[\lambda/2,2\lambda]\) for its scalar penalty per false Boolean clause, with \(\lambda=(2559/2560)^a\le2^{-96}\). Conditional on \(t_i=0\) the marked copy is true. Conditional on \(t_i=1\), its false probability is \(k^2/(1+k^2)\) at gate selector zero and \(1/2\) at gate selector one. This follows by summing both values of \(s_i\) in the full isolated five-row gate at the known neighbor. After summing the local selectors let \(\beta_i\) be this probability given \(t_i=1\). Then \(\lambda^2/8\le\beta_i\le1/2\). Let \(p_i(t_i)\) be the baseline raw probabilities. Both are at least \(e_0=[1+(2/\lambda)^{91}]^{-1}\), since one raw site has a pin and at most eighteen incident five-row gates.

In the two-dimensional invariant color plane use the true Perron basis. Divide each of the two native letters by its own wired scalar. For a mark whose conditional false probability is \(u\), its averaged matrix is
\[
 M(u)=\begin{pmatrix}1&b u\\c u&d(u)\end{pmatrix},
 \qquad bc=g,\quad d(u)=\eta+(g-\eta)u .
\]
Here the true letter has smaller normalized eigenvalue \(\eta\), and the false letter has rank one. The native entries \(A=341,W=1024\) give
\[
 0<g_K=\frac{12}{35(7A+1)W^{K+1}}\le g <\frac1{5\Lambda}\le\frac{\eta}{5},
 \qquad \eta\ge1/\Lambda>1/(2W^{K+1}),\quad \eta<1,\quad g<1/100 .
\]
The final bound uses \(\Lambda\ge5(W^{K+1}-1)/3+1\). These are the original private letters and the actual length-\(K\) spacers. [Perron matrices and their native bounds](a-three-body-obstruction-to-dense-pairwise-source-laws.md#calculation-for-the-three-neighboring-letters)

The correction \(G_4\) to four single scalars is the top left entry of the product of their averaged matrices. For rates \(x,y,z,w\), multiplication gives
\[
 G_4=1+g\big[xy+yz+zw+xz\,d(y)+yw\,d(z)+xw\,d(y)d(z)\big]
                   +g^2xyzw.                                           \tag{1}
\]
It lies in \([1,8]\) even for actual false indicators in \(\{0,1\}\). Independence before grouping and multilinearity give the exact wired marginal
\[
    \nu(t)=\frac{\prod_i p_i(t_i)}{Z}
             G_4(\beta_1t_1,\beta_2t_2,\beta_3t_3,\beta_4t_4),
       \qquad \min_t\nu(t)\ge s_0=e_0^4/8 .
\]

Define \(\mathcal L(\nu)=\sum_t(-1)^{|t|}\log\nu(t)\), using natural logs. It is positive. To quantify it, hold \(x,w>0\) fixed and compare the four endpoint entries at each choice of the two inner rates. Their cross ratio is
\[
 R(y,z)=\frac{G_4(x,y,z,w)G_4(0,y,z,0)}
               {G_4(x,y,z,0)G_4(0,y,z,w)}
       =1+g xw\, f(y,z),\qquad
 f=\frac{D(y)D(z)}{G_3(x,y,z)G_3(y,z,w)},                             \tag{2}
\]
where \(D(v)=\det M(v)=(1-v)(\eta+gv)\) and \(G_3(x,y,z)=1+g[xy+yz+xz\,d(y)]\). Indeed the difference of the two cross products is the determinant of the endpoint table obtained by applying \((1,0),(1,bx)\) and their right counterparts to \(M(y)M(z)\). It equals \(g xw D(y)D(z)\).

For \(0\le y,z\le1/2\), \(D(v)\ge\eta/2\), \(D(v)\le\eta\) and \(D'(v)\le-(\eta-g)\). Each \(G_3\) lies in \([1,4]\), is increasing in each rate, and has mixed derivative in these adjacent inner arguments between zero and \(g\). Hence
\[
 f\ge\eta^2/64,\quad
 \partial_y\log f,\ \partial_z\log f\le-4/5,\qquad
 \partial_{yz}\log f\ge-2g .
\]
Put \(h=g xw f/(1+g xw f)\), so \(g xw f/2\le h\le1/2\). Differentiating (2) gives
\[
 \partial_{yz}\log R
 =h\big[\partial_{yz}\log f+(1-h)(\partial_y\log f)(\partial_z\log f)\big]
 \ \ge\ \frac{g\eta^2 xw}{512}.
\]
The bracket exceeds \(8/25-2g>1/4\). The signed sum of the four corner values of \(\log R\) over the rectangle \([0,\beta_2]\times[0,\beta_3]\) is exactly \(\mathcal L(\nu)\) at \(x=\beta_1,w=\beta_4\). All one-site factors cancel. Integrating proves
\[
 \mathcal L(\nu)\ \ge\ \frac{g\eta^2}{512}\prod_i\beta_i\ \ge\
 \Delta:=\frac{g_K}{512(2W^{K+1})^2}\left(\frac{\lambda^2}{8}\right)^4>0.       \tag{3}
\]
This also gives the sign of the top multilinear coefficient of \(\log\nu\). It is invariant under complementing all four tested bits.

## The physical exterior

Pack \(m=\lfloor c_1n\rfloor\) quartets of raw centers at mutual distance at least three. Each center gets a connected seed of twenty selector sites for its pin and incident work gates. Surround each seed with a radius-\(R_0\) interior and keep the four interiors disjoint and mutually nonadjacent, also across quartets. Take the pin, reward and work copies hosted inside each interior and every equality copy touching it. Make the four marked copies one unit and every remaining listed copy a singleton. Separate these units, including the two ends, by runs of at least \(L\) private copies of donor pins. Each donor is a distinct raw site away from tested centers and their neighbors, with all its \(a\) copies together and selector outside the interiors. The probe and its shifted connector stay outside these units. At fixed \(R_0,L\), each seed excludes a bounded raw and selector neighborhood. Each quartet uses at most \(D_*=a(7+16J)\sum_{i=1}^4|V_i|\) listed copies for its interiors \(V_i\), and \((D_*+1)\lceil L/a\rceil\) donors. Taking \(c_1>0\) small enough fits these roles and copies in the printed instance. [Construction and allocation on the joined image](pairwise-sources-on-joined-expanders.md)

Condition first on original active selector majority and call this law \(P\). Reveal every raw bit except the tested centers. A quartet is eligible when its raw neighbors have value one and its donors have value zero. Then the donors are literally true at both selector values. A raw flip at fixed other spins changes at most \(100a\) private factors of span \(342/341\). The finite-energy floor remains valid after raw observations and active-majority conditioning. The eligibility patterns for distinct quartets have disjoint coordinates, so each has conditional probability at least some \(b_0>0\) at every earlier reveal. There are at least \(b_0m/2\) eligible quartets except with probability \(e^{-b_0m/8}\), by the conditional Bernoulli exponential-moment bound. Reveal the ineligible centers too and call the resulting record \(O\). Its fibers are full cubes on the eligible quartets.

For each eligible quartet and every \(\varepsilon>0\), choose the layout sizes \(R_0,L\) and then the minimum \(n\) so the physical active conditional law of that quartet is within total variation \(\varepsilon\) of its same wired \(\nu\) at every further observation of other tested centers. To verify the four-region step, replace only this quartet's true runs by their Perron projections. A run of length \(\ell\) has entrywise relative error at most \(10\,2^{-\ell}\). Choose \(L\) so all its runs together change each unnormalized Boolean weight by a factor in \([e^{-\alpha},e^\alpha]\). The remaining exterior factor can depend arbitrarily on its outside spins. It meets each interior only through the boundary selectors. The four-letter factor (1) is kept at the actual four false indicators.

Couple independent draws from this replaced physical conditional and the wired local system with outside selectors one. For each seed grow its component in the union of the seed and the zero-selector sets of both draws. At fixed raw and gate bits any specified union of zero components on \(v\) selector sites in the original active law has probability at most \(q^v\), \(q=2\lambda\). Deleting it preserves earlier observations and majority, and the original expansion and bridge estimate gives \(\rho^{2D_1}\lambda^{Jh_*-5}\le q\). The same estimate in the wired law uses \(k^{Jh_*-5}\le q\). The unsummed correction (1) depends only on the four raw bits and private gate bits, so it stays fixed during these deletions. For a grown set of size \(l\) there are at most \(8^{2(l-1)}\) rooted shapes and \(4^l\) pairs of zero masks. The pair contains at least \(l-20\) zero sites counted with multiplicity. Thus the probability that any grown set exits its own interior is at most
\[
     4e^{2\alpha}q^{-20}\sum_{l\ge R_0+1}(256q)^l.
\]
The probability of at least \(N/4\) zeros outside all four interiors is at most \(e^{2\alpha}2^Nq^{N/4}\), where \(N=\Theta(n)\) counts old selectors. For large enough \(n\) the interiors have fewer than \(N/4\) sites altogether.

On the complementary event exchange all four grown regions, their hosted auxiliaries and the four center bits simultaneously. Both replicas have one at each outer neighbor of a grown region. The quartet correction moves as a whole, and all scalar factors inside the regions match. The exterior ring factor stays with its own replica. The outside-zero bound preserves active majority under the exchange. This is a weight-preserving involution that interchanges the quartet values. The two preceding failure bounds plus \(e^{2\alpha}-1\) bound the total variation error. Choose \(R_0\) first with \(e^{2\alpha}\le2\), then \(L\) to obtain the required \(\alpha\), and finally \(n\). The atom and contrast floors in (3) are independent of these choices. The wired laws depend only on \(O\), since every incidence of a different still-free center belongs to that center's separate seed. [Conditional exchange with unsummed mark statuses](a-three-body-obstruction-to-dense-pairwise-source-laws.md#comparing-a-triple-after-arbitrary-earlier-raw-observations)

In the unconditioned physical law \(\pi\), the passive probability is at most \(\theta^N\) for fixed \(\theta<0.6\) on these YES instances. For each quartet the posterior passive probability given its whole raw complement has mean at most \(\theta^N\). Simultaneously outside probability \(m\theta^N/\varepsilon\), every such posterior is at most \(\varepsilon\). Thus the unconditioned conditional laws of the eligible quartets there have distance at most \(2\varepsilon\) from their wired laws. At distance \(u\le s_0/2\) the alternating log odds change by at most \(32u/s_0\). Taking \(\varepsilon\le s_0\Delta/128\) gives \(\mathcal L\ge\Delta/2\) on linearly many quartets with the claimed high probability.

## A product with every three-site marginal preserved

For each eligible quartet set \(\chi(t)=(-1)^{|t|}\), \(h_0=s_0\Delta/32\) and \(U_i(t)=\nu_i(t)-h_0\chi(t)\). Summing over any one coordinate cancels \(\chi\), so \(U_i\) has the same marginals on every proper subset. Along this perturbation the entropy derivative at zero is \(\mathcal L(\nu_i)\). The second derivative down to \(h_0\) is \(-\sum_t1/(\nu_i(t)-h\chi(t))\ge-32/s_0\). Therefore
\[
              H(U_i)-H(\nu_i)\ge s_0\Delta^2/64=:g_0 .
\]
At a record with \(r\) eligible groups, \(P_*=\bigotimes_i\nu_i\) and \(U=\bigotimes_i U_i\) have identical marginals on *every* set of at most three visible coordinates, including three coordinates in different groups. For a positive Gibbs proposal \(Q_X\) of the stated class its conditional log probability on this fiber is a sum of functions of at most three bits. The expectations under those two products agree, giving
\[
 D(P_*\Vert Q_X(\cdot\mid O))=D(U\Vert Q_X(\cdot\mid O))+H(U)-H(P_*)
                 \ge r g_0 .
\]
Any zero raw proposal probability already gives infinite cost. The bound on each physical quartet conditional, including after earlier quartet observations, gives \(P(\mathbf t\mid O)\ge(1-\varepsilon/s_0)^r P_*(\mathbf t)\). Choose \(\varepsilon\le s_0g_0/16\) as well. By Jensen the log relative second moment for \(P_*\) is at least its relative entropy. The physical active conditional moment is therefore at least \(e^{3r g_0/4}\). Cauchy–Schwarz on all records with \(r\ge b_0m/2\), followed by \(\pi_X\ge(31/32)P_X\) and projection of the full law onto the raw word, gives
\[
 C(\pi,Q)\ge(31/32)^2(1-e^{-b_0m/8})^2\,\exp(3g_0b_0m/8).
\]
This conclusion concerns one visible three-body Gibbs law and every choice of its physical completion.

The checker contracts the actual three-color matrices independently and sums the four private gates in 32 buffered integer ring traces, retaining the shifted probe. At \(\beta=(1/5,1/3,1/2,1/7)\) it gives log odds \(6.02275259\cdot10^{-25}\), \(5.60803042\cdot10^{-34}\), and \(4.86419008\cdot10^{-52}\) for spacer lengths \(1,2,4\). A four-region finite model checks the simultaneous exchange with an exterior field and global majority. Two eight-bit products agree in all 576 marginal entries through order three. The original-strength claim follows from the uniform inequalities above. [Executable checks](../experiments/four_adjacent_joined_letters.py)

    python3 -B experiments/four_adjacent_joined_letters.py
