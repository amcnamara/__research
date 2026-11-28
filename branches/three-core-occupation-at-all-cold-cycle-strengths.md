# Extensive active three-cores at every cold-cycle strength

On the fully microscopic positive consecutive-triple cycle started at zero, every sufficiently late native pass requires sustained extensive occupation of the active three-core, for **all** original \(0<\gamma\le1/2\) and legal \(a,J,K\). The three-core is the maximal induced active subgraph of minimum internal degree at least three, with nonloop selector incidences counted with multiplicity. The earlier proof gave the occupation and spatial predecessor tests at \(J\ge40\). The physical second moment of a private row, together with its two extreme controlled means, supplies the rates needed across the full parameter range. [Earlier core argument](tied-selector-updates-and-the-active-three-core.md) · [Microscopic private rows](adaptive-private-rows-through-the-cold-reversal.md)

Write \(X=aJ,\ d=342/341,\ c=\log d\) and take

\[
 r_J=0.035+0.27/J,\qquad
 p=\tfrac12 d^{-\lceil Xr_J\rceil-1},\qquad
 W=\lceil10^{14}/p\rceil,\qquad t_0=16 .
\]

When \(a\ge591500000\) one may use \(r_J=0.007+0.28/J\), including the original \(\gamma=1/3500\) benchmark. In the notation of the earlier theorem, simultaneously at every pass \(f_t<\gamma n/2\) with \(t\ge t_0+W+14\) through a polynomial deadline, putting \(b=t_0+\lfloor t-t_0\rfloor\) gives

\[
 \sum_{j=b-W-12}^{b-13}|\operatorname{Core}_3(A(j))|>10^{-6}WN
\]

with failure probability \(e^{-\Omega(n)}\). Here \(A(j)\) is the set of active selectors at time \(j\). All but \(o(N)\) core sites lie in components of growing ambient diameter. The single discrete predecessor test below applies with the same \(W\). All constants may depend on the fixed physical parameters.

## Pricing a contrary strict vote and a forced tie mark

After sixteen sweeps start each four-site comparison from an arbitrary microscopic word and allow arbitrary past truth and either exterior neighbor at each boundary clock. For \(H={\bf1}_{u=0,v\ne0}-{\bf1}_{u=v\ne0}\), the same upward heat-bath calculation gives, for every such policy,

\[
 EH<-0.1328599,\qquad E(-H)<0.1339888,\qquad EH^2<0.401.
\]

For the third bound the terminal integer payoff is \(1+H^2\), maximized at all 81 initial words after propagation. At \(|z|\le1/100\) the elementary exponential remainder and \(e^{1/100}\le100/99\) give

\[
 E e^{z\sigma H}\le
 \exp\{z E(\sigma H)+0.406z^2/2\},\qquad \sigma\in\{-1,1\}.
\]

Use \(z\ge0\) and the appropriate directed mean upper bound, then apply the product-of-values argument for disjoint, globally controlled cells. It permits different tests at different prescribed selector rings. [Certified second moment and rate inequalities](../experiments/adaptive_private_rows_in_the_cold_scan.py)

For a strict majority let \(Z\) be its base-\(d\) log odds against the other bit. The wrong label has probability at most \(e^{-cZ}\). The difference of repair and spoil counts favoring the majority is at least \(2J-2\) and their sum is at most \(8J+5\) before private repetition. Use the midpoint \(0.1334\) with directed mean error \(0.0006\). After allowing the variance term, the saving in the exponent \(cX\) is at least

\[
 (2-2/J)0.1334-(8+5/J)(0.0006+0.406/(2\cdot341))>0.166 .
\]

The error probability at a prescribed ring is at most \(2^{13}d\,e^{-0.166cX}\) after allowing all current Boolean patterns, either direction and the probe. For several nonadjacent centers, integrate each independent binary mark when its prescribed time arrives. Its conditional expected wrong-label indicator is bounded by the exponential payoff just accumulated on that star. The remaining stars' backward values are unaffected at this binary ring. This proves the product bound at any fixed collection of those times with one pattern union per center.

On a tied vote, the upper mean exponent toward one, in units of \(X\) before the probe, is at most \(0.00452+0.268/J\). The first term bounds four opposed pairs of equality bundles. At most two work rows can give positive mean gains. Use a mark in the lower interval of length \(p\) to force zero whenever the body exponent is at most \(Xr_J\). The independent mark and the bound on the probe give an overload-and-mark price of at most

\[
 2^{13}p\exp\!\left[-\frac{X\Delta^2}{2(8+5/3)0.406}\right],
 \qquad \Delta=\begin{cases}0.035-0.00452 &\text{for the first }r_J,\\
                            0.007-0.00452 &\text{for the second.}\end{cases}
\]

The Chernoff multiplier \(\Delta/[(8+5/3)0.406]\) is below \(1/100\). Fixing a prescribed set of independent tie marks retains the cell product bound for all other adaptive controls. The original compiler gives \(a>338000,\ J\ge3\) for all large instances. For either choice of \(r_J\), each of the strict and failed tie prices is at most \(p e^{-85}/X\). The checker verifies the logarithmic inequality at the minimum allowed \(X\); the linear exponent minus \(\log X\) then increases. In a time window of length \(W+15\), the sharper strict price times the window length is less than \(e^{-70}\). This last comparison uses \(X(0.166-r_J)/342>70+34+15\) at the minimum, paying separately for the time window and the pattern factors.

The unit-window proof needs numbers of rings. For each type of exception let \(Y\) count the distinct exceptional sites. The disjoint-star moment bound and coloring give \(Y<10^{-33}pN/X\) with exponentially high confidence. At a unit interval each site's total count \(C_i\) is Poisson of mean one, independently over sites. There are at most \(XY+\sum_i C_i{\bf1}_{C_i>X}\) exceptional rings. The expectation per site of the second term is at most \(17e^{-X}\), by the Poisson exponential moment, and its sum concentrates exponentially to an upper threshold \(10^{-33}pN\). The \(O(\sqrt N)\) irregular vertices and the probe add fewer than \(10^{-33}pN\) further rings with the same confidence eventually. Both types therefore cost below \(10^{-30}pN\) per unit interval, uniformly over polynomially many intervals.

The earlier scheduled-update proof now applies. An active vertex facing a strict zero majority can reduce the disagreement cut at its ring. On an edge between active tied vertices, the first endpoint's mark below \(p\) permits a strict decrease at the second endpoint. A packing of disjoint such schedules, the bound \(4N\) on the initial cut, and the priced exceptions force their time-averaged density below \(10^{-7}\). Peeling vertices of degree at most two bounds the active population by fifteen times the unstable-site count, twelve times the three-core size and half the active tied-edge count, plus \(O(\sqrt N)\). If the stated core occupation failed there would be a grid time with fewer than \(N/40000\) active selectors. Each subsequent first activation outside the exceptional seeds needs at least four earlier incidences. The Margulis cut bound then keeps the ever-active set below \(N/512\), contradicting the necessary recent peak before a pass. These arguments depend only on the two proved ring rates and the original microscopic peak theorem. [Scheduling, peeling and population thresholds](tied-selector-updates-and-the-active-three-core.md) · [Cut and native peak](active-components-before-a-late-cold-pass.md)

## One earlier discrete selector word

Put \(R=\lfloor\log N/(8\log192)\rfloor\). Outside the earlier \(O(N^{5/8})\) exceptional roots, the radius-\((R+1)\) ball projects consistently to the free Cayley tree of the two linear shears, and every edge traverses one tree edge. In particular the ball is bipartite, even when two incidences project to the same tree edge. Every connected set of \(s\) vertices there has at most \(2s\) induced edges. These are deterministic properties of the printed Margulis graph. [Projection and degree-two peeling](active-components-before-a-late-cold-pass.md)

In a fixed \((W+15)\)-sweep window, the probability that every vertex of a prescribed set \(D\) in a good ball has a contrary strict ring is at most \(q^{|D|/2}\) for \(q=e^{-70}\). Choose the larger bipartition class of \(D\); its stars share no private copy. The joint prescribed-time exponential bounds integrate over one ring at each chosen site. The same calculation applies to a union of chosen independent parts of disjoint balls with no edge between them. It also holds after fixing Boolean clock streams in other such balls. The moment bounds allow arbitrary adapted inputs on the outside.

The earlier threshold-four closure proof gives two possible exceptions to tracing a three-core site back to a connected patch with earlier active density at least \(1/4\). The first is a time-ordered clock path of length \(\ell=\lfloor R/2\rfloor\). The second is a connected set of \(h\ge\ell\) sites containing the root, at least \(h/4\) of them with strict exceptions. The latter has probability at most \(\sum_{h\ge\ell}(64q^{1/8})^h\), and \(64e^{-70/8}<2/5\). The clock-path bound is \(O(8^{R/2})[8e(W+15)/\ell]^\ell\). Their sum \(b_R\) is \(o(N^{-1/1000})\). The probability that all of \(j\) well-separated roots are exceptional is at most \(b_R^j\). For this multiplication first fix the clock paths in the balls using the first alternative, then sum the prescribed exceptional vertex sets in the remaining balls. The designated selector clocks for those vertex sets are outside the fixed path balls. [Connected-patch accounting](nucleating-a-selector-core-in-the-cold-scan.md)

Color the roots with \(D_0=O(8^{2R+O(1)})\) colors using separation greater than \(2R+2\). In a color of size \(m\), the exponential moment at one of the number of exceptional good roots is at most \((1+(e-1)b_R)^m\). Hölder across colors shows that exceeding \(N^{999/1000}\) such roots costs at most \(\exp[-\Omega(N^{999/1000}/D_0)]\le\exp[-\Omega(N^{4/5})]\). Add the deterministically exceptional roots, and take the union over the polynomial horizon. This uses joint probability bounds for the actual controlled process even though a realized bad vote can depend on distant spins.

Thus the published polynomial-time discrete test holds at every original strength. At each passing index \(i>(t_0+W+19)S\), inspect the actual selector word \(\lceil(W+14)S\rceil\) updates earlier. More than \(10^{-6}N/2\) roots must have within radius \(R\) a connected set of between \(g=\lfloor R/16\rfloor\) and \(8g+1\) sites with at least \(1/8\) active density, except with probability \(e^{-\Omega(N^{4/5})}\). The conversion partitions a witness tree into pieces of the indicated sizes and uses the Poisson timing margin. Restricting a proposal to late passes that fail this test, with the zero raw word as fallback, gives reverse importance moment \(e^{\Omega(N^{4/5})}\) for any polynomial number of honest runs and arbitrary physical completion. The unrestricted frequency of these extensive precursors on the cold trajectory remains open. [Discrete timing, tree partition and native target](nucleating-a-selector-core-in-the-cold-scan.md)
