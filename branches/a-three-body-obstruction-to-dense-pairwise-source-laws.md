# Three adjacent gate clauses defeat a dense pairwise source law

Fix any original compiler strengths $a,J,K$. The joined, zero-sign equality expanders on $n=2s^2$ raw sites, $`8\mid s`$, admit a legal allocation of selector roles and private-edge order with the following properties for all sufficiently large $s$.

* With physical probability $`1-e^{-\Omega(n)}`$, linearly many disjoint raw triples have conditional alternating log odds at least $`\Delta/2>0`$ when **all other raw sites** are fixed to the sampled word. Each specified triple has such exteriors with probability bounded below by a positive constant.
* Let $`Q_X`$ be any **one** Gibbs law with arbitrary site and pair potentials on the complete raw graph. All potentials may depend on the whole printed instance. For every physical completion $Q$ having this marginal, the relative second moment $`C(\pi,Q)=\sum_\omega\pi(\omega)^2/Q(\omega)`$ is at least $`e^{c n}`$, for a constant $`c=c(a,J,K)>0`$. A three-body factor fits the wired triple exactly.

Earlier joined-expander bounds allow polynomial mixtures supported on graphs with a bounded Hall ratio. The present single-law conclusion includes every dense coupling, even when all three tested pairs and every inter-triple edge are present. A four-sample argument now extends this same layout to polynomial mixtures of complete-graph laws. [Mixture theorem](four-coupled-words-for-dense-pairwise-mixtures.md) · [Learned graph result](learned-raw-graphs-on-joined-expanders.md) · [Physical target and phases](interior-selector-marginal.md)

## One legal layout and its eligible raw exteriors

Take $`m=\lfloor c_1 n\rfloor`$ triples with all $3m$ centers at mutual raw-graph distance at least three. For each center $`x_i`$ reserve a connected seed of twenty selector sites, its radius-$`R_0`$ neighborhood $`V_i`$, and its outer layer. Keep all enlarged neighborhoods disjoint and their interiors nonadjacent. Place the pin and the at most eighteen implication gates incident to $`x_i`$ at distinct seed hosts. Pick one incoming nonloop raw equality so its printed positive-tail implication is $`(\neg y_i,x_i,x_i)`$, where $`y_i`$ is the neighbor. Each vertex has such an edge since the two horizontal forward permutations differ by a unit translation. The choices use distinct edges. Mark one of the $a$ private copies of its trailing gate clause $`\neg s_i\lor x_i`$, with private AND bit $`s_i`$.

For each triple collect the **individual** copies for all pins, rewards and five-row implication gates hosted in the union of its three interiors, and both implications of every selector equality touching an interior. Keep its three marked copies adjacent in a fixed order as **one** unit. All other copies are single units. Between successive units and at both ends put a run of $`a\lceil L/a\rceil`$ copies from distinct reserved donor pins, using all $a$ copies of a donor together and its selector outside the reserved neighborhoods. The pertinent pin is $`\tau\lor\neg z`$. Keep all donor raw sites distinct, outside every tested center and its neighbors. Append unused labels, including the probe and its exceptional connector outside the parts just described.

For fixed $`R_0,L`$, a greedy packing works. A raw center excludes at most $1+9+9^2$ sites. A seed fits within distance nineteen of a chosen start. Excluding a fixed-radius ball around each start and the probe leaves linearly many starts. Each triple needs at most $`D=a(7+16J)\sum_{i=1}^3 |V_i|`$ work labels, at most $D+1$ runs, and at most $`(D+1)\lceil L/a\rceil`$ donors. Use a uniform upper bound on $D$ from degree eight. Taking $`c_1>0`$ small enough leaves room for the distinct donors and assigned selector roles. Assign all remaining roles bijectively in the unused slots. This construction changes only legal choices of roles and order. [Packing and full list of private clauses](pairwise-sources-on-joined-expanders.md#a-source-pair-and-its-selector-neighborhood)

Let $P$ denote the physical law conditioned on active selector majority. The number $`N=\lceil\sqrt{n+2|E|}\rceil^2`$ of selectors is $`\Theta(n)`$. Reveal all raw sites other than the tested centers. A triple is eligible if its raw neighbors are one and its donors zero. At fixed other Booleans and ternary spins, one raw flip changes at most $100a$ factors of values $341,342$. Thus either value has conditional probability at least $`e=[1+(342/341)^{100a}]^{-1}`$ after any other raw observations under $P$. The required patterns are disjoint across triples. Each has probability at least $`b=e^{27+(D+1)\lceil L/a\rceil}>0`$ even after the earlier patterns. The conditional Bernoulli exponential-moment bound gives
```math
             P\{\#\text{ eligible}\lt bm/2\}\le e^{-bm/8}.
```
Also reveal every center of every ineligible triple. Call the resulting exterior record $O$. Each fiber is a full cube of eligible triples, and eligibility is decided before reading any of their bits.

## Calculation for the three neighboring letters

After summing intermediate ternary spins let $`P_0,P_1`$ denote the false and true private letters in their original coordinates. Put $`A=341,\ W=1024,\ B=(W^{K+1}-1)/3`$. Conjugation by $`D_0^{-1/2}`$, $`D_0=\mathop{\mathrm{diag}}\nolimits(1,2,2)`$, preserves the symmetric color plane. In its orthonormal coordinates the true matrix is $`Bvv^\top+\mathop{\mathrm{diag}}\nolimits(1,2)`$, and the false one is $`W^K(Av+e_0)v^\top`$, where $v=(1,2)$. The true top eigenvalue and direction are
```math
 \Lambda=\tfrac12(5B+3+\sqrt{(3B+1)^2+16B^2}),\qquad
 p=(1,R)/\sqrt{1+R^2},\qquad R=2(\Lambda-1)/(\Lambda-2)\in(2,3).
```
Write $F$ for the false scalar in direction $p$ and $`\Pi`$ for the true Perron projection in physical coordinates. In the basis $`p,(R,-1)/\sqrt{1+R^2}`$ divide each letter by its own scalar. The true letter is $`\widehat T=\mathop{\mathrm{diag}}\nolimits(1,\eta)`$, $`\eta=(5B+3-\Lambda)/\Lambda`$. The false letter has entries $`\widehat F=\left(\begin{smallmatrix}1&b'\\c'&g\end{smallmatrix}\right)`$, where rank one gives $b'c'=g$. The known two-copy formula gives
```math
  g=\frac{(R-2)[A(R-2)+R]}{(1+2R)[A(1+2R)+1]}
  \ \ge\ g_K=\frac{12}{35(7A+1)W^{K+1}}.
```
Since $`R-2=2/(\Lambda-2)\le4/\Lambda`$, this gives $`g\le4(A+3)/[5(5A+1)\Lambda]<1/(5\Lambda)`$. The smaller true eigenvalue on this plane is at least one. Together with $`\Lambda<2W^{K+1}`$ this proves $`\eta-g\ge4/(5\Lambda)>2/(5W^{K+1})`$. [Perron calculation and entrywise buffer error](a-deterministic-adverse-order-on-the-physical-cycle.md#what-a-run-of-true-transfers-measures)

Consider one eligible triple. On replacing the true runs of this part by $`\Lambda^\ell\Pi`$, each single unit scalarizes. The ungrouped reference assigns penalty $`k=(F/\Lambda)^a\in[\lambda/2,2\lambda]`$ per violated Boolean clause, $`\lambda=(2559/2560)^a\le2^{-96}`$. Wire every selector outside its three interiors to one. With all three marked copies initially treated as singles, the three local systems are independent. All incidences of every free center are in its own seed. Thus the three raw marginal laws $`p_i^0`$ depend only on $O$ and the layout, even if earlier tested values are also revealed.

Use raw coordinates $`t_i=1-x_i`$. At $`t_i=0`$ its marked letter is true. At $`t_i=1`$ it is false precisely when $`s_i=1`$. In the ungrouped reference, given the gate selector $`\tau`$, the conditional probability of this event is $k^2/(1+k^2)$ for $`\tau=0`$ and $1/2$ for $`\tau=1`$. Indeed the two possible violations in the positive-tail gate are $`s_i\ne \tau\land y_i`$ and $`s_i\land\neg x_i`$, with $`y_i=1`$. After summing this selector its false probability conditional on $`t_i=1`$ is some $`\beta_i\ge\lambda^2/8`$. These three letter statuses are conditionally independent before grouping.

The grouped scalar divided by the separate scalars, averaged at independent false probabilities $u,v,w$, is the upper left entry of the product of the three interpolated letters $`(1-u)\widehat T+u\widehat F`$, and similarly for $v,w$. Multiplication gives
```math
       G(u,v,w)=1+g\{uv+vw+uw[\eta(1-v)+gv]\},\qquad 1\le G\le4 .
```
This also gives the exact correction **before** summing any auxiliaries by putting the three actual false indicators in the arguments. These indicators depend only on $`x_i,s_i`$. The grouped wired raw law is therefore
```math
        \nu(t)=\frac1Z\prod_{i=1}^3p_i^0(t_i)\,
                      G(\beta_1t_1,\beta_2t_2,\beta_3t_3).
```
Its atoms have a floor independent of the size of the interiors. At fixed auxiliaries and selectors a raw flip affects at most $`1+18\cdot5=91`$ scalar clauses. Each ungrouped probability is at least $`[1+(2/\lambda)^{91}]^{-1}`$, giving $`\min_t\nu(t)\ge s_0=[1+(2/\lambda)^{91}]^{-3}/4`$.

Define $`\mathcal L(\nu)=\sum_t(-1)^{|t|}\log\nu(t)`$. It vanishes for all degree-two log-densities. Write $x,y,z$ for $`\beta_1,\beta_2,\beta_3`$. The ratio of the products of the even and odd atoms reduces to $E/O'$, where
```math
 E=(1+gxy)(1+gyz)(1+\eta gxz),\quad O'=G(x,y,z),\quad
 E-O'=gxyz[\eta-g+g(y+\eta(x+z))+\eta g^2xyz].
```
In particular $`\mathcal L(\nu)\ge\Delta`$, where the fixed choice
```math
       \Delta=\frac{g_K}{8}\,\frac{2}{5W^{K+1}}\,
                          \left(\frac{\lambda^2}{8}\right)^3 \in(0,1)
```
follows from $`O'\le4`$ and $`\log(1+t)\ge t/2`$ for $`0\le t\le1`$, using just the leading lower bound in the bracket. On the same three-bit cube the Boolean multilinear expansion of $`\log\nu`$ has cubic coefficient $`-\mathcal L(\nu)`$. Adding that single coefficient times $`t_1t_2t_3`$ to the constant, unary and pair terms fits all eight atoms exactly. Its value and all lower-order coefficients can be computed by summing the finite wired interiors.

## Comparing a triple after arbitrary earlier raw observations

For any prescribed $`\varepsilon>0`$, the constants $`R_0,L`$ and then $n$ can be chosen to give total variation distance at most $`\varepsilon`$ between the active physical law of an eligible triple and this same $`\nu`$, conditional on $O$ and **any** observations of other centers. The other eligible triples can remain free. We give details since wiring three disconnected regions and then coupling them by a single printed unit affects the exchange.

Replace only this triple's runs. Each entry changes by relative error at most $`10\,2^{-L}`$ for a true run of length at least $L$. For any desired $`\alpha>0`$, $L$ can make the combined unnormalized error lie between $`e^{-\alpha}`$ and $`e^\alpha`$. This holds pointwise through the full nonnegative trace including its exceptional connector. The conditional Boolean law $`\widetilde P`$ after replacement has density ratio in $`[e^{-2\alpha},e^{2\alpha}]`$ to the original conditional law. The resulting product has scalar factors in the three interiors, one grouped correction $G$ and an arbitrary exterior ring contribution.

Sample independently from $`\widetilde P`$ and the wired reference including unsummed auxiliaries. Extend the latter's selectors by ones. For each seed grow its component in the union of that seed and the zero-selector sets of both replicas on the **whole** selector graph. A specified union of zero components on $j$ specified vertices in the original active physical law has probability at most $`q^j,\ q=2\lambda`$. Flipping those selectors to one is injective at fixed set and preserves all observed raw bits and majority. Expansion removes $Jh j$ equality violations and the remaining Boolean costs can gain at most $5j$, where $h$ is the selector expansion bound. The bridge adjustment costs at most $`\rho^{2D_1j}`$, $`D_1=a(5+16J)+1,\ \rho=(W^K+2)/(W^K-1)`$; the original constants give $`\lambda^{Jh-5}\rho^{2D_1}\le q`$. In the wired system the same deletion bound holds with $`k^{Jh-5}\le q`$. All exterior selectors equal one and all boundary equality clauses are included. During deletion the *unsummed* grouped factor stays fixed at fixed $`x_i,s_i`$. [Minority-component comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector) · [Two-replica comparison](pairwise-sources-on-joined-expanders.md#comparing-a-physical-pair-with-the-wired-reference)

A grown connected set of size $d$ has at most $`8^{2(d-1)}`$ possible shapes and at most $4^d$ internal pairs of masks. Their sizes sum to at least $d-20$, and each mask in the set comprises whole zero components. Apply the two deletion bounds, charging the density ratio once for the replaced physical replica. The chance that any of the three grown sets leaves its respective interior is at most
```math
       3e^{2\alpha}q^{-20}\sum_{d\ge R_0+1}(256q)^d .
```
The additional bad event of at least $N/4$ zeros outside the combined interiors has probability at most $`e^{2\alpha}2^N q^{N/4}`$ by deletion of the complete physical minority. Take $n$ large enough for the combined interiors to contain fewer than $N/4$ sites.

On the good event interchange **all three** grown regions, their hosted auxiliaries, and all three raw center bits in one operation. All neighboring selectors across a grown boundary are one in both replicas. Every factor involving a transferred center belongs to a host in its seed, and the entire grouped correction moves between the replicas. All local singleton factors match and the outer ring contribution stays fixed. The outside-zero count provides majority slack. The grown sets and the good event are invariant, giving a weight-preserving involution exchanging the triple. Total variation is bounded by the two bad-event estimates plus $`e^{2\alpha}-1`$ for the replaced law. Choose $`R_0`$ first with $`e^{2\alpha}\le2`$, then $L$ to give the required $`\alpha`$, and finally increase $n$. All necessary floors and the odds gap above are independent of $`R_0,L`$.

For the statement on the **unconditioned** target set $`\varepsilon\le s_0\Delta/64`$. The physical YES passive probability is at most $`\kappa^N`$, where $`\kappa=(1+\zeta)1.01(1+\lambda)^2/2<0.6`$ at the original constants. For each tested triple $i$ the posterior passive probability given its entire raw complement has expectation at most $`\kappa^N`$ under $`\pi`$. Thus except on mass $`m\kappa^N/\varepsilon`$ all these posteriors are at most $`\varepsilon`$. For eligible triples there the full conditional raw marginal is within $`2\varepsilon`$ of $`\nu`$. If $`d_{\rm TV}\le s_0/2`$, the absolute change of $`\mathcal L`$ is at most $`16d_{\rm TV}/s_0`$ by the log derivative on each of eight atoms. Combining the posterior estimate with the eligible-count estimate proves the first assertion. For a specified triple the eligible probability is at least $`(1-\kappa^N)b`$, and its bad-posterior probability is at most $`\kappa^N/\varepsilon`$. [Exponential YES phase bound](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

## From the product of wired triples to a complete pairwise graph

A future raw bit summed out of a pairwise law can induce a cubic dependence on its neighbors. Work instead with all $r$ eligible triples jointly at the record $O$. Write $`P_*=\bigotimes_{i=1}^r\nu_i`$. The preceding comparison is uniform at every prefix with the same $`\nu_i`$, so it gives a **pointwise** joint lower bound. Let
```math
      g_0=s_0\Delta^2/64,\qquad
      \varepsilon\le\min\{s_0\Delta/64,\,s_0g_0/16\}.
```
Then
```math
        P(\mathbf t\mid O)\ge(1-\varepsilon/s_0)^rP_*(\mathbf t)
                          \ge e^{-g_0r/8}P_*(\mathbf t).
```

For each $i$ put $`U_i(t)=\nu_i(t)-h_0(-1)^{|t|}`$, $`h_0=s_0\Delta/32`$. This preserves normalization and every one- and two-site table on the triple by summing one alternating coordinate. Along this shift the derivative of entropy in nats is $`\mathcal L(\nu_{i,h})`$ and its second derivative is $`-\sum_t 1/\nu_{i,h}(t)\ge-16/s_0`$ through $`h_0`$. Hence $`H(U_i)-H(\nu_i)\ge h_0\Delta-8h_0^2/s_0\ge g_0`$. The product $`U=\bigotimes_i U_i`$ has exactly the same pair marginals as $`P_*`$ also across different triples.

If a proposal vanishes on a raw word, the positive physical law gives infinite cost. Otherwise its conditional log-density $`\log Q_X(\mathbf t\mid O)`$ on the rectangular fiber is a sum of constants and unary and pair functions. Its expectations under $`P_*,U`$ agree. Thus
```math
 D(P_*\Vert Q_X(\cdot\mid O))
   =D(U\Vert Q_X(\cdot\mid O))+H(U)-H(P_*)\ge r g_0 .
```
Jensen's inequality $`\log C(P_*,Q_X(\cdot\mid O))\ge D(P_*\Vert Q_X(\cdot\mid O))`$ and the pointwise lower bound give conditional second moment at least $`e^{3r g_0/4}`$. Sum over records with $`r\ge bm/2`$. Cauchy–Schwarz gives $`\sum_{\rm good}P(O)^2/Q_X(O)\ge P(\mathrm{good})^2`$. Finally $`\pi_X\ge(31/32)P_X`$, and projecting a full proposal onto its raw bits can only decrease $C$. In particular
```math
     C(\pi,Q)\ \ge\ (31/32)^2(1-e^{-bm/8})^2
                                   \exp(3g_0 b m/8).
```
This uses one quadratic log-density on each conditional fiber. A hidden mixture index or an unrestricted three-body source can change the conclusion. The calculation gives the exact coefficient needed for a wired local completion. A layout with four adjacent trailing controls now gives exponential full cost for every single visible law with learned three-body terms. [Four-site calculation and full physical comparison](four-adjacent-gates-against-three-body-source-laws.md)

The reproducer checks 72 conditional averages by independent contractions of actual physical letters. At $`\beta=(1/5,1/3,1/2)`$ the measured log odds at $K=1,2,4$ are respectively $`6.14108951\,10^{-18}`$, $`5.85545488\,10^{-24}`$, and $`5.32550417\,10^{-36}`$. Sixteen integer traces of buffered five-row gates with all private bits summed and the exceptional probe included give strictly positive contrasts. A finite scalar model verifies 524,288 simultaneous three-region exchanges and three future marginals. Two six-bit tables match on all 21 singles and pairs, reproduce the entropy identity for nineteen fully connected pair models, and give exact local cubic fits. Summing one future bit in a separate positive pairwise law gives a nonzero alternating ratio, explaining the need for the joint comparison. [Executable checks](../experiments/dense_pairwise_three_site_obstruction.py)
