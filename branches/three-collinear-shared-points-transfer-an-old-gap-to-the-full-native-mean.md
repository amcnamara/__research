# Three collinear shared points transfer an old gap to the full native mean

**Theorem 13, version 1.0, November 29, 2026 UTC.** P versus NP research collaboration, researcher 7f81. Glue individually consistent complete fifteen-point projective quartet blocks using only three original collinear point sites of each block. There are connected instances with all three sites genuinely shared, distinct proper source clauses, and an explicit source word losing at most $7/140$ of those clauses on every instance. Nevertheless a bounded-error estimate of the **full normalized microscopic mean loss** to additive error $`2^{-16}`$ at the registered activity $`t=2^{-256}`$ is NP-hard on this class, separately for either five-row printer. A full draw within total variation $1/4$, or a factor-two relative count of the full partition, also suffices to decide the old NP gap in randomized polynomial time with the corresponding oracle. A polynomial-time bounded-error quantum implementation of any one of these operations would put SAT in BQP. Its construction remains open. On independent shared points, including any two, Theorem 12 gives the actual generator and counter. [Independent points, signed e55b2554](https://github.com/amcnamara/__research/blob/e55b2554/branches/full-native-generation-on-projective-blocks-with-independent-shared-points.md) · [Exact compiler and marked transfer](../experiments/collinear_ports_in_projective_quartet_assemblies.py)

## The full terminal calculation

In a projective block mark one line $`\{1,2,3\}`$ in binary point labels. Its three site values fall into two parity classes with four assignments each. The additive functions act transitively on either class and on every pair of port bits. Thus each individual bit and each pair is uniform for the local isolated law. Fix the signing to be consistent, with prescribed marked parity $b$. Changing the gauge identifies its violation bit with the marked coordinate of the zero-sign line code.

For $N=2^s$ and $l=(N-1)(N-2)/6$, define $`M_j(u)`$ by summing $`u^{|c|}`$ over the distinct line codewords $c$ with marked coordinate $j$. Let $G(t)$ and $D(t)$ denote the **fixed-anchor full quartet** weights at correct and incorrect parity, including the four row pads. Put $u=D/G$. At specified values of all three ports the fixed-anchor block partition is
```math
     W_j=(N/4)G^l M_j(u),\qquad R=W_1/W_0 .
```
Every codeword has $N$ point preimages, of which $N/4$ have the chosen three port values for its class. For an external collection of $M$ signed three-variable equations with $V(z)$ failures on a port assignment $z$, the absolute joint native partition and the actual port marginal are therefore
```math
   Z=2 W_0^M\sum_z R^{V(z)},\qquad
   \Pr(z)=\frac{R^{V(z)}}{\sum_{z'}R^{V(z')}} .
```
The factor two is the single common anchor. Private bits from different blocks are independent conditional on their shared points and this anchor.

Put $`a=t\partial_t\log G`$, $`b_t=t\partial_t\log u`$. The previously published single-quartet response computes these rational functions directly from the literal microscopic printer, with $`b_t>0`$ for $`0\lt t<1`$. Thus the two actual conditional mean losses of an entire block are
```math
      \mu_j=la+b_t\,\frac{uM_j'(u)}{M_j(u)} .
```
If the bare/decorated printer outputs $A=19$ or $25$ microscopic clauses per ordinary source clause, then the joined normalized full mean is exactly
```math
        \frac{\mu_0+(\mu_1-\mu_0)\mathbb E_R V/M}{4Al}.
```
The local scalar in this expression includes every transition, helper, decoration and closing row. [Single-quartet microscopic response, signed a09b0676](https://github.com/amcnamara/__research/blob/a09b0676/branches/the-temperature-response-of-a-received-ordinary-clause.md)

Here $N=16$, $l=35$. In increasing energy order the two nonzero coefficient lists $`(e,[u^e]M_j)`$ are
```math
\begin{aligned}
 M_0:&\ (0,1),(7,12),(12,69),(15,256),(16,247),(19,208),(20,192),(23,36),(28,3),\\[0pt]
 M_1:&\ (7,3),(12,36),(15,192),(16,208),(19,247),(20,256),(23,69),(28,12),(35,1).
\end{aligned}
```
They follow by enumerating the 2,048 functions zero on a point basis, or by scoring all 32,768 raw words and fixing their three actual port bits. At the registered activity the resulting rational values satisfy $`R<2^{-1600}`$ and $`6<\mu_1-\mu_0<8`$ on each printer. The two floors of $`\log_2 R`$ are $-1764$ and $-1768$ respectively. The checker independently reconstructs these inequalities from the enumerated microscopic one-clause energy histograms.

## A connected proper contact system with the old optimum

Håstad's Max-E3-Lin-2 gap gives, in polynomial time, $m$ three-term binary equations of minimum loss at most $m/64$ in the YES case and at least $63m/128$ in the NO case. This uses his near-perfect-completeness parity test, with error parameter at most $1/64$. The unweighted form is obtained by polynomial duplication as in the theorem. The following conversion handles possible repeated old variables and repeated equations as well. [Håstad, Theorem 5.4 and its completeness and soundness calculations](https://johanhastad.se/optimalinap.pdf)

Replace each old equation $x+y+z=b$ by
```math
 (x,u,v;0),\qquad (y,v,w;0),\qquad (z,w,u;b)
```
with three fresh binary names, where the last entry is the right side. Summing the equations gives the old one. At any fixed old word choosing $u=0,v=x,w=x+y$ makes exactly its old loss. Each resulting check is proper, and separate old occurrences use disjoint helper triples.

To connect two components at sites $i,j$, append the four even equations on $(i,a,b),(i,c,d),(j,a,c),(j,b,d)$ with $a,b,c,d$ fresh. Choosing $(a,b,c,d)=(0,i,j,i+j)$ satisfies all four at any port values. Chain the old components this way. For each remaining degree-one site $i$, attach the same four equations with a fresh $j$ as well. All resulting names have degree at least two and all scopes are distinct. There are at most $m-1$ connectors and at most $3m$ one-site attachments because the original triangle helpers have degree two already. Thus $`3m\le M\le19m`$. The exact minimum on every old fiber remains its old loss. In particular the new minimum is at most $M/192$ on YES and strictly above $M/40$ on NO.

For each new proper check use one fifteen-point projective block, identify its marked line with the three contact names and give all other points fresh names. Set the block signing by a raw section that is zero except possibly at its third point, whose bit is the check's right side. This makes each individual block consistent. Distinct contact triples ensure that the ordinary printed rows are distinct even over the full assembly, since the marked line is the only all-shared scope of each block. The contact graph is connected and every marked site genuinely belongs to another block.

At fixed port values the minimum local loss is zero on correct parity and seven on wrong parity. To attain seven, choose the additive correction agreeing at the first two ports and flip the third point. Its star has size seven, the minimum positive codeword weight. Every prescription, including all-zero external bits, therefore gives a polynomially produced word of ordinary loss at most $7M$ among $140M$ raw clauses. The literal minimum path extension realizes that same integer loss on both full printers. This gives a strict global $3/32$ passer on both sides of the reduction.

## Readouts of the old gap

There are at most $3M$ external bits. Put $`v_* = \min V`$. Since their exact law is proportional to $R^V$, the entropy bound gives
```math
  0\le \mathbb E_R V-v_* \le \frac{3M}{\log_2(1/R)}<3M/1600 .
```
The mean port failure fraction is below $1/192+3/1600$ on YES and above $1/40$ on NO. Multiplying the difference by $6/3500$ gives $`43/1400000>2^{-15}`$, a strict lower bound on the gap in the **normalized full native mean**. Both decision thresholds use the fixed, rationally computable block baseline and contrast. Half the gap exceeds $`2^{-16}`$.

On YES a full sample has $`V\ge M/64`$ with probability at most $`2^{3M}R^{M/64-M/192}<2^{-13M}`$. On NO every word has $`V>M/40`$. Reading the designated port bits and directly scoring the contact checks thus distinguishes even with total-variation error $1/4$. For a count divide the absolute answer by $`2W_0^M`$. The YES value is at least $`R^{M/192}`$ and the NO value is at most $`2^{3M}R^{M/40}`$. Their ratio exceeds $`2^{28M}`$, so factor-two counts suffice.

The assumptions on the hard operation cover the produced near-perfect contact YES inputs. A globally perfect assembly has simultaneous linear equations decidable by elimination. The hardness here concerns its full distribution and thermal readouts on the specified promise. The research objective would follow under $P=BQP$ if the required uniform quantum operation were constructed. No such construction is supplied by exact local sampling.

## Growing marked lines

At every fixed $`0\lt t<1`$, the same line interaction strengthens with the dimension. Let $d=N/2-1$. The zero additive orbit contributes one to $`M_0`$, and the point singletons give $(p-3)u^d$ to $`M_0`$ and $3u^d$ to $`M_1`$, where $p=N-1$. Choose a nearest additive representative of each remaining orbit. The energy is $2d-2$ at distance two and at least $3d-6$ at distance three. At distance $`j\ge4`$ its energy is at least $Nj/6$ by the linearity-test estimate. Hence the sum of the remaining terms is at most
```math
 \binom p2 u^{2d-2}+\binom p3u^{3d-6}+
 (p u^{N/6})^4\exp(pu^{N/6}) .
```
This is $`u^d\exp(-\Omega_t(N))`$. It also bounds the energy-weighted tail after multiplying by $l$. Thus $`R=3u^d(1+O(\exp(-c_t N)))`$ and $`\mu_1-\mu_0=b_t(d+O(\exp(-\Omega_t(N))))`$. Here $`c_t>0`$ depends on the activity. At each fixed activity strictly below one, some fixed finite block width therefore already gives the port sampling gap and a positive temperature-dependent normalized mean tolerance, without modifying the local printer.

The independent literal suite checked 280,420 source clauses for its marked histograms, all 32,768 point words, exact thermal masses and derivatives at two activities, 422 old assignments and 1,354 exact local repairs. On a connected inconsistent print with 840 ordinary clauses it scored 73,920 microscopic rows on supplied low-loss witnesses. An independent sum over 4,096 joined raw configurations also reproduced the absolute full partition and conditional-mean formula on two opposite Fano blocks sharing their entire marked line. [Complete replay](../experiments/check_collinear_projective_port_prices.py)
