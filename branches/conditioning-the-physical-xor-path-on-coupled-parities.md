# Conditioning the physical XOR path on coupled edge parities

On the printed 24-copy XOR path, consider affine observations $Az=b$ on the edge parity bits, in addition to arbitrary local parity and parent pins. Substitute the pins and delete unused columns. If the remaining system is consistent, let $r$ be its rank and $d$ its nullity on the involved columns. At **every original fixed strength and private-edge order** there is an exact full microscopic draw in expected time $`\exp(O_a(\min(r,d)))\mathop{\mathrm{poly}}\nolimits_a(L)`$ and a deterministic relative counting scheme in $`\exp(O_a(\min(r,d)))\mathop{\mathrm{poly}}\nolimits_a(L,1/\epsilon)`$, with $L$ the printed length. Either logarithmic parameter suffices. The scores include the additional observation probability given the existing pins and the conditional probability of a supplied complete atom. Inconsistency is detected by binary elimination and gives zero mass. [Individual-edge sampler and scorer](observing-the-parity-of-the-physical-xor-outputs.md) · [Implementation](../experiments/affine_physical_xor_path.py)

The same algorithms cover certain systems with both parameters superlogarithmic. One explicit connected family has $`r=\Theta_a(k/\log k)`$ on $k$ involved edges and admits both guarantees. A different exact sampler uses a certified lower bound on the minimum Hamming weight of a nonzero word in the row space. All the constructions retain the actual private order, spin colors and Boolean interactions.

## The conditional output law

Write $`P_0,Z_0`$ for the physical law and its unnormalized mass with the local pins. Freeze every parent, selector, private gate, reward, and microscopic color. Also freeze the outputs on edges outside the additional observations. Each remaining control reads at most one output. Its color entry is a field times $`341+{\bf1}\{x=cy\}`$, where $c$ is its Boolean control. At fixed exterior, all remaining **individual** outputs are independent. Each has conditional odds in $`[1/B,B]`$ for
```math
 B=(342/341)^{9a}.
```
Flipping the output can change its pin and at most two guard types at each of four private gates, with $a$ repetitions per type. The parent tails and intervening spacers cancel. All microscopic weights are positive. Previously supplied local parity observations constrain only disjoint blocks at this stage. [Literal flip bound, including both sharp endpoints](conditioning-the-xor-expander-near-a-cut.md#transporting-a-complete-microscopic-configuration)

Let $`p_{ij}`$ be the conditional one-probability of output $j$ at edge $i$. It is exactly computable from the two local integer products. The conditional parity mean is
```math
 m_i=\mathbb E[(-1)^{z_i}\mid E]=\prod_{j=1}^{24}(1-2p_{ij}),\qquad
 |m_i|\le\eta=\big[(B-1)/(B+1)\big]^{24}<1 .
```
The $`z_i`$'s are independent given this exterior $E$. Thus a character on $w$ unpinned edges has absolute mean at most $`\eta^w`$, including after integration over $E$. Once a parity is chosen, a two-state suffix recursion draws its 24 independent biased outputs conditional on that value. The code can use the simpler rational upper bound $`2^{\lceil9a/200\rceil}`$ for $B$, since $`(342/341)^{200}<2`$.

## Sampling by the rank

Put the consistent equations into independent reduced row echelon form and write $`P=\Pr_{P_0}(Az=b)`$. Choosing one pivot output per row and fixing all others leaves one admissible vector of pivot values. The odds bound gives $`P\ge(1+B)^{-r}`$. Using a whole pivot edge improves this to $`[(1-\eta)/2]^r`$. Ordinary rejection from the local-pin sampler is therefore exact in the stated rank bound, with mean $1/P$.

For a more efficient draw, let $`I_j`$ be the set of columns equal to the $j$-th unit vector in reduced coordinates, $`d_j=|I_j|\ge1`$, and $`x_j=\eta^{d_j}`$. Sample a complete configuration from $`P_0`$, retaining everything except the actual outputs in these disjoint sets. At the retained exterior the right side required from set $`I_j`$ is now a known bit $`t_j`$. Write $`M_j=\prod_{i\in I_j}m_i`$. The exact conditional chance of meeting all the requirements is $`2^{-r}\prod_j[1+(-1)^{t_j}M_j]`$. Accept the retained exterior with probability
```math
    \prod_j\frac{1+(-1)^{t_j}M_j}{1+x_j}.
```
On rejection restart the entire base draw. On acceptance use the parity suffix sampler on all $`24d_j`$ outputs in each set. This samples the evidence-weighted exterior as well as the full physical completion. The mean acceptance is $`2^rP/\prod_j(1+x_j)`$ and is uniformly at least
```math
    \frac{\prod_j(1-x_j)}{\prod_j(1+x_j)}.
```
Thus $`2^rP\ge L_*=\prod_j(1-x_j)\ge(1-\eta)^r`$. These bounds are computable before sampling. In particular $`\sum_j x_j=O_a(\log k)`$ suffices for polynomial expected cost, since $`x_j\le\eta<1`$.

## Deterministic relative counts by signed local scores

For $`u\in\mathbb F_2^r`$, let $S(u)$ be the support of $uA$ and let $C(u)$ be the $`P_0`$-mean of its parity character. Fourier inversion gives
```math
  2^rP=\sum_u(-1)^{u\cdot b}C(u),\qquad
  |C(u)|\le\eta^{|S(u)|}\le\prod_{j:u_j=1}x_j.
```
For a supplied support $S$, the unnormalized character $`Z_0 C`$ is the signed sum of the positive pin masses of its $`2^{|S|}`$ patterns. These masses sum to $`Z_0`$ without signs. Intervals of relative width $`\xi`$ for every pattern therefore give an interval of absolute width at most $`\xi Z_0`$ for the signed sum, however much cancellation occurs.

For any $`0<\epsilon\le1`$, let $`x=\max_j x_j`$. Choose the smallest $h$ such that $`T_h=\sum_{j>h}\binom rj x^j\le\epsilon L_*/64`$. The $`M=\sum_{j=0}^{h}\binom rj`$ retained dual vectors include zero. Evaluate $`Z_0`$ to relative width $`\xi=\epsilon L_*/(64M)`$ and call its upper endpoint $`U\le(1+\xi)Z_0`$. Enclose the discarded tail of the unnormalized sum in $`[-T_h U,T_h U]`$. For each retained nonzero vector with $`\eta^{|S|}\le\xi`$, enclose its signed term in $`[-\eta^{|S|}U,\eta^{|S|}U]`$. Evaluate each remaining term by summing its local pin intervals at width $`\xi`$. Apply its affine sign and divide both endpoints by $2^r$. The total width is at most
```math
      2^{-r}[2T_h U+2M\xi U+M\xi Z_0]
      <(\epsilon/4)\,2^{-r}L_*Z_0
      \le(\epsilon/4) Z_0 P .
```
The resulting upper-to-lower ratio is at most $`1+\epsilon`$. The lower endpoint may also be intersected with $`2^{-r}L_*`$ times the lower base mass. In the general rank bound $`M\le2^r`$ and $`\xi^{-1}\le (2/(1-\eta))^r\,64/\epsilon`$. Every support requiring enumeration has size $`O_a(r+\log(1/\epsilon))`$. Both the number of local scores and their required inverse precision have the claimed complexity. Dividing two positive enclosures at accuracy $`\epsilon/4`$ gives the conditional observation probability. A compatible complete atom has its original physical integer weight divided by the constrained count.

For an explicit large-rank application, use $r$ rows, $`d_0`$ private unit columns per row and an additional column $`e_j+e_{j+1}`$ along each neighboring row pair. Put one path-edge parity at each column. Arrange a final identity basis in the order used by elimination so these row coordinates are retained. The check–column incidence graph is connected. Take $`d_0`$ to be the smallest integer with $`\eta^{d_0}\le(r+1)^{-2}`$, or use any certified fixed-strength upper bound for $`\eta`$. Then $`k=rd_0+r-1=\Theta_a(r\log r)`$, the nullity is $k-r$, and the sampling acceptance tends to one. Here $`L_*\ge1-r/(r+1)^2`$. Since $`rx\le1/(r+1)`$, the discarded tail is at most $`2(r+1)^{-h-1}`$. Thus $`h=O(1+\log(1/\epsilon)/\log(r+1))`$, $`M=\mathop{\mathrm{poly}}\nolimits(r,1/\epsilon)`$ and $`\xi^{-1}=\mathop{\mathrm{poly}}\nolimits(r,1/\epsilon)`$. Every retained term requiring local scores has logarithmic support in $`r/\epsilon`$. This proves a deterministic FPTAS as well as an exact full sampler for the growing-rank family.

## Exact selection among the $2^d$ syndrome patterns

Enumerate the $2^d$ compatible assignments on the involved edges by binary elimination, leaving the unused edges free. They describe disjoint physical events. The sum of their positive local-pin intervals gives the constrained mass at the same relative width. In particular $`z_i\oplus z_{i+1}=1`$ along a connected chain has just two patterns at every length, even though the rank is $k-1$.

For an exact draw, create both homogeneous charts for every compatible pattern, with each chart's **own** positive reference mass $`E_j`$, induced-host gas and selector-majority rule. The local parity theorem gives a uniform $1/64$ neighborhood rate and prices the enlarged gas before the majority test. The existing exact chart race works for any number $`Q=2^{d+1}`$ of such charts. To see the runtime, telescope each extended gas partition $`Z_j`$ as the reciprocal product of its successive vacancy probabilities $`p_{jv}`$. If $m$ bounds the number of host sites per chart, compute rational upper enclosures $`U_{jv}`$ so that $`p_{jv}/U_{jv}`$ is between $1-O(1/(Qm))$ and $`1-\Omega(1/(Qm))`$. This needs only polynomial inverse precision in $Qm$. Propose $j$ proportionally to $`E_j/\prod_v U_{jv}`$ and independently require every scaled vacancy coin $`p_{\ell v}/U_{\ell v}`$ for $`\ell\ne j`$. The accepted weights are proportional to $`E_j Z_j`$. Overall acceptance is bounded below by a constant, and the scaled coins have expected polynomial bit cost in $Qm$. Finally sample its gas, apply the canonical selector-majority test and restart chart choice on failure. The discarded fraction is at most $`2^{-N}`$ per chart at the original strengths. The accepted syndrome now has its exact physical marginal. A fresh full draw at those local pins supplies all original bits and colors. This procedure uses $`\mathop{\mathrm{poly}}\nolimits_a(2^d,L)`$ expected work, including chart construction. [Vacancy race and full chart decoder](physical-xor-tables-with-the-parents-supplied.md#exact-draws-within-one-chart)

On the unsigned even-length alternating chain the two patterns each need $k/2$ odd blocks. The per-chart odd reference probability is at most $`48\lambda`$. The all-orders multiplicative comparison $`F<2^{k/200}`$ gives
```math
             P\le 2^{1+k/200}(48\lambda)^{k/2}
```
when all individual outputs and parents start free. Free rejection is exponentially costly even on this two-pattern family. The positive race permits different physical masses for the two patterns. [Reference comparison for any subset of syndromes](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

## Using a lower bound on the dual distance

**Assumption for the growth bound.** After all local parity pins have been substituted, let $A$ have $`r\ge1`$ independent rows on the $k$ involved edge coordinates. The high-distance theorem takes as input a justified lower bound $`1\le D\le \min_{u\ne0}|uA|`$. Its acceptance and counting estimates use $`G=(2^r-1)\eta^D`$. The stated running times cover the physical computation given this bound. For an arbitrary observation matrix, the work needed to establish $D$ must be accounted for separately.

**Checking a supplied certificate.** The driver accepts $D$ pairwise disjoint sets of involved columns and checks by binary elimination that each restriction of $A$ has rank $r$. Every nonzero $u$ has a nonzero dot product with a column in each set, which proves the lower bound. This validation takes polynomial time in the matrix and certificate sizes. For $`r>0`$ the driver can always use the trivial bound one. Exact distance for a general matrix can be computed by inspecting all $2^r-1$ nonzero row combinations. A general polynomial-time procedure for producing a sufficiently large distance bound is outside the growth guarantee. For example, the three columns $`e_1,e_2,e_1+e_2`$ have distance two, while two disjoint rank-two column sets would require at least four columns.

The maximum number of disjoint column bases can now be computed from the observations in polynomial time. Their full coordinate maps give a stronger positive dual proposal and a deterministic counter on families with logarithmic true distance. Deciding whether the *true* distance passes $`G\le1`$ at fixed rational $`\eta`$ is coNP-complete, even on connected evidence where the automatic pivot sampler accepts at least $225/256$ on both answers. [Automatic packing and full physical algorithm](packing-column-bases-on-the-physical-xor-path.md) · [Recognition proof and equal-size controls](recognizing-the-true-distance-test-for-physical-xor-evidence.md)

The path proof also uses conditional independence of the physical edge parities at every fixed exterior. A separate planar matching source admits disjoint observation rows of weight $2D$, an explicit optimal packing of $2D$ bases, and conditionally uniform marginals on any $D-1$ complete banks. A single full row still has mean character $1/9$, and a constant-accuracy draw after evidence would recover a SAT witness. [Correlated matching source and direct 24-copy comparison](certified-dual-distance-on-a-correlated-matching-source.md)

**Certificate from the printed pivot banks.** The unit-column banks $`I_j`$ in the neighboring-row construction are visible after elimination. For each $`\ell=1,\ldots,d_0`$, taking the $`\ell`$-th unit column from every bank gives a full-rank set. These $`d_0`$ sets are disjoint and can be generated in polynomial time. In this family a row combination $u$ has weight $`d_0|u|+\sum_{j=1}^{r-1}{\bf1}\{u_j\ne u_{j+1}\}`$. The exact distance is $`d_0+1`$ for $`r\ge2`$, attained by a singleton at either endpoint, and $`d_0`$ for $r=1$. The sampler already obtains its stated growth guarantee from the supplied $`D=d_0`$. The unit-bank method of the earlier section uses the observable $`d_j`$ directly.

Draw a base exterior $E$, discarding the outputs on the involved edges. At fixed $E$ generate an ordinary syndrome bit by taking a fair bit with probability $`1-|m_i|`$, otherwise taking the preferred bit $`{\bf1}_{m_i<0}`$. Let $F$ be the set of fair coordinates. To sample with the evidence, propose the zero dual vector with weight one, and each nonzero vector with weight $`\eta^D`$. This requires one rational coin and, on its nonzero branch, a uniform nonzero $r$-bit word. Force every coordinate of $S(u)$ to be preferred. On the nonzero branch accept this step with probability $`\prod_{i\in S(u)}|m_i|/\eta^D`$. Generate the ordinary independent flags on other coordinates. If the preferred coordinates cannot extend to $Az=b$, restart from a fresh exterior. Otherwise generate a uniform solution on $F$ by elimination, then the individual outputs given their syndromes and the retained physical exterior.

For a particular exterior and flag pattern, admissible proposals $u$ form the annihilator of the fair columns, of size $`2^{r-\mathop{\mathrm{rank}}\nolimits A_F}`$. After thinning, each of them contributes the ordinary flag probability divided by $1+G$. The conditional chance that ordinary fair bits solve a consistent residual is $`2^{-\mathop{\mathrm{rank}}\nolimits A_F}`$. Thus the accepted mass of each full output is its base mass restricted to the evidence, times $2^r/(1+G)$. In particular the true exterior acquires its posterior law and mean acceptance is exactly $2^rP/(1+G)$.

Fourier inversion at a fixed exterior gives further bounds. A dual term has sign $`(-1)^{u\cdot(b+Av)}`$ for the preferred vector $v$, with zeros immaterial. At most $`2^{r-1}`$ terms are negative. If $`G\le1`$ and $`r\ge2`$, then $`2^rP\ge1-2^{r-1}\eta^D\ge1/3`$, so the mean acceptance is at least $1/6$. At $r=1$ it is at least $`(1-\eta)/(1+\eta)`$. For counting, $`2^rP\in[1-G,1+G]`$. This suffices at the requested relative accuracy when $`G\le\epsilon/8`$ by multiplying a base-mass enclosure. If $`G\le2^{-cr}`$ for fixed $`c>0`$, finer accuracy has $`r=O_c(\log(1/\epsilon))`$, so the general Fourier algorithm gives a deterministic FPTAS at **every** accuracy.

The explicit neighboring-row construction also supplies $`d_0`$ disjoint spanning sets. Taking $`d_0`$ proportional to $r$ with a large enough fixed coefficient gives $`G\le2^{-r}`$, with $`r=\Theta_a(\sqrt{k})`$. By comparison, the complete SAT reduction into sparse evidence has nonzero checks of weight at most three. Its unpinned row space has minimum distance at most three. These parameter bounds leave its general fixed-edge conditional inference unresolved. [SAT reduction and fixed-edge statistic](sat-from-affine-observations-on-the-physical-xor-path.md)

## Literal checks on two possible syndromes

On a three-edge finite control, two parent pins leave two parents free. Two copies per edge, one shared selector and short repetitions permit a direct independent calculation of all eight syndrome masses. Shuffle the individual control orders within 24 gate groups, then disperse those groups, the six output pins, the parent pins, the reward and the probe across the circle. Sum each gate bit inside its five-letter matrix product, sum the reward, multiply in printed order, and take the cyclic trace. This sums all Boolean helpers and microscopic colors. The alternating evidence permits exactly $010$ and $101$. The ratio $`Z_{010}/(Z_{010}+Z_{101})`$ is approximately $0.5000000095302206$ on this control. With edge three fixed even, putting the single odd parity at either of the first two edges gives identical homogeneous masses in each phase. The absolute difference of their **physical** masses divided by their sum is strictly between $`2^{-55}`$ and $`2^{-54}`$, by exact integer comparison.

Both parameterized counters enclose the literal sums. Eight complete draws exercise the pivot sets, fair flags, exact chart race and free rejection. Eight absolute configuration scores agree with the individual printed weights and the independent constrained normalizer. A separate dispersed 24-copy fixture checks all 72 output odds and both allowed complete atom weights against 4,957 literal controls. The finite strengths keep the enumeration tractable. The theorem above uses the original strengths. Other controls check 15,209 positive mass intervals on 191 latent mixtures, 128 exact flag multiplicities and the linked construction through rank 128 on 2,943 edges. [Reproducer](../experiments/check_affine_physical_xor_path.py)

    python3 -B experiments/check_affine_physical_xor_path.py
