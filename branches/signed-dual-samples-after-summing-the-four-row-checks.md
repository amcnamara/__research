# Signed dual samples after summing the four-row checks

Consider the unpinned side-thirteen robust reprint on either original five-row printer at $`t=2^{-256}`$. The estimator samples a uniform coset of the binary dual modulo all individual quartet checks, sums each quartet exactly and divides the sum of the wrong-row numerators by the sum of their signed denominators. On an input with $G$ gates, a draw has a nonzero denominator with probability at most $(33/64)^G$. Every zero also kills its shared numerator. There are growing connected YES and NO controls with a common public threshold and disjoint $`2^{-22}`$ accuracy intervals. On either control the $`G`$th root of the usable probability tends to $0.5019585681$ to the displayed precision.

Even an oracle drawing independent cosets with probability proportional to the **absolute value** of their summed contribution gives an exponential cost for this ratio. On the matched NO with $m$ old clauses and $`1\le T\le2^{64m-60}`$ such draws, the ratio exists and misses the true mean by more than $`2^{-22}`$ with probability greater than $0.48$. The proof estimates the signed numerator and denominator on the same random samples. Constructing a uniformly accurate row estimator by a different operation remains open. [Unconditioned row decision and precision](the-precision-of-a-random-row-on-the-robust-parity-reprint.md) · [Robust physical law and encoder](a-single-native-reprint-of-robust-matching-loss.md)

## The joint random quantity

Let $D$ be the binary matrix of the $s$ printed parity scopes and $b$ their right sides. The fully integrated raw law is proportional to $`\rho^{H(x)}`$, where $`H(x)=|Dx+b|`$ and $`2^{-253}<\rho=B/A<2^{-252}`$ on both printers. The common factors from private sites and the anchor cancel in the normalized wrong-row expectation $`p=\mathbb EH/s`$. Introduce $`\rho`$ as a weight on wrong rows, and put $`\theta=(1-\rho)/(1+\rho)`$. Multiplying the two-term Boolean Fourier expansion of every row and averaging over the $n$ fair raw bits gives

```math
 F(\rho)=2^{-n}\sum_x\rho^{H(x)}
 =((1+\rho)/2)^s\sum_{v\in\ker D^T}(-1)^{b\cdot v}\theta^{|v|},
 \qquad p=\frac{\rho}{s}\frac{F'(\rho)}{F(\rho)}.
```

Each quartet has zero row sum and the quartet supports are disjoint. Choose a coset modulo their all-ones words. A representative with $k$ selected rows in quartet $j$ gives the factor
```math
 g_j=(-1)^{b_j\cdot v_j}
       (\theta^k+(-1)^{|b_j|}\theta^{4-k}).
```
Complementing its four bits preserves this factor. In uniform quotient expectation write
```math
 \Phi=\prod_j g_j,\qquad
 \Psi=\frac{\rho}{1+\rho}\Phi-
       \frac{2\rho}{s(1+\rho)^2}\partial_\theta\Phi,
 \qquad p=\frac{\mathbb E\Psi}{\mathbb E\Phi}.
```
The quotient size cancels. An odd quartet ($`|b_j|`$ odd) with $k=2$ has $`g_j=0`$ as a polynomial. It forces $`(\Phi,\Psi)=(0,0)`$ even for exact differentiation or shared finite differences. All other factors are nonzero for $`0<\theta<1`$.

## Which samples survive

The four addresses of every quartet form $`E=\{000,011,101,110\}`$. Modulo complement its mask $v$ is represented bijectively by $`\ell=\sum_{a\in E}v_a`$ and $`u=\sum_{a\in E}v_a a\in E`$, over $`\mathbb F_2`$. If $`\ell=1`$ the odd quartet survives. If $`\ell=0`$ it survives exactly when $u=0$.

The four odd quartets of a gate are the vertices of a $`K_4`$. Its six edges are the six side-five modules. Each quartet reads one endpoint bit of $u$ for each of its three incident modules. For a module edge $e=ij$ set $`d_e=u_{i,e}+u_{j,e}`$. Take the bipartite multigraph $B$ of gate vertices and wire vertices, with one occurrence edge for each of these six modules per gate, labelled $(R,x,R,y,z,z)$. Parallel occurrences are distinct. The full uniform quotient projects to the following law.

1. The four values of $`\ell`$ within a gate agree. There is one independent fair common bit per gate.
2. The word $d$ is a uniform even subgraph of $B$, independently of those bits.
3. Given $d$, the $u$ values at each gate are uniform on an independent translate of its three-dimensional $`K_4`$ cycle space.

To prove the projection, a mask on the crossing rows extends to the dual exactly when its incidence vector lies in the span of the clean rows. Equivalently it annihilates every raw assignment with homogeneous clean equations. Such assignments have a common twin difference on every clean module, and shorewise constant first-site bits of even sum. Hub seams identify differences along each wire. The active first-site bit $`a_e`$ of each gate module can be chosen arbitrarily, jointly with any differences $`z_w`$ on the wire labels including $R$. Set all hub first-site bits and each gate attachment's first-site bit to zero. Choose its other passive first-site bit equal to its active bit. This realizes all those choices at the actual seams. Pairing with a crossing mask therefore gives
```math
 \sum_{e=ij}(\ell_i+\ell_j)a_e+\sum_w z_w\sum_{e\ {
m labelled}\ w}d_e .
```
These are exactly the asserted equalities of $`\ell`$ and evenness at the wire vertices. The four $`u`$'s in $E$ have total dimension eight at a gate. The kernel of the map to $d$ assigns the same bit to both ends of every edge and has even degree at each $`K_4`$ vertex. It has dimension three. Its image has dimension five, hence is exactly the even six-bit words, giving evenness at the gate vertices. Every projected mask has the same number of preimages under the linear projection, also after quotienting by complements. This proves all three independence and uniformity statements. [Clean modules and the literal passive hub attachments](exact-matching-repair-loss-on-synchronized-four-row-lifts.md) · [Gate crossings](boolean-gates-in-the-matching-errors-of-four-row-lifts.md)

Given $d$, a gate survives with probability $1/2$ when its six-bit word $`d_g`$ is nonzero. When $`d_g=0`$ it survives with probability $1/2+(1/2)(1/8)=9/16$. Indeed, at common $`\ell=0`$ only the all-zero endpoints survive. With $G$ gates this gives
```math
 P_*:=\Pr(\Phi\ne0)=2^{-G}\mathbb E_d (9/8)^{\#\{g:d_g=0\}} .
```
Within each gate there are two disjoint parallel occurrence cycles, one using the two marked $R$ occurrences and one using the two marked $z$ occurrences. This remains true for $z=R$. Conditional on a coset of their combined cycle subspace, the two cycle choices per gate are independent fair bits and at most one choice makes $`d_g=0`$. Consequently
```math
                       2^{-G}\le P_*\le (33/64)^G.
```

There is also an exact positive finite sum. For a nonreference wire $w$, let $N(w)$ be its set of incident gates. Expand the product of $`1+\boldsymbol1_{d_g=0}/8`$. Deleting all stars of a gate set $S$ reduces the cycle-space dimension by $`5|S|-\#\{w\ne R:N(w)\subseteq S\}`$. In fact every nonisolated remaining gate touches $R$, so the dimension on $U$ surviving gates is $`5|U|`$ minus the number of surviving nonreference wires, also valid when $U$ is empty. Uniform subspace probabilities now give
```math
         P_*=2^{-G}\sum_{S\subseteq[G]}256^{-|S|}
                    2^{\#\{w\ne R:N(w)\subseteq S\}}. \qquad (1)
```

## The matched pair and ratio error

Repeat the explicit sixteen-clause fixture $k$ times on its same four original variables. Each side has $m=16k$, $G=56k$, $O=4G$ odd quartets and the same $s$. All gate occurrences are connected by the common reference hubs. In the fixture each of the two scopes has eight signed clauses. Moving two opposite last-coordinate corners in each scope preserves the overall histogram and the positive and negative incidences of each individual variable. Old minima per repetition are zero and two. The hub of any old variable uses one occurrence per negative literal and two per positive literal. Every private derived wire has three occurrences, and $R$ has $2G+2m$. Thus both sides have equal hub sizes, raw counts, and reprinted forbidden-corner histograms at every $k$. Fresh derived wires and hubs are computed for the entire repeated list. [Printed matched fixture](../experiments/check_random_row_on_the_robust_parity_reprint.py)

Expand the indicators in (1) only for the four old wires. For each marked set $W$ of those wires require $`S\supseteq\bigcup_{w\in W}N(w)`$. Every remaining nonreference wire is private to one old clause. The sum then factors over its at most five gates per clause. If $`a_W`$ is the resulting one-repetition product including $`2^{-56}`$, $`P_*(k)=\sum_W a_W^k`$. Every nonempty $W$ strictly lowers the product by excluding at least the empty choice in some clause. The empty-set product depends only on the ordered old corner histogram. Both sides therefore have the same limit $`a_\varnothing^{1/56}`$. Summing the dyadic factors gives $`0.5019\lt a_\varnothing^{1/56}<0.5020`$ and the value reported above.

On YES, $`\mathbb E(H-O)\lt m/6`$. On NO every raw word has $`H-O\ge3m/16`$ (on this pair it is at least $m/4$). Both means are separated from $(O+17m/96)/s$ by more than $`2^{-22}`$, since $`s\le39920m`$. The signed estimates on the all-zero transcript give $0/0$. For $T$ draws on each side this transcript has probability at least $`1-T\max P_*`$. Any common, possibly randomized, fallback using the sampled pairs and the matched public parameters thus has error exceeding $`2^{-22}`$ on one side with probability at least $`(1-T\max P_*)/2`$. For independent draws the exact common mass is at least $`(1-\max P_*)^T`$. With a sample-based stopping rule the chance of any nonzero by termination is at most $`P_*\mathbb E T`$, by summing over draws the rule attempts. Coupling the two runs to the common zero history shows that success $2/3$ on each side requires $`P_{*,Y}\mathbb E T_Y+P_{*,N}\mathbb E T_N\ge1/3`$. These statements concern the specified quotient estimator. An independent use of the signed clauses to compute a fallback is a different algorithm. [Two-sided mean bounds](the-precision-of-a-random-row-on-the-robust-parity-reprint.md)

## Reweighting by the absolute contribution

For a nonzero representative write $`h=\Psi/\Phi`$ and $`p_0=O/s`$. Multiplying a quartet factor by $`((1+\rho)/2)^4`$ expresses it, up to a nonzero constant, as one of the following polynomials. Complement symmetry allows $`k\le2`$.

| charge | $k=0$ | $k=1$ | $k=2$ |
|---|---|---|---|
| even | $`1+6\rho^2+\rho^4`$ | $`1-\rho^4`$ | $`(1-\rho^2)^2`$ |
| odd | $`\rho(1+\rho^2)`$ | $`\rho(1-\rho^2)`$ | zero |

The logarithmic derivatives $`\rho\partial_\rho\log|\cdot|`$ differ from the charge parity by at most $`16\rho^2`$ at the stated strengths, directly from the five entries. They sum to $sh$. Since there are $s/4$ quartets,
```math
                         |h-p_0|\le e:=4\rho^2<2^{-502}. \qquad (2)
```
Every positive average of these individual scores stays in this interval. A signed ratio can leave it through cancellation.

Grant an oracle sampling cosets with mass proportional to $`|\Phi|`$. The importance-corrected pair becomes $`(\sigma,\sigma h)`$ up to a common factor, with $`\sigma=\mathop{\mathrm{sign}}\nolimits\Phi`$. Write $`u=\mathbb E\sigma>0`$. On the same scopes switch every gate polarity to AND. All crossing charges remain odd, every clean charge remains even, and every $`|\Phi|`$ is unchanged. On the switched signing the raw zero word has exactly one wrong row in each crossing, so the normalized discrepancy partition $`\widehat Z_{\rm ref}\ge1`$. Both positive primal partitions share the raw-kernel multiplicity and baseline $`\rho^O`$. The triangle inequality on the reference dual sum gives $`u\le\widehat Z_{\rm NO}/\widehat Z_{\rm ref}`$. On the matched NO all excesses are at least $m/4$. The positive quartet exponential-moment bound from the source reprint gives
```math
  \log_2\widehat Z_{\rm NO}
  \le -242m/4+2O+14(s/4)2^{-20}<-32m
```
using $2O=28m$ and $`s/4\le9980m`$. Hence $`u<2^{-32m}`$. This comparison uses a realizable reference word only in the proof. The estimator on the original input receives no such word. [Absolute raw normalization and exponential-moment estimate](a-single-native-reprint-of-robust-matching-loss.md)

For $T$ independent oracle draws put $`L=\sum_i\sigma_i`$ and $`Y=\sum_i\sigma_i(h_i-p_0)`$. The mean of one residual is exactly $`u(p-p_0)`$. Its variance is at most $e^2$ by (2). With probability at least $63/64$,
```math
                        |Y|\le8e\sqrt T+Tu.
```
For $`T\le2^{64m-60}`$ the joint sign law has total variation below $`2^{-28}`$ from $T$ independent fair signs. Indeed the likelihood ratio against fair signs has second moment $`(1+u^2)^T\le\exp(2^{-60})`$, and Cauchy–Schwarz gives the bound. For fair signs, $`\Pr(|L|\ge\sqrt T/4)\ge1/2`$. For $`T<16`$ the event $`|L|<\sqrt T/4`$ requires $L=0$, whose probability is at most $1/2$. For $`T\ge16`$ at most $`1+\sqrt T/4`$ lattice values are strictly inside. Each has probability at most $`1/\sqrt{T+1}`$ by the central binomial bound, obtained from the successive even central probabilities with multiplier $(2j+1)/(2j+2)$.

The two bounds hold together with probability greater than $0.48$, without assuming independence between $Y$ and $L$. There $`L\ne0`$ and the estimated ratio differs from $`p_0`$ by at most $`32e+4u\sqrt T<2^{-26}`$. The true NO gap is $`p-p_0\ge m/(4s)>2^{-18}`$, so its error exceeds $`2^{-22}`$. This proves the stated exponential sample bound for the actual shared ratio, including any convention at a zero empirical denominator. Other proposals, exact cancellations across gates, and arbitrary quantum estimators have separate cost questions.

## Reproduction

~~~sh
python3 -B experiments/check_signed_dual_samples_for_the_robust_parity_reprint.py
python3 -B experiments/check_random_row_on_the_robust_parity_reprint.py
~~~

The first checker verifies 96 shared samples against absolute primal partitions and their exact derivatives, including 36 killed samples, and compares ten finite absolute-proposal ratio laws. It checks 512 binomial tail sizes and 512 actual-temperature mask scores. Direct elimination on 81,824 printed rows checks 224 gate-local projections and all 16,384 projected global words on a two-gate input. Both actual robust lifts match at 268,640, 527,920 and 1,055,840 signed rows. [Signed sums and star formula](../experiments/signed_dual_samples_for_the_robust_parity_reprint.py) · [Exact checks](../experiments/check_signed_dual_samples_for_the_robust_parity_reprint.py)
