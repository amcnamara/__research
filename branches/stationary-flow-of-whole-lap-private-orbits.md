# Stationary flow of the whole-lap private heat bath

On the fully frustrated all-$`A`$ printing, the four-way orbit update changes the private word with exponentially small probability at stationarity when the ordinary helpers are free. This holds for every three-lap order. On the stratified expanding family the stationary flow across the named cut, divided by the mass of its smaller basin, is also exponentially small with high probability. With every ordinary helper pinned to one, this normalized flow has a positive size-independent lower bound on every order. The exact update on arbitrary private words requires the three lap one-counts and the local data at the three joins. [Dense native wall construction and planted-word control](a-wall-barrier-for-the-all-frustrated-triangle-heat-bath.md) · [Printed meaning of a helper pin](private-evidence-and-four-position-frustrated-records.md)

## The exact orbit update

Use $n$ triangle names and three even laps, each of length $n$. Let $`\mathcal G=\{000,011,101,110\}`$ complement the entire private words of the indicated laps. Write $`\mathcal L`$ for fewer than $n/2$ ones in $`g_i=(1-h_i)\oplus(i\bmod2)`$ on lap one, and $`\mathcal R`$ for its complement. For an orbit $O$, let $`A_O`$ and $`B_O`$ be the sums of its **unnormalized actual native** masses on these two sides, after summing all geometric, pad, orientation and helper variables. If the update selects a member of $O$ in proportion to its weight, its normalized cut flow is exactly
```math
 \phi_{\rm orb}=
 \frac{\displaystyle\sum_O A_OB_O/(A_O+B_O)}
      {\displaystyle\min\left(\sum_O A_O,\sum_O B_O\right)} . \qquad (1)
```
This identity includes every orbit and every first-lap tie.

First close each lap into its own private cycle, and write $`W_c(h)`$ for the resulting native weight. Put $`u_i=h_i+1-h_{i+1}`$ with the closed successor, and $`x_i=t^{u_i-1}`$, where $`t=2^{-256}`$. The four original geometric patterns on each frustrated triangle give, apart from a common scalar,
```math
 F(x,y,z)=1+xy+xz+yz,\qquad F(x^{-1},y^{-1},z)=F(x,y,z)/(xy).
```
When two laps are complemented, $`x_i`$ is inverted on exactly their positions. The product of the $`x_i`$'s on either closed lap is one since their exponents telescope. Thus the entire geometric contribution is invariant **at every private word**. The common base endpoint penalty also has constant sum $3n$.

Give each helper likelihoods $`w_0,w_1\ge0`$, of positive sum, and write $`q=(tw_0+w_1)/(w_0+w_1)`$. Dividing its weight by $`w_0+w_1`$ gives a factor $q$ on $00$ and one otherwise. For free helpers $q=(1+t)/2$. For a helper pinned to one, $q=1$. Since $`N_{00}-N_{11}=n-2|h|`$ on a single circular lap, an element $G$ flipping a pair of laps obeys
```math
 \frac{W_c(Gh)}{W_c(h)}
 =q^{\,2\sum_{i\ {\rm flipped}}h_i-2n}. \qquad (2)
```

Restoring the printed joins changes the successor only on the last mark of each lap. At each such link the right preference cost changes by at most two. Its summed helper ratio is between $q$ and $`q^{-1}`$. Consequently $`D^{-1}\le W(h)/W_c(h)\le D`$ with $`D=q^{-3}t^{-6}`$. The actual ratio is computable exactly. Multiply the three helper corrections and the four-pattern triangle corrections for the at most three owners of those terminal marks. The sum of the base exponents is constant for both successors. Formula (2) times this local correction at each orbit member gives four positive rational weights for the actual heat bath. [Native atom evaluator, orbit transition and exact flow](../experiments/whole_lap_orbits_on_frustrated_triangles.py)

## Free helpers suppress orbit transitions

Let $`P_c`$ be the closed-lap law and $`Q_c(h)=P_c(Gh)`$, for a nonidentity $G$. In the state interaction graph a triangle factor touches at most six private sites and a state belongs to at most two triangles. Each helper edge is already inside one of these factors. The maximum degree is at most ten, so the two flipped laps contain an independent set of at least $2n/11$ sites. Given its exterior, the bits of this set are independent under each law.

For free helpers a conditional one-probability $p$ lies in $`[\epsilon,1-\epsilon]`$, with $`\epsilon=t^4/(4+t^4)`$. Even at fixed geometric differences, switching one private state changes its two printed endpoint penalties by at most four and two helper factors by a ratio at most four. The bound survives summing the geometric records. On a flipped site (2) multiplies the odds by $q^2$ in passing to $`Q_c`$. Squaring the Bernoulli affinity gives the exact local deficit
```math
 1-\mathop{\mathrm{Aff}}\nolimits^2
 =\frac{p(1-p)(1-q)^2}{1-p+p q^2}
 \ge\epsilon(1-\epsilon)(1-q)^2 .
```
Multiplying the conditional affinities and summing the exterior shows that
```math
 \mathop{\mathrm{Aff}}\nolimits(P_c,Q_c)\le e^{-\gamma_t n},\qquad
 \gamma_t=\epsilon(1-\epsilon)(1-q)^2/11>0 .
```
Both normalized laws change by a pointwise factor at most $D^2$ on restoring the three printed joins. The actual affinity is therefore at most $`D^2e^{-\gamma_t n}`$.

Each stationary transition from $h$ to $Gh$ has mass at most $`\sqrt{P(h)P(Gh)}`$, since both atoms occur in its orbit sum. The probability of changing *any* private word in one equilibrium orbit update is at most $`3D^2e^{-\gamma_t n}`$ on every layout. The flow numerator in (1), normalized by the total partition, is at most $`2D^2e^{-\gamma_t n}`$ because a crossing changes lap one. The probability of a move from a fixed planted word can be of order $t$ as shown by the earlier two-join formula. The stationary bound integrates over the full private law.

## Pricing the smaller basin on the stratified inputs

Let $`Z_<,Z_>`$ use **strict** first-lap inequalities, with ordinary free helpers. In the closed-lap shuffled ensemble their log masses have the same distribution. To see this, rotate both of the first two laps by one slot, including their private states, and apply a fixed permutation of the triangle names sending each class $P$ to $`P\oplus110`$. These operations preserve the six independent uniform parity-slot lists in distribution. They preserve every closed native weight under the associated word bijection and complement the first staggered count. This symmetry uses a spatial rotation of the word.

Within a fixed parity-slot list, transposing two triangle names exchanges just one local exponent between two triangle factors. At fixed $h$ the ratio is between $t^4$ and $`t^{-4}`$ because each exponent changes by at most two and every contribution is positive. The same bound applies after summing any specified basin. Exposing the six shuffled lists one entry at a time gives a bounded-differences martingale for either log mass with at most $3n$ steps and increment at most $`4|\log t|`$. The transposition coupling exchanges the two possible entries in the unrevealed part. Thus with probability tending to one, $`|\log(Z_\lt /Z_>)|=O_t(n^{2/3})`$. A fixed linear tolerance has exponentially small exceptional probability. The bounded number of same-parity exchanges in the simple-host construction changes this comparison by a constant, and restoring the three private joins costs another constant factor. These properties hold simultaneously on a positive-probability family of the simple expanding bottleneck layouts. [Random class construction and bounded simplification](a-wall-barrier-for-the-all-frustrated-triangle-heat-bath.md#the-euler-host-expands)

First-lap ties also have controlled mass. Every tie has $n/2$ single flips lowering the count. Their weight ratios are at least $`\epsilon/(1-\epsilon)`$, and a word reached this way has at most $n/2+1$ inverse flips. Thus tie mass is at most $`2(1-\epsilon)/\epsilon`$ times the lower strict mass on every layout. It follows that $`\min(P(\mathcal L),P(\mathcal R))\ge\exp[-o(n)]`$ on the typical stratified layouts above. Combining this with the affinity estimate gives $`\phi_{\rm orb}\le\exp[-\gamma_t n+o(n)]`$. The earlier planted orbit gives a lower bound $`\phi_{\rm orb}\ge c_t/[(1+t)^{3n}(1+2\sqrt t)^{3n}]`$ with $`c_t>0`$, by its exact four atom ratios and the full native partition upper bound. In particular the normalized flow has exponential order at this fixed activity. For any supplied layout the affinity upper bound divided by its actual smaller basin probability remains valid.

Ordinary one-site heat baths and these orbit updates both preserve the native law. Starting in stationarity conditioned on either basin, any prescribed mixture or sequence of those steps reaches the other side by time $T$ with probability at most $`T\exp[-\Omega_t(n)]`$ on the stratified hard family. This follows by counting equilibrium crossing transitions and dividing by the initial basin mass. A report of a visited private word, with any completion of its other variables, consequently has full native importance moment at least $`\exp[\Omega_t(n)]/(T+1)`$ against the complete target.

## Pinned helpers and finite flow values

When all helpers are pinned to one, the closed weights are equal throughout each orbit. Each non-tied orbit has two members in each basin, so (1) gives exactly $1/2$ on the three closed laps. Each actual printed weight differs from its common closed orbit weight by at most $`D=t^{-6}`$ in either direction. On a word in the strict lower basin the actual heat bath therefore crosses with probability at least $`1/(1+t^{-12})`$, which is also a lower bound on $`\phi_{\rm orb}`$ for every layout and every size.

There is a partial-pinning version. Pin any subset of helpers to one and keep all others free. For closed laps the exponent of $`q^{-1}`$ in $`W_c(Gh)/W_c(h)`$ is the sum of $`1-h_i-h_{i+1}`$ over the free helper edges of the two flipped laps, directly from the helper table. If some phase crossing lap one meets at most $s$ free helpers, its weight ratio is at least $`D^{-2}q^s`$ on the printed layout, with $`D=8t^{-6}`$. Pairing the two lower members of each non-tied orbit with their images gives $`\phi_{\rm orb}\ge1/(1+D^2q^{-s})`$. In particular $`O(\log n)`$ free helpers on one crossing pair of laps permits inverse-polynomial stationary flow.

The finite program summed all 1,024 orbits of a 204-clause original layout, using exact rational arithmetic. The table gives the actual normalized flow rounded **down** to eight decimal places.

| Penalty $`-\log_2t`$ | Ordinary helpers free | All helpers pinned to one |
| ---: | ---: | ---: |
| 2 | 0.41375803 | 0.48964307 |
| 8 | 0.14611773 | 0.18975845 |
| 256 | 0.13725490 | 0.18181818 |

The checker compared the printed and closed weights on every original private word at both helper settings, verified 8,192 orbit ratios, reconstructed six total native masses from literal helper truth tables, and tested 4,144 rotation identities and 96 conditional odds changes. The small fixture and the stratified growing-family bounds address different sizes. [Exact native orbit enumeration and rotation checks](../experiments/check_whole_lap_orbits_on_frustrated_triangles.py)
