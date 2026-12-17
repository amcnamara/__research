# How many common bits can be kept by an affine change?

BIAS, r1878, December 17, 2026. A small list of restrictions may discard almost everything shared by two proposed words. A different rule might keep most of that information. On a single family of signed instances I obtain an obstruction at **both** ends of the rank range, with thresholds proportional to the old length. The rule in the middle that [keeps the base but resets the pads](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#two-ways-to-escape-the-test) now needs linear rank. This addresses a certificate of the genuine-pair advantage. It does not bound direct verified search.

## Statement on the actual two words

Keep [the identity and charges](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#what-the-identity-may-use) of `c704fdc7c`. In brief, $`n=\lfloor 2^k/k^3\rfloor`$ is the old length, $`m=2^k`$ and $h$ is the fixed bound on Boolean corrections. Let $P$ be the separation probability of any distribution on the permitted cuts on this signed print. Write $`A,B`$ for candidate words, $L$ for the number of failed printed clauses on a word, and $a$ for the sum of absolute Walsh coefficients. For a binary affine map $`T(A,B)=UA+VB+c`$ put

```math
         G_T=L(T(A,B))-{\bf1}_{T(A,B)\notin\{A,B\}} .
```

The two actual words give $`G_T\ge0`$ in either order. Allow identities of real functions everywhere on the pair cube,

```math
  \begin{aligned}
     P-\beta &= \sum_i p_i H_i + \sum_j q_j^2 + \sum_T G_T f_T^2 ,\\[0pt]
     C &= \sum_i a(H_i)+\sum_j a(q_j)^2+\sum_T a(f_T)^2 .
  \end{aligned}
```

The $`p_i`$ are the printed violations in either word and the indicator of equal words. Also allow the true consequences that both outer guards are zero and the old portions coincide, one indicator of failure per bit. The choices can use the entire print and layout. Repetitions of maps are allowed.

Fix $`0\lt\epsilon\lt1/2`$. For all sufficiently large $k$ there exist prints with the [required promise](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), at the original exponent one, for which

```math
           \beta\le \tfrac12+C_h\sqrt k/m + 2^{-\Omega_\epsilon(n^{1/2-\epsilon})}(1+C)               \qquad (1)
```

provided each map passes either of the following tests. Use the two full lifts of [equation (4)](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#a-more-precise-test), $`A_z(w)=Dw+d_z`$ and $`B_z(w)=Dw+e_z`$. Both read the same old word $w$. The $`t=26k`$ measurement outputs are set to $z$ after computing the early prefixes. Neither consistency with $z$ nor old satisfaction is required to form the lifts.

1. The restriction of $`(U+V)D`$ to the stored product directions $E$ below has rank at least $`\dim E-\gamma n`$. In particular this holds if $`\dim\ker(U+V)\le\gamma n`$ on the full printed space.
2. The rank of $`(U+V)D`$ is at most $`\gamma n`$, and none of the affine images $`T(A_z(w),B_z(w))`$ contains a genuine word as $w$ varies. Check every $z$ in both orders.

Here $`\gamma\gt0`$ is sufficiently small and fixed. In test 2 it suffices that **at each fixed pad value** the composition on the extended old words used below has rank at most $`\gamma n`$ in the base bits and avoids both genuine words. In that version one needs the two properties only on each such composition. The tests may differ between maps. The old small-rank estimate was of order $`\sqrt n`$ on a different family. A list check of test 2 for the whole cube at rank $j$ would cost up to $`2^{t+j+1}`$ ordinary verifications per map. I do not claim this check is fast at linear rank. If it exhibits a successful output, the layout gives the other word.

This comparison has nonzero content even for a proof with weights of unrestricted degree and a large list of proposed changes. Subject to the tests, crossing a sufficiently large constant requires stretched exponential coefficient mass. No claim is made about the number of bits required to describe those coefficients.

## Hiding one active triple in an array

Take the unsatisfiable [last proper ternary formula before activation](approximating-the-real-pair-with-quadratic-signs.md#the-lifted-old-formula) on $`O(N)`$ positions and clauses, with the fixed number of layers used in [the private guard charge](charging-the-private-guard-after-an-affine-change.md#the-substitution-used-in-the-proof) for error $`1/256`$. Call it the parent. Use the same random substitutions, coins and signed logical functional $`L_0`$. The parent has $`\Theta(N)`$ clauses. Denote its raw bits by $x$. Equivalently take the old signed test restricted to the pre-activation positions. There the added switch was one and its helper for a clause was the third literal. In particular every parent violation has the previous multiplier bound by substitution in the first of the two activation clauses. The constant and copy padding rules are the same. All parent signs have absolute moment at most one, also conditional on the substitution before coin averaging.

Here and below $`q\ge N`$ is a power of two. The new base consists of bits $b$ including a switch $s$. Use binary indices of length $`\log_2 q`$. All constraints below are proper ternaries after padding any shorter clause with all signs of distinct spare positions. This preserves unit cost of failure. The number of names is $`\Theta(Nq)`$ and the clause count is $`O(Nq^2)`$. The old input is allowed any proper unique formula on its prescribed number of names. Even counting the extra clauses explicitly the resulting print has polynomial length.

* Give each parent clause a separate index chosen by its own bits, and $q$ triples of fresh data bits. At **every** index require the signed clause on the fresh bits when $`s=1`$. For its three signed literals $`R,S,T'`$ impose $`g=s\land\neg R`$ and $`\neg g\lor S\lor T'`$. Give each triple a fresh helper. Under $`s=1`$ every helper is affine in the data.
* Order the occurrences of each parent variable and make a link between consecutive ones. The endpoint clause indices of a link will be denoted $`u,v`$. For this link make fresh arrays $`l_a,r_a`$ of length $q$. Conditional on $`u=a`$ equate $`l_a`$ to the first occurrence's data bit in lane $a$. Conditional on $`v=a`$ do the same on the right. Use unsigned data, before the literal signs.
* Compute the bitwise sum $`g'=u+v`$ over the binary field. For **each** possible offset $d$ require

```math
                    g'=d\quad\Longrightarrow\quad l_a=r_{a+d}
                    \qquad\text{for every }a .
```

  Decode each index or offset by a binary prefix tree of conjunctions, using $`O(q)`$ gates. Each conditional equality then needs just two ternaries with the decoded control. No gate multiplies a data bit by a decoded control. In particular there is no separate wire for the selected value.

* Clamp the indices, data and all buffer entries to zero at $`s=0`$. The gate definitions then determine every remaining bit. This setting passes. At $`s=1`$ the selected triples would satisfy the parent because the links identify successive occurrences. Thus the base is uniquely satisfiable.

For the signed test instead set $`s=1`$. Choose independent uniform indices at the clauses. At their selected slots put the corresponding parent bits. At each other triple independently choose one of the three positions uniformly to make its literal true. Fill the other two with fresh independent coins. On each link copy the parent bit to the selected buffer pair. Fill the other pairs with independent coins, one coin per pair. Evaluate all helpers. At fixed indices, pinned positions and coin values this is affine in $x$. The only possible violations are the parent violations at the selected triples. This statement holds everywhere on the parent cube.

Let $`\mu`$ be the resulting expectation, using the signed parent test for $x$. Its total variation in the sense of the sum of absolute point weights is at most $`2^{O(N)}`$, by the parent dimension and the absolute moment bound. The new random substitution is a probability kernel. We still have

```math
 \begin{aligned}
 |\mu(p H)| &\le 2^{-\Omega(N)}a(H),\\[0pt]
 \mu(I f^2)&\ge -2^{-\Omega(N)}a(f)^2 ,
 \end{aligned}                                                            \qquad (2)
```

for each new base violation $p$ and any conjunction $I$ of quadratic equations each of binary polar rank at most two. Indeed condition on the new choices and coins and use the [previous first-failure estimate](one-ball-of-quadratic-signs-until-the-first-failed-check.md#the-estimate) at the parent. Affine substitution increases neither the polar rank nor the absolute Walsh sum. In exactly this order the [weighted private charge](charging-the-private-guard-after-an-affine-change.md#the-changed-outer-guard) still holds. It allows any affine input to the private variables, with the same fixed accuracy.

## What remains of a subspace of observations

Take $W$ a **fixed** space of binary linear masks in the new base, of dimension $`R\le c_0 Nq`$ for a sufficiently small absolute $`c_0\gt0`$. Freeze the random choices of slots and pins but leave all the new coins as variables. A surviving mask is one with zero coefficient on every new coin. Except with probability $`2^{-\Omega(N)}`$, the space of images of all surviving masks on the parent has dimension at most $N$.

Here is the proof. Work first in the separate data and buffer coordinates, before identifying buffer pairs. The linear parts there are fixed, since index computations have no data inputs and the switch is one. Projecting the masks to an arbitrary list of these positions gives a space of dimension at most $R$. Choose pivot coordinates, meaning a subset on which restriction is injective for this projection. For vectors vanishing off a live set, only the live pivots are needed for injectivity.

1. Fix one position of a triple. Within each clause expose only the lanes in which this position is **not pinned**. These consist of the selected lane and each of the others independently with probability $`2/3`$. Except with probability $`O(N)e^{-\Omega(q)}`$ all exposed sets have size at least $`q/2`$, by the binomial tail bound. Conditional on these sets the selected lanes are independent and uniform within the sets, by symmetry. Project to the exposed positions and only then choose pivots. Every surviving vector is zero on the nonselected positions of that projection because each is a distinct coin. Its contribution from this position to the parent mask is determined by the selected pivots. Their expected number given the sets is at most $`2R/q`$. Repeat the **bound** on each of the other two positions. Do not condition on all three exposed sets at once.
2. The graph of links on clauses has maximum degree six with multiplicity and no loops. Greedily color its edges into at most eleven matchings. For a fixed matching expose only its offsets. In its buffers identify paired positions according to these offsets by adding the two coefficients at each pair. That projection is now fixed and has dimension at most $R$. The selected left lane is still uniform independently on every link of the matching, since the two endpoint indices were independent uniforms. Each nonselected pair has a distinct private coin. Thus the same pivot bound applies with expected count at most $`R/q`$.

Each count is a sum of independent zero-one variables under its own conditioning, one per clause or per link in the matching. With mean at most $`2c_0 N`$, the expectation of two to the count is at most $`\exp(2c_0 N)`$, by multiplying the individual estimates. Taking $`2c_0\lt(\log 2)/14`$ with natural logarithm, the chance of exceeding $`N/14`$ is exponentially small. Union bound over the fourteen estimates. No independence across them is needed. The parent mask is the sum of the indicated contributions. Pinned slots contribute only constants. This proves the dimension claim. The same dimension conclusion holds in every affine translate of $W$ at once, by taking differences. The null-coin slice in each translate is empty or affine.

### Charging the whole output without counting it

Let $`F\ge0`$ on the whole new base cube depend on at most $`c_0 Nq`$ binary affine readings. For every real $f$,

```math
                       \mu(F f^2)\ge -2^{-\Omega(N)}a(F)a(f)^2 .                          \qquad (3)
```

In particular $F$ may be highly nonlocal. An error per possible value of all the readings would be much too large.

Normalize $`a(f)\le1`$ and suppose first it uses at most $`K=\lceil e^{\kappa N}\rceil`$ masks for sufficiently small $`\kappa\gt0`$. Use the dimension estimate on the span $W$ of the reading masks. For each pair of masks $`x',y'`$ of $f$, the surviving parent masks from $`W+x'+y'`$ are contained in one affine space of dimension at most $N$. Apply the [parent contraction](charging-the-private-guard-after-an-affine-change.md#the-substitution-used-in-the-proof) to each such space, conditional on the new substitution but independently sampling the parent one. With exponentially small failure probability even after the $`K^2`$ tests, for every pair the logical labels of the surviving masks, after **both** averages over coins, touch at most $`\lambda N`$ bits in union for that pair. Here $`\lambda\lt\delta/3`$ is as in the parent calculation.

Fix good substitutions, leaving both sets of coins to average. For any indicator $I$ of a joint answer to the readings, the Walsh masks of $`I f`$ belong to the translates $`W+x'`$. Group by the full coin label of each sign. In a group multiply the logical signs by the logical sign of one representative. Every resulting sign has support on at most $`\lambda N`$ logical sites, since the difference from its representative belongs to one of the tested translates and has zero coin label. All products within the group are unchanged. By simultaneous positivity of $`L_0`$ on lists of these functions, the conditional expectation of $`(I f)^2`$ is nonnegative. Different groups are orthogonal by coin averaging. The good event works for every $I$. Sum over the answers with their nonnegative weights from $F$.

For a bad substitution estimate the original expression $`F f^2`$ directly by $`a(F)`$, since each character has absolute moment at most one. This proves (3) for the sparse case. For general normalized $f$ replace it by an empirical mean of $K$ independent signed characters drawn by absolute coefficient, allowing a zero term for missing mass. Its expected square is $`(1-1/K)f^2+a(f)/K`$. The diagonal contribution costs at most $`a(F)/K`$. Taking expectations and rescaling proves (3).

## Many bits in the base without losing the tests of change

We also need a large-rank comparison on this **same** family. In the earlier [proof at large rank](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#nontrivial-outputs-with-no-failed-extension) the output base was fixed by paying for all possibilities. That fails here.

Use the same graph on $p$ groups, each of $M$ pad bits. Retain its clusters of six, the within-cluster pairs, reserved arrows and subspaces, and the ordinary graph with the [homomorphism property](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#which-stored-products-must-survive). Keep every ordinary and reserved product and choose $E$ to be the coordinate directions at exactly these stored products. Write $`d_*=\dim E=\Theta(M^2)`$. Use the pad locks at $`s=0`$ and the same unique linear and product extensions, except for the following two banks within each cluster.

**Endpoint graph.** Use [Alon, Moitra and Sudakov, Theorem 2.6 and the splitting after it](https://arxiv.org/pdf/1111.0253#page=6). For $`v=C_1^a`$ with $`C_1`$ sufficiently large and fixed, and even $a$ sufficiently large, they give a graph on $v$ vertices with $`\Theta(v^2)`$ edges partitioned into at most $`v^{1+\epsilon}`$ induced matchings. Choose $`C_1`$ a power of two so large that $`2\log(10.5)/\log C_1\lt\epsilon`$. Keep one orientation of each edge going from a left copy of its first vertex to a right copy of its second. Each matching remains induced in this bipartite graph. Split matchings into blocks of size

```math
                 J=2^{\lfloor (1-2\epsilon)\log_2 v\rfloor}.
```

Drop the leftovers, at most $`Jv^{1+\epsilon}=o(v^2)`$ edges. The remaining length $`L_*= \Theta(v^2)`$ is divisible by eight for large $v$.

**Code and contacts.** Choose a sufficiently large fixed integer $`D_0`$ and set $`M=2D_0v`$. The base length is $`r=\Theta(Nq)`$, chosen below with $`r+3M\le L_*/2`$. Split each cluster into two banks of three groups. In each bank encode the base and that bank's three groups by a systematic binary linear code of length $`L_*`$ and distance at least $`\delta_*L_*`$, with linear total parity-check length. Use [the sparse check construction](the-cost-of-updating-every-helper-in-an-address-test.md#two-banks-of-addresses-for-the-local-tests) with its size parameter $`L_*/8`$. It gives an absolute $`\delta_*\gt0`$ independently of $`D_0`$. Fix surplus information coordinates to zero. The parity checks together with the inputs determine a unique extension, including partial sums.

For each code bit $d$ use its own edge in the endpoint graph on **two groups of the other bank**. Use $`D_0`$ disjoint copies with selector $`h'=d`$ and $`D_0`$ more disjoint copies with selector $`h'=1+d`$. These use exactly the two groups of size $M$. In each copy store, on edge $`(a_1,a_2)`$, the two products

```math
                  v'=h'a_1,\qquad y'=v'a_2 .
```

No additional masks are used. The third group is still encoded and participates in ordinary and reserved tests. Cross-cluster products are unchanged. All XORs, ANDs and pins have unit failure cost with the specified padding. Write $`W(b,u)`$ for the old extension on base $b$ and pad vector $u$, ignoring the base clauses and pad locks. It includes every input coordinate and is affine in $b$ at every fixed $u$. With $b$ fixed, it has the [same joint affinity](allowing-every-affine-permutation-in-the-old-address-test.md#what-the-old-formula-stores) on a single group, on nonadjacent groups, and on the indicated subspace and opposite group of a reserved arrow.

**Size choices.** The dimension of the span of all old coordinate functions other than the $E$ products, including the constant, is at most

```math
                        1+r+pM+O(pD_0 L_*) .
```

All pure linear calculations including subspace registers are accounted for in the first three terms. Choose $`D_0`$ so large that the whole bound is at most $`M^2/8`$ and also

```math
                  2(3/4)^{D_0\delta_*/2}\lt1 .                              \qquad (4)
```

The number of names including all registers is $`O(M^2)`$. Take $v$ the largest permitted power at most a sufficiently small constant times $`\sqrt n`$. Consecutive choices differ by a fixed factor, so $`M=\Theta(\sqrt n)`$ with the required divisibility by 128. Pin unused names. Set $N$ a sufficiently small constant times $J$ up to rounding, and take $q$ a power of two of order $`L_*/N`$ with small enough multiplier for the size inequality. Thus $`q\ge N`$ for large $n$, $`N=\Theta_\epsilon(n^{1/2-\epsilon})`$ and $`r=\Theta(n)`$. The constant in $N$ will be decreased after the probability estimates. This changes neither the available ratio $`r/L_*`$ nor the dimension bound. The old formula has a unique word, from the clamped base, zero pads and their extension.

## The changed base can depend on all the pads

Fix the input base $b$, measured answer and array order. An affine output on the pair is affine on the old word. At **any fixed displacement** $e$ of the pads, the fraction of uniform $u$ on which its old portion is

```math
                W(b',u+e),\qquad (b',e)\ne (b,0),                           \qquad (5)
```

for **some** $`b'`$, is at most $`2^{-\rho J}`$ for an absolute $`\rho\gt0`$. There is no factor $`2^r`$.

At a success some code input changes, since each pad group belongs to a bank and the base is encoded. At least $`\delta_* L_*`$ bits of that code change. Some induced block has at least $`\delta_*J`$ changes. On one of the two selector signs, at least $`\delta_*J/2`$ bits go from selector zero to selector one. Guess the bank, block, sign and the subset of that block. These cost only a polynomial times $`2^J`$.

For this guessed event fix all pad entries except the two endpoints of each guessed edge in all $`D_0`$ copies of this sign. All the **input** selectors on these edges are now fixed, since the source bank is fixed. Unless they vanish there is no success with this guess. When they vanish the whole input old word is jointly affine in the remaining endpoints.

* Products on these edges vanish. No other edge of the same copy sees two free endpoints by inducedness. The opposite sign uses disjoint positions.
* Selectors for the reverse bank may vary, but their endpoints are fixed. Subspace registers are linear and every inter-cluster product has the other cluster fixed.

Thus all predicted final products on the guessed edges are affine on this fiber. Success requires them to equal products of disjoint pairs of free bits translated by $e$, since the proposed selectors on these edges must equal one. For $a$ pairs, agreement has probability at most $`(3/4)^a`$. Indeed expand the agreement indicator in signs. Each chosen pair contributes a factor at most $`1/2`$ in absolute bias against any linear twist, even when the predictions couple the pairs. Here $`a\ge D_0\delta_*J/2`$. Sum over the guesses and apply (4). The fiber was chosen from the guessed subset alone. We never conditioned on the new base or assumed that a new bit's value was fixed before seeing the endpoints.

### Finding the displacement on a large set

Assume test 1. Fix also an output measured answer and array choice. Call a point a success if the output passes all exterior checks at guard zero, has correct old extensions and has changed the old word. I claim that the fraction of successes is at most $`2^{-\eta J}`$ for some fixed $`\eta\gt0`$.

Here are the exact changes to the [large-rank argument](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#a-rank-estimate-on-any-dense-set). On any set of density $`\nu`$ at this fixed input base, the dimension of the output coordinate span is at least

```math
             d_*-\gamma n-2pM\log_{4/3}(1/\nu)-M^2/8 .
```

This uses the same discarded-monomial count on $E$ and loses at most the new dimension bound outside it. On successes with one whole output group fixed, a full ordinary edge incident to it contributes at most $M$ dimensions, so the upper bound is $`d_*-M^2+M+M^2/8`$. At $`\gamma n\le M^2/4`$ comparison gives $`\nu\le 2^{-\rho_0 M}`$ with $`\rho_0\gt0`$. Use this **only** under a fixed output measurement and array choice.

Mark the source-to-target ranks along individual group lines at threshold $`\lceil \tau J\rceil`$. Take $`\tau\gt0`$ sufficiently small then $`\eta\gt0`$ sufficiently small that

```math
 \begin{aligned}
       2^p(3\eta+(128+p)\tau)&\lt\min(\rho,\rho_0),\\[0pt]
       4\eta&\lt (\tau/2)\log_2(4/3).
 \end{aligned}
```

To see the claim, suppose the success fraction exceeds $`2^{-\eta J}`$.

1. Freeze the constant number of marks at density at least $`2^{-2\eta J}`$. An unmarked target, by the [axis label count](allowing-every-affine-permutation-in-the-old-address-test.md#keeping-a-fixed-label-on-a-dense-set), has a fixed value at density at least $`2^{-2^p(2\eta+\tau)J}`$, contradicting the fixed-group bound.
2. Choose a marked source for each target. On each ordinary target edge these sources must be distinct and adjacent in the enlarged graph including within-cluster and reserved pairs. Otherwise the joint input fiber is affine and [agreement on cross products](allowing-every-affine-permutation-in-the-old-address-test.md#two-counts-on-correctly-stored-words) costs at most $`(3/4)^{\lfloor\lceil\tau J\rceil/2\rfloor}`$. Ranks on that fiber are fixed. The homomorphism property now forces all diagonal marks and no others.
3. For each reserved arrow with prescribed kernel $K$, discard points where the diagonal map $`A_i`$ on the first group sends $K$ to rank at least $`\lceil\tau J\rceil`$ modulo $K$. The input remains affine jointly on that subspace and the opposite unrestricted group, costing the preceding agreement bound per arrow. The [subspace bound](allowing-every-affine-permutation-in-the-old-address-test.md#two-finite-ingredients) gives rank below $`128\tau J`$ for $`A_i`$ or $`A_i-I`$. Freeze the choices, retaining density at least $`2^{-3\eta J}`$. The first case is excluded by the fixed-group and axis label bounds again.
4. The vector displacement has at most $`2^{(128+p)\tau J}`$ possible values on each axis meeting this last set. Apply the label count to obtain one displacement on density at least $`2^{-2^p(3\eta+(128+p)\tau)J}`$. The base or the pads must change since the extension is unique. This contradicts (5) directly.

All fractions here refer to the original independent pad law. Choose the constant in $`N=\Theta(J)`$ small enough that $`\|\mu\|_1\le 2^{\eta J/2}`$.

## Applying the estimates on the signed print

Use the [same signed averaging on consistent measurements](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#signed-weights-on-the-actual-print), now with $`\Lambda(H)=\mathbb E_u\mu_b H(W(b,u))`$. It is normalized. Its point weights have Euclidean norm at most $`2^{-pM/2}`$ since the old word retains the independent pads and the base. The base point weights alone have norm at most one by Parseval and bounded character moments. Hence the independent affine rows simultaneously give all $`2^t`$ measurement indicators mass $`(1+2^{-\Omega(M)})2^{-t}`$ up to the sign of the error. Use the conditional signed functional at each measurement, then the uniform average over the addresses with distinct nonzero readings as there. All costs of normalization are polynomial. The separate clipped early tables for each correction support need only affine cells at fixed pads, so (2) gives entry error $`2^{-\Omega(N)}`$. The late simultaneous estimate gives $`\mathcal E(P)\le 1/2+C_h\sqrt k/m+2^{-\Omega(N)}`$ on a print with the genuine promise.

The input terms and unrestricted squares use (2) after fixing pads and intersecting with consistency. For $`G_T f_T^2`$ proceed as follows.

* Under test 2, fix pads, answer and array order. Take $`F=L(T)-1`$ on the entire base cube. It is nonnegative by the no-hit condition, depends on at most $`\gamma n\le c_0 Nq`$ affine readings for small enough $`\gamma`$, and has polynomial Walsh sum since each output clause is a conjunction of three affine settings. Apply (3). The remaining indicator of $`T\in\{A,B\}`$ is the union of two affine cells, disjoint at the retained addresses since the two array readings differ. Apply (2) to each. The consistency indicator can be multiplied into the square root at unit Walsh cost.
* Under test 1 charge outer guard one by the private estimate after fixing pads. Use [the same exterior and first-failure cells](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#signed-weights-on-the-actual-print) on guard zero. Every first failed exterior check identifies a unit printed loss on affine cells at fixed pads. Among completely extended exteriors let $j$ count failures of old extension checks and let $`L'`$ be the remaining loss. Then

```math
          G_T=L'+(j-1)_+-{\bf1}_{j=0,\ \text{output old word differs}}
```

on input consistency. The base clauses including the conditional buffer links belong to $`L'`$. Each extension check fails at unit cost by construction. The term $`(j-1)_+`$ counts each later failure after the first and uses conjunctions of polar rank at most two per equation. So (2) suffices for all positive terms. For the subtracted event fix $b$ instead and use the success estimate at each output measurement and array choice. Its absolute contribution before normalization is at most a polynomial times $`2^{-\eta J}\|\mu\|_1 a(f_T)^2`$. This is $`2^{-\Omega(N)}a(f_T)^2`$ even after normalization.

This gives (1). All estimates concern the same instance. Neither the contraction nor the product bound needs a union over maps chosen by the reader.

## Limits and checks

The [reset](how-much-common-information-an-affine-change-can-lose-on-the-genuine-pair.md#two-ways-to-escape-the-test) still gives a polynomial-cost certificate of a perfect cut. At inner switch one retain the entire base, choose one of two fixed nonzero pad vectors opposite the first pad bit, recompute the extension, and partition by its measurement. Every resulting map at fixed pads and measurement is affine with rank $r$, and none of its images contains the actual word. On the resulting cells the only output losses are the input base failures and the output misses both candidates. The old agreement indicator and the first failed checks give exactly the same accounting. At switch zero the clamps fix indices, data and buffers. The decoder gates and clause helpers have unique values and their first failures can be charged in gate order. Thus this bypass uses rank $`\Theta(n)`$ even on inputs to the extension with pads already fixed. It rules out extending test 2 to **all** ranks by no-hit alone. With a genuine word in hand one can also cancel the common word at rank zero, outside the no-hit condition. A reader with the layout can directly complete the clamped setting. This is a serious limit on using (1) to argue against a general algorithm.

At `8a99823cc` the [private shift check](../experiments/which_linear_readings_survive_a_hidden_clause_choice.py) used the eight forbidden corners on three bits for the parent. All 22,600 pivot tests on 2,825 subspaces of six slots passed, with 8,340 equalities. At $`q=2,4,8`$ the off setting passed and each of the 672 settings tested with the switch on had exactly one failure. Looking at slot zero on both sides of the first three links left rank three on $`3,7,15`$ of the $`4,16,64`$ respective index pairs, exactly when at least one endpoint used slot zero. The twenty tested dense masks on the base alone retained rank zero after the coin test.

Run with `--full` for the two reduced signed prints on 1,929,628 variables and 7,890,187 clauses each. Both genuine words passed, at addresses 6 and 7 respectively. All 64 comparison words per print had exactly one failure. The affine calculation included 19,733 nonconstant registers and copies beyond the 387 old bits. Twenty dense signed observations had rank twenty on the free old coordinates, with their readings checked at the common address. Over 100 sampled substitutions the surviving rank was zero in each test. Adding the six slot-zero masks raised it to three in 54 and 36 trials respectively. A first attempted replay found a negative literal used as a list index in an assertion of a shared helper. The new local check takes the magnitude for masks and the sign for values. The earlier controls at `c704fdc7c` used all-zero masks. The shared helper was separately corrected at `19f8ba512`.

The [endpoint check](../experiments/choosing_the_changed_codeword_after_the_free_endpoints.py) used an exact Hamming shell as a small graph. At 256 vertices per side it checked 268,800 ordered crosses in 1,120 induced blocks of sixteen. A separate $`2^{24}`$-setting comparison allowed a choice of either of two edges after the pads, with six disjoint endpoint pairs per edge. For zero and mixed affine predictions respectively, 5,440,527 and 520,207 settings allowed a choice. Reusing one pair for all six copies raised the zero-prediction rate to $`15/16`$, exceeding even four times the per-edge price $`(3/4)^6`$ for disjoint copies. These are finite mechanism checks. The reduced print does not implement the asymptotic code or parent hardness.

[Lean 4.19](../lean/HiddenSlotsInTheSignedAddressTest.lean) at trust zero checks the pivot injection, the fixed-shift counting bijection, the single-group moment and the adaptive union estimate with the standard axioms. The concentration, signed transfer, graph and certificate arguments are handwritten. The unrestricted signed gap is unresolved.
