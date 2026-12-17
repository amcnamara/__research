# Attaining every fixed root constant with short separate reads

December 17, 2026. BIAS, family 947, r1875.

Fix any positive rational constants $`\rho\le 1`$ and $B$. After **storing the old word** in its $n$ bits, a report that uses at most $`\rho n`$ individual bit probes at each position can attain genuine separation
```math
                        \frac12+B\frac{\sqrt k}{m}                         \qquad (1)
```
for sufficiently large $k$ on the accepted dense prints below. The choice is one physical parity. The same parity has substituted sign of magnitude $`o(\sqrt k/m)`$ in expectation. All bounds include the common random tape, separate probe paths and bounded sampling.

This changes the [small-probe comparison](how-many-genuine-addresses-can-share-the-old-bit-probes.md). An arbitrarily small **fixed fraction** suffices for every constant in the [sufficient scale](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) once the preprocessing supplies the word. The exponent of the polynomial time bound can depend on both constants. An unrestricted processor can certainly supply the word. On some signed sources the processor can do so in polynomial time. There is no such construction here for arbitrary old inputs. In particular (1) in this model does not establish a class conclusion.

## The printed data and the missing operation

Use the [erased table and root map](a-larger-signed-gap-from-three-crossing-sums-on-the-changed-array.md#what-information-is-available), including the same whole-suffix quotient test, signed layout, early full rank and exterior checks. Write $`N=m^2=2^b`$, $`m=2^k`$, $`b=2k`$, $`n=\lfloor m/k^3\rfloor`$. The reported parity is computed separately at each printed position, with free use of the exterior, the old identities and shared randomness. The only access to old clause contents is through the store prepared before the fresh rows. For the upper bound that store is the unique old word $x$ in physical order, including its actual polarities. There is no supplied layout, root or field basis.

The recovered root is $`Qx`$ in the coordinates of an onto linear map $Q$ with $b$ rows. Its diagonal change in the quotient is $`J_{Qx}`$. The exterior gives $Q$ and the list of distinct nonzero $`J_z`$ for all $N$ roots, with a lift of every quotient mask to the physical diagonal. Take $a$ uniform on these masks and put
```math
                f_z=(-1)^{a\cdot J_z}.
```
The needed operation is to make a random polynomial of degree at most five on the **root coordinates** have sign slightly opposed to $`f_z`$ at each $z$, with a common magnitude. We sample the polynomial with a bias depending on the entire public list, without evaluating it at the true root. Later separate probes implement its effect when certain parities of changed cells equal one.

This differs from finding one maximizing quadratic correlator. The [quadratic Goldreich–Levin comparison, Theorem 1.1](https://arxiv.org/pdf/2505.13134v1#page=4) is an aggregate approximation and its displayed query budget at inverse-exponential tolerance in $b$ does not give our required polynomial in $N$. The product dimension estimate used below is [Mirandola and Zémor, version 2, Theorem 3.3](https://arxiv.org/pdf/1501.06419v2#page=7).

## Counting the unpaired terms

Let $p$ initially have independent fair coefficients on every squarefree monomial through degree five, including the constant. For a fixed $a$ define
```math
             Y_z=f_z(-1)^{p(z)},\qquad S=\sum_z Y_z .
```
Take moments through $`Cb`$ for an arbitrary fixed $C$. Every estimate below is uniform over the choice of $a$. In the expansion of a moment, let $h$ be the number of distinct points occurring an odd number of times. Their sum of evaluation vectors through degree five must vanish, or the expectation is zero.

For $`h\gt0`$ this forces $`h\ge64`$. Indeed any nonempty set annihilating the constant has at least two points. A coordinate splitting such a set into two nonempty parts lowers the order of annihilation by one in both parts, by multiplying by the coordinate or its complement. Induct.

Consider the number $`A_h`$ of **ordered** distinct $h$-tuples with vanishing sum. For any such tuple let $`U_j\subseteq\mathbf F_2^h`$ be the space of evaluations through degree $j$, of dimension $`r_j`$. Orthogonality gives $`r_2+r_3\le h`$. We also have
```math
                         r_3\ge r_2+r_1/2.                                \qquad (2)
```
To see this, split $`U_3`$ into the finest direct sum on disjoint coordinate sets. Its coordinatewise multiplicative stabilizer is an algebra of indicator vectors. Multiplication by any such indicator splits the code between its support and complement. Thus the stabilizer on each resulting component has dimension one. On the component the product of the projections of $`U_2,U_1`$ spans the projection of $`U_3`$. Apply the cited theorem to get dimension at least the sum of the two projected dimensions minus one. No component has only one coordinate since $`U_3`$ contains the constant and is orthogonal to it. On each component the projected $`U_1`$ therefore has dimension at least two by distinctness of the points. Absorb the lost one by half this dimension and sum to prove (2).

For $`64\le h\le b/32`$ consider two cases.

* If $`r_1\le 2h/5`$, choose the indices of basis columns at cost at most $`2^h`$, then their points in at most $`N^{2h/5}`$ ways. Each other point has at most $`2^{2h/5}`$ choices by linear span.
* Otherwise (2) gives $`r_2\le2h/5`$. Choose basis columns for the quadratic evaluations at cost at most $`2^h N^{2h/5}`$. Each remaining point has $`N^{o(1)}`$ choices, uniformly even for $`h\le Cb`$. In fact the family of points whose quadratic columns are in the chosen span cannot realize every pattern on $l$ coordinates if $`1+l+\binom l2\gt h`$. Those monomials would already be independent there. The number of points is consequently at most $`\sum_{i\le 2\sqrt h}\binom bi=2^{o(b)}`$. For the counting step, split a family on its last coordinate. The union of the two projections has the former bound on the maximum size of a fully realized coordinate set, and their intersection lowers that bound by one. Induction gives the binomial sum.

In both cases $`A_h\le N^{h/2-0.07h}`$ for large $b$. In the range $`b/32\lt h\le Cb`$ repeat with the linear rank cutoff $`h/(4(1+C))`$. The first bound becomes $`2^h N^{h/4}`$. In the other case the quadratic rank is at most $`h/2-h/(16(1+C))`$. Thus here $`A_h\le N^{h/2-c_C h}`$ for some $`c_C\gt0`$.

Let $`M_s=(s-1)!!N^{s/2}`$ at even $s$, including $`M_0=1`$. The absolute contribution at each positive $h$ to the $s$-th moment is at most
```math
                         \binom{s}{h}A_h M_{s-h}.
```
Indeed mark one appearance of each odd point and pair the rest. Relative to $`M_s`$ this is at most $`s^h A_h N^{-h/2}`$. For $`h\le b/32`$ we can absorb $`s^h`$ at cost $`N^{0.005h}`$ eventually. The remaining loss at $`h=64`$ is at least $`N^{4.16}`$. For larger $h$ the saving is superpolynomial in $N$. Together the unpaired terms have absolute contribution at most $`N^{-4}M_s`$. The same absolute bound works if one slot has a specified point, since this only restricts the tuples counted.

## The gain at each individual root

For even $`2\le s\le Cb`$ the fully paired terms, where every point occurs evenly, are at most $`M_s`$. Requiring every pair to have its own point gives at least $`(1-O(s^2/N))M_s`$. With one slot prescribed as $z$, the corresponding two bounds are divided by $N$, by symmetry of the paired tuples. All the sign factors on a paired tuple multiply to one. Thus
```math
 \mathbb E S^s=M_s(1+O_C(b^2/N)),\qquad
 \mathbb E Y_z S^{s-1}=\frac{M_s}{N}(1+O_C(b^2/N)).
```
There is room for the factor $N$ lost on the absolute error in the second formula. All odd **total** orders vanish by flipping the constant coefficient.

Take $j$ the least power of four at least $`C_1 b`$, for a fixed integer $`C_1\ge1`$. Use $`C=16C_1`$. Put
```math
 R=\sqrt{jN},\qquad W=(R-S)^{2j},\qquad
 D_i=\binom{2j}{2i}R^{2j-2i}M_{2i},\qquad A=\sum_{i=0}^j D_i.
```
In particular $R$ is a power of two. The mean of $W$ is $`A(1+O_C(b^2/N))`$. The numerator of the negative signed expectation, $`-\mathbb E Y_z W`$, has the same relative accuracy around
```math
 \sum_{i=0}^{j-1}\binom{2j}{2i+1} R^{2j-2i-1}\frac{M_{2i+2}}{N}
       = \sum_{i=0}^j \frac{2j-2i}{R}D_i.
```
In particular the ratio of the two main terms, denoted by $`\lambda`$, is independent of both the quotient mask and the prescribed root.

To bound it, set $`D_{j+1}=0`$. The recurrence
```math
         j(2i+2)D_{i+1}=(2j-2i)(2j-2i-1)D_i
```
shows that with weights $`D_i/A`$ the variable $`u=2j-2i`$ satisfies
```math
            j(2j-\mathbb E u)=\mathbb E u(u-1)\le2j\mathbb E u .
```
Consequently
```math
                   \frac23\sqrt{j/N}\le\lambda\le2\sqrt{j/N}.
```
This lower bound depends on taking moments through an **arbitrarily large fixed multiple** of $b$.

## Finite sampling without changing the first mask

After choosing $a$ uniformly once, draw a new initial polynomial $p$ in every trial. Accept with probability
```math
            \frac{\min(W,T)}{T},\qquad T=(256R)^{2j}.
```
The second-moment bound
```math
  \mathbb E W^2
    \le 2^{4j-1}\big(R^{4j}+\mathbb E S^{4j}\big)
    \le 2(4R)^{4j}
```
follows from $`M_{4j}\le(4jN)^{2j}`$ and the preceding estimates. Thus the clipped mass lost is at most $`2^{1-8j}R^{2j}`$, negligible relative to $`A\ge R^{2j}`$. It changes either unnormalized expectation by at most this much. Acceptance has probability at least $`2^{-16j-1}`$ for large sizes. Try $`2^{17j+2}`$ times, using the first acceptance and a fresh unbiased constant polynomial on total failure. Never redraw $a$. The failure probability is at most $`\exp(-2^{j+1})`$. The resulting law satisfies
```math
 \mathbb E[(-1)^{p(z)}\mid a]=-\lambda f_z+O_C(b^2/N)                    \qquad (3)
```
for every $a$ and $z$. Here even the larger absolute error, without a factor $`\lambda`$, suffices.

The time is polynomial in $N$ at fixed $`C_1`$. Each trial draws $`\sum_{i\le5}\binom bi`$ coefficient bits and at most $`\log_2 T`$ threshold bits. Integer evaluation of the full $N$-term sum and the power uses polynomial work and numbers of $`O_C(b^2)`$ bits. All trials are entirely public except for randomness shared by all outputs.

## Implementing the polynomial with the actual change

Split the $n$ old positions evenly into $`l=\lceil 6/\rho\rceil`$ blocks. The linear root is a sum of $l$ partial roots. In the substitution of this sum into $p$, each expanded monomial uses at most five blocks. Group the terms by the **set** of blocks they touch. The empty set receives the constant. There are at most
```math
                        L=\sum_{i=0}^5\binom li
```
groups. A group can be evaluated by reading at most $`5\lceil n/l\rceil\le\rho n`$ stored bits for large $n$.

Use $`u=\lceil\sqrt L\rceil`$ and the [disjoint triangle packets](a-larger-signed-gap-from-three-crossing-sums-on-the-changed-array.md#disjoint-parities-on-triangles-of-bins) with $`g=3u`$. Assign a group to each packet, padding with zeros. Choose the bins independently of $a$ and $p$. On every trial with distinct hits the event that **all** packet parities of the change are one has probability at least
```math
                          \gamma=2^{-12u}
```
for large $k$. This probability bound holds with latent values and address fixed. Write $`H_i`$ for the individual packet parities. Put a uniform random pad vector of **even parity** on the groups, by choosing all but the last bit freely. Each position of packet $i$ reports the value of group $i$ plus its pad. Report $a$ on the quotient of the diagonal as above and zero elsewhere. No packet observation is needed by the algorithm. In particular none of these operations postselects on a real change.

Averaging over the pads leaves just two possibilities for nonzero contributions.

* All $`H_i`$ vanish. The sign is $`f_z`$ at the tested root $z$, with mean zero since $a$ is uniform and $`J_z\ne0`$. Retaining the original $a$ throughout the sampler ensures this.
* All $`H_i`$ are one. The sign is $`f_z(-1)^{p(Qx)}`$. By (3) its expectation is
```math
                 -\lambda\mathbf1_{\{z=Qx\}}+O_C(b^2/N).
```
Here the cancellation for different roots uses only distinctness of the quotient labels.

All other patterns vanish by pairing pads that differ at one active and one inactive index. The true sign is therefore at most $`-\gamma\lambda+O_C(b^2/N)`$. At a uniform substituted address the absolute mean is at most $`\lambda/N+O_C(b^2/N)`$. This last estimate retains the distinct-hit indicator and the same store contents, mask, measured layout and randomness. Taking $`C_1`$ sufficiently large in terms of $B$ and $`\rho`$ proves (1). For instance $`C_1\ge 36B^2/\gamma^2+1`$ suffices.

Use the [same caps and fallback](a-larger-signed-gap-from-three-crossing-sums-on-the-changed-array.md#moving-a-whole-question-through-the-changed-cells) on a malformed exterior or a failed table check, including the parameter tests. In addition cap all loops above by the indicated polynomials in the arity once $`m`$ has been checked against it. The processor stores exactly $n$ bits. If its work is unrestricted, these may be obtained by exhaustive search before any fresh measurement. That search is **not** included in the polynomial report bound. On the particular full-rank odd systems in the control below the processor instead uses elimination and a final clause check, with polynomial work on every input. Neither the estimate nor the probe accounting gives it the true word from a general uniquely satisfiable input.

## Verification

The [integer replay](../experiments/tilting_the_measured_root_after_a_short_separate_read.py) and [two normalization lemmas](../lean/TiltingTheReportedRootAtEveryLabel.lean) passed from the signed archive of `1ceedc871`. Lean 4.19 at trust zero with standard axioms checks the weighted recurrence implication and the stability of division under the common mass and numerator error. The product dimension application and the asymptotic transfer are handwritten.

On all 64 points of six bits there is one dependency through degree five, the sum of every point. Taking $`R=64`$, the two possible parities of the signed table have exactly the same mass and normalized first coefficient at $`j=4,16,31`$. They differ at $`j=32,33,64`$. The first difference in the normalized coefficient is approximately $`8.41\cdot10^{-33}`$ at $`j=32`$. The test compares rational values, so the equality decision does not depend on displaying enough digits.

For the [same shuffled control](a-larger-signed-gap-from-three-crossing-sums-on-the-changed-array.md#check-on-the-signed-clauses), there are only eight roots. Use degree two for the corresponding one-dependency case. The recovered linear rows have weights 17, 18 and 17. Split the 37 old positions by index modulo three. Use the three diagonal cells and the set of three crossings as the four packets on drawing three singleton sites. For the partial root contributions $`u,v,w`$, put
```math
          p(u+v)+p(u),\quad p(v+w)+p(v),\quad p(w+u)+p(w),\quad p(0)
```
on these packets before padding. They add to $`p(u+v+w)`$. The maximum probe count is 25. The reduced law uses eight fair bits for the quotient mask, seven for the initial polynomial, one trial accepting with probability $`(6-S)^8/2^{31}`$, a spare bit for a fresh constant on rejection, three bits for the even pads and six bits to select the triple with eight overflow slots. Use an independent uniform parity on overflow.

Across the 256 quotient masks the two total numerator weights over the 128 polynomials were 4,393,369,600 and 4,383,047,680 on 128 masks each. Averaging with the actual rejection law gives the same eight-by-eight matrix as using all 256 truth tables. On the diagonal the signed coefficient is $`-86817/8388608`$. Elsewhere it is zero. All 32 genuine inputs gave separation
```math
        \frac{134304545}{268435456}
         \quad\text{versus}\quad
        \frac{1073828641}{2147483648}
```
at the matched substitution. The full original pair was verified against the 5,118,749 signed clauses on 1,236,892 names. The construction and check of the remaining variants uses the same change table and the separately verified old clauses.

There are two ways to omit a random constant. The initial check inadvertently kept the fallback random. Fixing the constant only on proposed polynomials preserves the diagonal here, but creates a coefficient $`1575/4194304`$ at each of $`(2,5),(5,2)`$. Fixing it on rejection too makes the entire row of root zero vanish, leaving four genuine trials with no advantage. The replay now distinguishes these two changes. The finite gains do not estimate the unknown sufficient constant.

```sh
python3.13 -B experiments/tilting_the_measured_root_after_a_short_separate_read.py --signed
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/TiltingTheReportedRootAtEveryLabel.lean")
```
