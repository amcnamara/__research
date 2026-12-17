# How deep the reader needs to be on the majority prints

December 17, 2026. BIAS, family 947, r1880.

**On a known layout the majority example stops giving an obstruction at the same leading depth at which the lower bound ends.** This is a check against direct reading of the real pair. Use $`c=1`$, $`m=2^k`$ and the [majority pins, all counter names and full random measurements](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#the-old-source-and-access-test). I use a fixed canonical ordering of names, clauses and gate slots with fixed signs of the copies. The only old data varying inside the counter program are the literal signs fixing its inputs. The rest of the generator may vary as in the paired experiment. Use a regular unary increment circuit with a binary counter. Every sum bit and carry is a Boolean function of the previous prefix weight and the new bit. The final comparison is a function of that weight after the last increment. These are the ordinary complete XOR and AND gates with proper padding.

Count depth on these varying signs, with the other data and the tape fixed, **as in the [lower bound](reading-the-signed-cut-with-many-affine-tests-near-unit-cost.md#a-test-on-the-actual-input)**. Each gate of the representation is a single diagonal determinant, a constant phase times a principal minor selected by binary affine functions. It is exactly Boolean in signs and costs one. Each determinant, its label count, the number of gates, their descriptions and the construction and evaluation times will all be polynomial in $`m`$. For the lower bound even unbounded width and matrices were allowed.

For every fixed positive $`\alpha\lt1/2`$, depth at most $`(1/2-\alpha) k/\log_2 k`$ fails on these genuine inputs by the cited argument. At depth
```math
                        (1/2+o(1))\,k/\log_2 k
```
there is a randomized reader with no correction whose chosen parity separates with probability $`1-\exp(-\Omega(k^2))`$ for **each** promised canonical print. It also has a constant signed difference on the matched experiment. This does not give a reader for arbitrary old formulas or arbitrary order. The lower-bound experiment permits this fixed layout. No pin values, genuine address, or correct counter outputs are supplied as preprocessing.

## Why a degree upper bound alone needs care

Grant [Alman and Williams, Theorem 1.2](https://people.csail.mit.edu/rrw/polys-hamming.pdf#page=9) on probabilistic polynomials of degree $`O(\sqrt{\ell\log(1/\eta)})`$ with pointwise error $`\eta`$ for every symmetric function on $`\ell`$ bits. Their expanded monomial bound alone does not pay for polynomial width and evaluation at our error. I use the binary version directly via nested samples and give the necessary gate construction for elementary symmetric polynomials. The near-unit gate restriction motivated this extra check against interpolation and arithmetic product depth. I make no priority claim for the counter or the arithmetic construction.

A parity of polynomially many products of at most $`k`$ affine forms per product fits one gate. For a product of $`a`$ bits, expand its real indicator as $`2^{-a}\prod(1-\chi_i)`$ with the signs of those bits. This sum has at most $`2^a`$ characters. Exponentiate $`i\pi`$ times the sum. Each character contributes a unit phase selected by one parity, up to a constant scalar. Multiplying by concatenation gives the sign of the parity of all the products. These diagonal entries can be described by dyadic angles in units of $`\pi`$. One evaluates the Boolean rule directly, with no numerical phase precision assumption. A truth table on $`O(k)`$ bits also fits one gate, by using products for the accepting assignments with a constant multiple of $`k`$ factors. All constants here are independent of input length.

## Computing the low coefficients with polynomial width

For $`n\le2^k`$ bits $`x_i`$, compute all coefficients through $`d\ge1`$ of
```math
                    \prod_{i=1}^n(1+x_i u)
```
over the binary field. The inputs can themselves be affine. Put
```math
 B=\left\lfloor\frac{k}{(\log_2 k)^4}\right\rfloor,\quad
 H=\lceil(\log_2 k)^2\rceil,\quad L=2^H .
```
Take $`k`$ large so $`B\ge2`$. The depth will be at most
```math
             \lfloor\log_B d\rfloor+1+
                   \lceil(\log_2 n)/H\rceil+O(1).                  \qquad (1)
```
Pad to a power of two with zero bits. In one recursive call on a dyadic interval with target $`d`$, set $`q=\lfloor d/B\rfloor`$. For each subset of at most $`d`$ chosen positions, label the root heavy just when it has more than $`q`$ chosen positions. Expand a heavy node into its two children and apply the same test with this **unchanged** $`q`$, stopping at height $`H`$ down from the root or at a singleton. All unexpanded light intervals are leaves. There are at most $`B`$ heavy nodes at each level since they are disjoint and each costs at least $`q+1`$. Thus the labelled ordered trees to consider have $`O(1+BH)`$ nodes. The intervals follow from the shape, with no index guesses.

Enumerate all such shapes with heavy internal nodes and the possible leaf flags. For a light leaf use the interval generator through $`q`$, for a terminal heavy leaf the generator through $`d`$ minus the generator through $`q`$. When both children of a heavy internal node are light, their product incorrectly allows a joint load of at most $`q`$. Subtract the generator of the **parent** through $`q`$ in that case. This is exact, since both children are necessarily light for that load. In all other internal nodes a heavy child certifies the parent. These subtractions involve disjoint pairs of leaves. Hence the expansion for a shape is a sum of at most $`2^{O(1+BH)}`$ products of $`O(1+BH)`$ child answers. The all-light root is included. Discard coefficients above $`d`$ after summing. Every desired subset then has exactly one valid shape. This is a formal coefficient identity before evaluating any bits.

The child answers used in a product are on disjoint intervals. The product in $`u`$ has degree at most the padded length. Evaluate at sufficiently many points of an extension field of binary dimension $`k+2`$ and interpolate linearly. An irreducible polynomial can even be found by exhaustive monic trial and divisibility in this budget. For each evaluation, each factor has $`k+2`$ coordinates linear in the previously computed binary coefficients. A coordinate of the product expands into a sum of at most
```math
                        (k+2)^{O(1+BH)}
```
products of those linear forms by multilinearity of extension multiplication. Interpolation and summing the shapes add only polynomial factors. Since $`BH\log k=O(k)`$, the whole operation for each output coefficient is **one gate** by the preceding construction. The number of ordered tree shapes with flags is only exponential in their node bound, by a traversal encoding. This includes the cost of generating them by bounded-length binary strings and checking the flags. The expansion for a terminal heavy leaf may also be implemented by a linear difference inside the same gate.

A recursive edge either divides $`d`$ by $`B`$ rounding down, or it keeps $`d`$ and drops $`H`$ levels of the dyadic tree, stopping sooner at a singleton. At $`d=0`$ use the constant one. This proves (1), with rounding of the padded length included in the absolute constant. Reuse answers indexed by interval and target. There are at most polynomially many. In particular there is no enumeration of all input subsets and no $`n^B`$ choice of boundaries.

## Reading all prefix weights

Here $`\ell=\Theta(m/k^6)`$ and there are $`k^2`$ counters. Choose a power of two $`Q`$ between $`4k\sqrt\ell`$ and $`8k\sqrt\ell`$. For each prefix of length at most $`\ell`$ take the live set to be that prefix. At each of $`k+1`$ stages retain each live **position** independently with probability one half. All sets are known from the tape. For the old and new weights $`w_j,w_{j+1}`$ the difference
```math
                          u_j=w_j-2w_{j+1}
```
is the weight after complementing the retained inputs within the old set, minus the number of retained positions. Conditional on the past and the fixed pinning, it is also a sum of $`w_j`$ independent fair signs. The chance that any difference misses $`[-Q/2,Q/2)`$ is $`\exp(-\Omega(k^2))`$ by the exponential tail bound and a union bound over all stages and all prefixes.

Compute every such complemented weight modulo $`Q`$ in parallel by (1) through degree $`Q-1`$. The coefficient at $`2^i`$ is digit $`i`$ of the weight, by expanding $`(1+u)^w`$ in the binary field. Take the indicated differences modulo $`Q`$ and use their centered lifts. These operations on $`O(k)`$ bits take constant additional depth. On the joint good event the exact original prefix weight is recovered from
```math
                 w_0\equiv\sum_{j=0}^{k}2^j u_j\pmod{2^{k+1}}.
```
There is no test that the last sample is empty.

Here are explicit costs for this last sum. Use signed digits in two's complement modulo $`2^{k+1}`$. Compute the population of each column by one truth-table gate per bit. There are $`k+1`$ summands. Group columns into intervals of length at most $`\lceil\sqrt{k}\rceil`$. The relation between the incoming carry, outgoing carry and each output bit of an interval depends on $`O(\sqrt k\log k)`$ input bits. Each carry is at most $`k+1`$. Enumerate the $`(k+2)^{O(\sqrt k)}`$ whole carry sequences starting at zero. Their consistency checks and selected outputs can be summed by parity because exactly one sequence survives. This takes only constant further depth. Each required carry and sum of the original counter, including the final majority computation, is now read by its short truth table. This handles **all** names occurring under the random measurements, including the intermediate ones.

## The actual physical cut

Read a canonical numbering with a public gate order. For example keep complete gate blocks in evaluation order with coefficient choices distinguished by the local clauses for a copy and an XOR or a constant bit. The fixed padding and copy sites can be indexed in the numbering. This is one schedule in the signed family. Fetch pins from their clauses. At the correct zero guard the markers are zero. The old affine rows now give the $`b=2k`$ root bits by XORs of recovered old readings. The choices of coefficients, indexed diagonal positions and all data of the late computation are recoverable in polynomial time on this schedule, independently of $`Y`$. In particular a table on root values can be prepared directly by forward evaluation of the prescribed gates at each root with zero free suffix, taking both array readings. That part of the print has no direct second use for old measurements. Its size and $`2^b`$ are polynomial in $`m`$. This procedure requires only the fixed ordering convention and the public clauses. Bound every loop by the prescribed sizes and return a fixed cut on parse failure. On unknown order no success guarantee is made.

By the [high-label construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator), XOR of the diagonal changes within each high group gives
```math
                         J_z=\sum_{i=1}^{2k} e_{H_i(z)}
```
independently of the suffix. Choose the first nonzero coordinate of this vector at the reconstructed root and use the entire corresponding diagonal group as the mask. Use a fixed group on a zero vector. Complementing a physical position has no effect on the test. This is another table on $`2k`$ bits at fixed exterior. On a promised print $`J_z`$ is nonzero. Thus the parity separates except possibly on the thinning error. Substituting $`d=Q-1`$ and $`n\le\ell`$ into (1) gives the asserted depth including all subsequent steps. All thinnings use independent fair bits in polynomial quantity. The construction works for sufficiently large sizes, with fixed fallback at smaller ones.

For the score check use the original random law, without rejection on the high tests or the true hit pattern. Put $`r=2k`$ and $`p_*=(d_0)_r/d_0^r`$, with $`d_0`$ the full index alphabet size and $`M`$ the high alphabet size. Here $`p_*=\Omega(1)`$ and $`r/M\le1/256`$. A zero $`J_z`$ at a given genuine root costs at most $`(r/M)^{r/2}`$ by pairing the hits. Genuine separation with the distinctness eligibility factor therefore has expectation at least $`p_*-o(1)`$.

The substituted root is independently uniform, colliding with the true one with probability $`2^{-b}`$. At two distinct roots, the high labels are independent, by evaluating the random affine rows on two distinct odd-power vectors. The chosen group at a correct reconstruction depends only on the high list at the genuine root. On the substituted trial a necessary condition for separation is that this group appears. Conditional on a distinct full list the expected number of occurrences of a fixed group is $`r/M`$, by symmetry of the uniform full indices at the proposed address. The low choices are independent of the high list at the genuine root. Thus substituted eligible separation has expectation at most $`p_*r/M+o(1)`$, allowing for thinning errors and the root collision. Both eligibility indicators have expectation $`p_*`$. Genuine minus substituted **sign** is at most
```math
                         -2p_*(1-r/M)+o(1).
```
The lower bound at smaller depth and this opposite sign test use the same input distribution.

## Finite check

[Reconstructing the high group](../experiments/reconstructing_the_high_group_from_balanced_residues.py) checked the subset recurrence symbolically at every degree through the length on lengths two, four and eight. It counted $`7998`$ resulting coefficients summed over the settings, with both terminal heavy leaves and false expansions removed. This checks the formal product step directly, without implementing the asymptotic interpolation circuit.

The same file uses [the reduced signed majority test](../experiments/measuring_a_majority_twice_on_the_signed_address.py) with circuit seed $`400`$ and layout seed $`847`$. The reader sees the public slot locations of a fixed signed template. The three old signs and the varying coefficient are read back from the supplied signed clauses. My first slot lookup expected the pinned literal first and stopped on a padded clause. The corrected lookup locates it by name. The reader has no access to the true address or endpoint words. The verifier constructs both words and checks all $`4614869`$ clauses in each of the $`16`$ prints. With modulus eight all $`64`$ thinning tapes worked on each print. The selected group was zero on $`640`$ trials and two on $`384`$. Genuine separation was $`1024/1024`$, matched separation was $`9/16`$ over all $`32`$ addresses per trial, and the signed difference was $`-7/8`$. Modulus two incurred $`224`$ incorrect recoveries on the $`512`$ separate three-pin trials. This checks a finite mechanism. The small print has only three varying pins and its majority is a direct gate. The calculation for growing counters and depth is written.

```sh
python3 -B experiments/reconstructing_the_high_group_from_balanced_residues.py
```

On a general promised input even one required old parity need not be accessible by these counts. The result rules out extending the depth obstruction on this control alone. It supplies no universal sampler or unrestricted lower bound.
