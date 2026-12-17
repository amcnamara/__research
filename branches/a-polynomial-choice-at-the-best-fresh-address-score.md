# A polynomial choice at the best fresh address score

December 17, 2026. BIAS, family 947, r1875.

Use [the signed law](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at parameter one with a fixed good core, any proper unique old formula and a layout independent of the coefficients. Use the ordinary full affine chain implementation with the [public erasure and table](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). Let $`m=2^k`$ and $`\sigma=\sqrt k/m`$. For this calculation, hold the draw fixed and evaluate a cut at all $`P=2^{26k}`$ measured addresses, using the same unmeasured suffix and the true values of all common gates when applicable. On each address score agreement by one, separation by minus one, and any failure of the distinct-hit test $E$ by zero. The denominator stays $P$.

For a **pure parity** $R$ let $`B_R`$ be this fresh mean. Define the nonnegative reference
```math
                        \Lambda=\max_R(-B_R).
```
Full distinctness implies nonzero diagonal change, so a uniform mask has mean zero. The maximum is over all printed positions. No actual old evaluation is required to define it. With probability $`1-O(m^{-4})`$ the following hold.

* $`\Lambda=\Theta(\sigma)`$. One can choose a diagonal parity with negative mean within $`O(k^2 2^{-13k})`$ of this optimum.
* Even allowing an arbitrary correction on $h$ physical positions, and optimizing the readings of the early taps too, the best negative mean is at most $`\Lambda+O_h(\sigma/k)`$.

The first choice can be made by a uniform polynomial time algorithm on the signed print with no generating labels and no supplied solution. The guarantee is on the fresh mean. It is possible for the chosen parity to fail at the actual point. All probabilities concern the original generator. We do not presume that an algorithm can certify the uniformity estimates below.

## The array reduction

For a pure parity every common site cancels. In the underlying array coordinates the remaining sign has form
```math
                         f(v)f(v+\delta),
```
where $f$ is the parity sign on the upper triangle of $`vv^\top`$, $v$ is the initial latent value and $`\delta`$ is the toggle. Copies can be collected and the anchor signs cancel. On the distinct event the toggle has Hamming weight $`r=2k`$. For fixed toggle and an independent uniform latent value, Walsh orthogonality gives
```math
    \mathbb E_v f(v)f(v+\delta)=
                 \sum_A \widehat f(A)^2(-1)^{A\cdot\delta},
              \qquad \sum_A\widehat f(A)^2=1.
```
In particular the coefficients constitute a single probability distribution independent of the address. Maximizing a linear functional of this distribution requires only a diagonal mask $A$.

To apply this to the print, first fix the high lists. At each measured point replace the low labels and initial latent value by fresh uniforms, retaining the indicator $E$. The [low comparison](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#revealing-the-low-data) with equal weights and no correction makes this change at cost $`O(k^2 2^{-13k})`$ simultaneously for all $`2^{O(k^4)}`$ array parities except with probability $`\exp(-\Omega(k^4))`$. Indeed the even moment of order $`2k^4`$ uses fewer than the available $`2k^5`$ independent evaluations. The same error applies in returning to an actual diagonal representative, however it was chosen.

## Only a bounded total minority can optimize

Write $`M\in[512k,1024k)`$ for the number of groups, $`L=d/M`$ for their size, and $`w_i`$ for the smaller of the two counts of sites with either sign in group $i$. Record a majority sign per group. Let
```math
                             W=\sum_i w_i/L.
```
After the low comparison, the objective depends only on this profile and the high occupancy lists. If also averaging over an independent high list, its **negative** mean is at most $`o(\sigma)`$. Indeed the signed mean is the probability of distinct hits times the normalized Krawtchouk moment of even order $r$ on the full sign population. By the [central bound and orientation argument](charging-a-correction-against-the-same-printed-parity.md#comparing-the-ideal-contributions), the moment is nonnegative or of magnitude at most $`16^{-r}`$ for large $k$. This step does not say the empirical mean is nonnegative.

In the [high comparison, equations (5) through (8)](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#a-net-which-keeps-the-minority-counts), take no visible sites. For a bin $`W_0\le W\lt2W_0`$ the nonconstant step size is $`\max(1,\lfloor\theta W_0 L/M\rfloor)`$. Fix $`\theta`$ first, small enough for that proof and also satisfying
```math
                         4\theta e^{A_1}\le\kappa/2 .
```
This is permitted since the second-moment constants in (7) are independent of the small choice. The constant in the final application of Markov can now be large but fixed. When the step is one, $`W\lt4M/(\theta L)=O_\theta(1)`$ since $`M^2/d`$ is bounded. Otherwise the centered error at **every** such profile is at most
```math
 C_\theta\big(\sigma e^{-\kappa W_0/2}+k m^{-3/2}+m^{-3}\big).
```
In detail, each summand of order $u$ has variance contribution controlled in norm by $`C_\theta\sigma\exp(A_1u-\kappa W_0)`$. The scalar coefficient sum with an $`e^{A_1u}`$ multiplier costs at most $`\exp(4\theta e^{A_1} W_0)`$. The envelope and tail are unchanged from that proof. This retains half the exponential saving instead of absorbing it into a constant. Failure costs $`O(m^{-4})`$ including the union over bins and orientations.

The [calibrated group law](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights) already gives negative sign at least $`c_1\sigma`$ for an absolute positive $`c_1`$ on **each** distinct list on the public event, in expectation over its masks. The fraction of distinct lists is bounded below by a positive constant except with probability $`O(m^{-4})`$. To see this, for each fixed measured suffix average the indicator over the $`N=m^2`$ roots. Its mean is $`p_*=(d)_r/d^r`$ with positive lower limit. Even the sixth moment of the centered average is $`O(N^{-3})`$ by independence through six roots. Convexity gives the same bound after suffix averaging. Thus one diagonal parity has negative mean at least $`c_2\sigma`$ for a fixed positive $`c_2`$. This holds also after the low comparison with half that constant. For a sufficiently large **fixed** $`W_*`$, larger profiles cannot attain it by the preceding two estimates. The full high bound also gives $`\Lambda=O(\sigma)`$.

## Actual selection

Use only profiles with $`\sum_i w_i\le W_* L`$. There are at most
```math
                   2^M\binom{M+\lfloor W_* L\rfloor}{ M }
                             =2^{O(k)}
```
choices, by counting the signs and then weak compositions. Take any fixed integer for $`W_*`$ above the constant just obtained. This is one constant for all arities, with no advice depending on the input length. A code using just the calibrated law's rational lower bound and upper bounds on the moment constants can use any sufficiently large such integer. The proof gives polynomial order with no practical exponent claimed.

Recover the old positions by the long labeled chain components. Erase their clauses, project the linear displacements onto those names, and construct and verify the two signed representatives for every projection key, as in the cited table. The projection has codimension at most $`26k`$. The fresh early map has full row rank except at cost at most $`2^{26k-n}`$, where $`n=\lfloor m/k^3\rfloor`$. Uniform old words therefore give uniform measured points. They also give uniform table keys. Each entry's diagonal weight tests full distinctness exactly. Recover the [actual diagonal groups](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible) using the canonical proper pins on the erased positions. In each group use the first sites in physical order for the minority. Evaluate a mask by its actual signed table entries, count the indicator and select a maximizer of the negative mean. Uniformity of the low comparison justifies **any** representative of the needed profile. There is no search over the subsets inside a group.

Keep the public polynomial caps on the chain search, displacement basis, key enumeration, verification and group tests. Bound the last enumeration by the displayed count. Use a predetermined default on a failed check, exhausted cap, invalid format or small size. A uniform parity on the full arity on those calls uses just that many additional random bits. Failure of the underlying recovery or transfer tests is included above. Conditional on correct recovery the optimizing mask can be chosen from the erased data, independently of the original old polarities. On malformed prints there is no performance claim.

Finally let $B$ be the fresh pure mean of the linear part of an arbitrary corrected choice and let $A$ be its corrected mean. The [relative comparison](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines) gives
```math
       -A\le -B+(C_h/k)(|B|+\sigma).
```
If $`B\ge0`$ this is at most $`C_h\sigma/k`$ for large $k$. Otherwise use $`-B\le\Lambda=O(\sigma)`$. This proves the second claim with the same bound on failure. This use of the relative comparison requires keeping the absolute value term.

## Finite distinction

On the signed archive `e3b7ac883`, the [test of the two objectives](../experiments/stopping_a_dialogue_before_the_address_changes_its_hit_rate.py) uses a smaller legal chart. The 32 projected keys on 5,118,749 clauses yield a column rank of 21. A parity on sites $`236706,258033,348630`$ separates **all 32**. The best diagonal separates 28. Now hold the toggles and average each over all 256 initial values. The best diagonal still separates with probability $`7/8`$. The same number is an upper bound for all array masks by the convex identity. The script compares direct counts with that identity on 36 single positions and 128 more masks. This is a reason to require the long fresh suffix for the uniform comparison. The three-site choice has zero matched advantage. No conclusion about the classes follows.
