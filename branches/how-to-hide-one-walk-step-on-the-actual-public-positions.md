# How to hide one walk step on the actual public positions

December 16, 2026. Family 947, BIAS. We need to choose a corrected parity **from** the [proper input](two-public-words-with-a-local-correction-to-the-cut.md). The number of addresses in the correction can be any fixed constant. A third address already breaks the synthetic sign argument for the [two-position walk](how-much-of-the-public-diagonal-must-one-xor-read.md). The replacement below allows the same printed layout for all constants. Its role in the full search implication is the preservation of a conditional distribution in the presence of intermediate gates.

## A third raw address

On the earlier two-share layout at side eight, let $H$ consist of the first four vertices, and let $S$ consist of the first three. Read the two high bits $`a,b`$ of the shares of the **first** index. The following bit uses only three raw positions beyond its parity.
```math
                \sum_{i\in H} t_i+(1+a+b)t_3 .
```
It uses parity on $S$ if the first hit is in $H$ and parity on $H$ otherwise. Over independent uniform steps at any fixed positive even length $`\ell`$, the first decision contributes $`1/2-2(3/8)=-1/4`$ to the sign on the first branch, counting that branch's mass. Each further step gives factor $`1/4`$. The second branch has zero mean. Thus the unconditional sign is $`-4^{-\ell}`$. At length two this gives 34 separations in 64 settings, all 34 still present on the 56 with a real difference.

The [physical control](../experiments/a_third_raw_bit_and_the_leftover_diagonal_positions.py) uses the canonical variable order, with clauses and literals shuffled. The high bit of a share appears with its intended sign in the three-literal AND row completing the test for equality to zero. The skeleton with the same field, degrees and all coefficients zero identifies the slots. The sampler receives no witness. It scored this exact count on proper inputs with 9,052 names and 41,902 clauses. This is an average shortcut. The 22 failures include live two-word inputs.

At side divisible by eight, replace $S$ by the first three eighths. One varying XOR using the other eighth gives the same sign with the two common readings. Thus one cannot import the old small sign estimate after simply multiplying the budget by the number of positions.

## One unseen row

Use [Ishai, Sahai and Wagner, Theorem 1, stateless circuit and its simulation](https://web.cs.ucla.edu/~sahai/work/circ-rerevised.pdf). Their input encoder and output decoder are protected from the probes in that theorem. Here **every decoder prefix and every bit used to supply randomness is printed**, including the arithmetic of polynomial evaluation. Also, the chooser sees all the coefficients before selecting which positions to use. We need a more specific invariance. We use their shared AND and verify the required invariance directly.

Use side $d$ a power of two at least four. Put $`s=\log_2 d`$, $`p=s+1`$, $`r=2p+1`$. One walk index consists of $s$ bits, each the XOR of $r$ shares. Give every share bit its own independent polynomial evaluated at the address. Read one output bit. The index itself is **never decoded**. In parallel, test it for equality to each possible vertex, starting from the shares, complementing just the first share when a bit must be zero. Compute each conjunction by a chain of shared ANDs.

For input shares $`x,y`$ at one AND take a fresh bit $`P_{ij}`$ for each $`i\lt j`$ from its own independent polynomial. Write
```math
 \begin{aligned}
       g_{ii}&=x_i y_i,\\[0pt]
       g_{ij}&=P_{ij} && (i\lt j),\\[0pt]
       g_{ji}&=P_{ij}+x_i y_j+x_j y_i && (i\lt j),\\[0pt]
       c_i&=\sum_j g_{ij}.
 \end{aligned}
```
All operations are binary. Summing the output shares gives the AND of the input parities. At the last AND of an equality test only, XOR all shares into the desired equality indicator. AND it with the step enable, accumulate flips only at that vertex, then use the same common array gates and the same constraints as [before](how-much-of-the-public-diagonal-must-one-xor-read.md#the-hard-inputs-for-the-reverse-implication). The [implementation](../experiments/one_public_walk_for_all_constant_correction_sizes.py) uses $`rs+d(s-1){r\choose2}`$ random bits per step.

Give a position in a share polynomial one row index, and a position in a pad polynomial or in a directed cross product at most its two incident indices. A running sum for $`c_i`$ has just row $i$. Give each output decoder prefix the corresponding **vertex**, and each subsequent local gate its usual set of at most four vertices. Copies inherit the marks of the copied value. The length circuit uses a separate selector. Each vertex bit of the first latent vector uses its own polynomial. The early address construction now uses $`p+1`$ independent affine answers per bit, in separate chains.

Suppose a correction uses at most $`h\le p`$ positions. For a fixed selection let $U$ be the set of marked vertices. There is a row $j$ outside all marked row indices since at most $`2h`$ have been marked. Freeze the full polynomial coefficients for every observed random-bit computation, every observed vertex of the first latent vector and the selector if any of its own gates is observed. At a single address consider the remaining fresh random bits.

**Claim.** Given the length and the pattern of which indices hit $U$ and their values there, observing the selected common gates leaves every missed index independent uniform off $U$. The unobserved vertex bits of the first vector are independent of these observations.

Indeed the unfrozen shares in row $j$ alone still make the indices independent uniform. To transport a full list of indices to any other list with the same indicated hits, change only these input shares. At each AND use the new inputs $`X,Y`$, differing only at row $j$. For each $`i\gt j`$ add
```math
                 X_jY_i+X_iY_j+x_jy_i+x_iy_j
```
to $`P_{ji}`$. Leave other pads unchanged. This keeps every term in every row other than $j$ unchanged, including each successive partial row sum. Intermediate cross terms that could change have $j$ in their incident indices. No frozen pad is changed. The same operation in the reverse direction restores all bits by induction down the chain. The result is a bijection preserving the uniform conditional mass. At a vertex in $U$ the equality result itself is unchanged at each step. Since the other output shares agree, the last remaining share must agree too. Hence all partial sums in the inspected output decoders agree. This proves the claim, including hits in steps that are ultimately disabled.

### Coefficients and averages

This bijection is used **only in the single-address probability calculation**. We do not change a coefficient in the input to the chooser and claim that the answer stays put. Fix the early rows, any particular allowed cut description, and the frozen coefficients above. Its sign at each address depends on unfrozen polynomials only through final values there. Across up to $K$ addresses those values are independent. The first [bounded moment comparison](how-much-of-the-public-diagonal-must-one-xor-read.md#paying-for-selection-and-transferring-the-gap) therefore applies conditional on the freezing. For the second comparison we need a bound independent of observed polynomial intermediates.

In detail let $u$ be the first latent string restricted to $U$. The two outside strings are uniform and its translate by the missed flips. Conditional on the selected common observations, length, hits and hit values, the claim keeps this law intact. Let $J$ include the outside vertices touched by **all** varying inputs to the correction. With at least one common input and per-input support $b$ this gives $`|J|\le(h-1)b`$. An original cell uses at most two vertices. At a fixed outside frequency off $J$, summing squared Fourier coefficients over frequencies on $J$ gives an energy $`A_P(u)`$ unchanged by any sign multiplier on those variables. The [same hit estimates](how-much-of-the-public-diagonal-must-one-xor-read.md#the-synthetic-sign-bound-with-both-observed-wires) apply. Without an active hit both sign functions are identical. With one or more hits the cross estimate uses only the two energies. After averaging over the hits, these lower bounds use only $u$ and the length. If the selector was frozen keep that length in the second comparison and average it along with $u$. The second bounded moment argument uses only final letters again. This applies as well if the only common readings are in a selector or share polynomial. With no common readings the usual even-walk positivity suffices.

There are polynomially many choices of the fixed number of observed raw positions. We take the simultaneous bound over these and all parity pullbacks as before. The unused early row per address bit supports the same one-row search transfer. The polynomial cost of guessing early values does depend on the fixed $h$. There is no guarantee of a polynomial search clock for growing $h$ here.

## Integer support at the half boundary

Here take $d$ to be the large side, with the original hidden walk parameters of the [support analysis](how-much-of-the-public-diagonal-must-one-xor-read.md#statement-and-cost). For fixed $`h\ge2`$ and $`b=\lfloor\alpha d\rfloor`$ the same power comparison holds with
```math
                         \beta=2(h-1)\alpha.
```
Use $`G=1`$ whenever $`\beta\ge1`$. The implication for an improvement by a fixed power follows from the preceding claim since $`|U|\le4h`$. Every constant multiplying the hit probability can depend on $h$. Above the boundary the analogue of the length-two hit bound is $`8h/d`$.

Below the boundary use the earlier coupled sets with maximum removed count $`(h-1)b`$. This still exceeds the removal mean by a linear amount. Split each permitted removed set into at most $`h-1`$ disjoint pieces of at most $b$ vertices and print a separate XOR for each required piece. Deduplicate the pieces and mark the order with singleton aliases as in the [shorter construction](how-much-of-the-public-diagonal-must-one-xor-read.md#a-polynomial-menu-of-actual-gates). Multiplying the XOR of their terminals by the single common change literal uses at most $h$ physical positions. The same distribution and proof work with these positions.

At and above half, even at equality the floor can cost a few sites. Set
```math
                   u=\max(0,d-2(h-1)b),\qquad n=d-u .
```
Here $`0\le u\le2(h-2)`$ and $n$ is even. Leave out a uniform $u$-set and use the earlier matching rule on the rest, adding an independent fair parity on the omitted sites. For even $n$ use the round-robin factorization on the residues modulo $`n-1`$ and one extra point. Pair the extra point with the round index $a$, and pair the remaining residues at opposite distances from $a$. Each edge occurs once. The same bias bound holds by uniform partnership. Use the same small-bias seeds, splitting each sampled terminal across at most $`h-1`$ observed pieces. The count of omitted sets is polynomial for fixed $h$. Use a single padded draw over the menu including the omitted set, orientation, round and live index, with a fair full parity on unused slots. The signs on omitted sites can be sampled separately.

The omitted parity makes the excess zero whenever the omitted set meets the changes. Otherwise the conditional gain, averaging over the other choices and counting global padding, is at least $`1/(8n)`$. For $`s\le5d/8`$ changes and sufficiently large $d$ the chance of avoiding them is at least $`8^{-u}`$, by exposing the $u$ choices in order. Independently substitute one uniform raw diagonal site as the entire cut with probability $`8^{-u}/(16d)`$. On this sparse range it costs at most half that probability, leaving a positive constant times $`1/d`$. On the other range its excess is at least $`1/8`$, while the main rule still has nonnegative excess. Thus even the exact floor at the boundary gives the desired power. This reasoning does not require reading any hidden share.

## Verification

* The [shared circuit](../experiments/one_public_walk_for_all_constant_correction_sizes.py) passed 4,608 local pad changes and 126 translated full circuits on 43,706 names and 187,526 clauses. It checked all changed positions against the unseen row or a changed decoded vertex, both full candidates, recovery of the original pad bits, and every directed row prefix in the local check. Translated controls realize the bit changes by editing constant coefficients at a fixed address. They check the local transport, not indistinguishability of the literal streams.
* The [raw reader](../experiments/a_third_raw_bit_and_the_leftover_diagonal_positions.py) at eight vertices with four observations needs just three singleton terms and a common change bit, so uses no new parity position. It recovered the diagonal and signed literals from scrambled clauses and names. It omitted two vertices, used 6,720 choices padded to 8,192, and took the single-site alternative with probability $`1/16`$ for this finite test. The main rule alone has zero excess on changes of sizes seven and eight. The combined rule had minimum excess $`3/128`$ across 255 nonempty change sets. On the actual pair with mask 24 the excess was $`1319/16384`$. All 26,880 unpadded choices including omitted signs were checked on that pair. This finite constant is not the asymptotic guarantee.
* [LeavingOneUnseenShareForThePublicWalk](../lean/LeavingOneUnseenShareForThePublicWalk.lean) proves the AND sum identity, inverse mask update, invariance of the other directed terms and equality of the last decoded share. Its formulas use subtraction to work over any commutative ring and specialize to the binary identities here. The compiler, joint simulation, uniformity and search claims remain handwritten.

A clean archive at `6bea198b0` passed the following checks. The field-size-independent duration circuit added there is used in the [address-rank comparison](getting-square-root-advantage-from-unsatisfied-dummy-prefixes.md). Lean 4.19 checked `conserved`, `rollback`, `unchanged` and `last` at trust zero with at most `propext`, `Classical.choice` and `Quot.sound`.

```sh
python3 -B experiments/one_public_walk_for_all_constant_correction_sizes.py
python3 -B experiments/a_third_raw_bit_and_the_leftover_diagonal_positions.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/LeavingOneUnseenShareForThePublicWalk.lean
```

I grant the private AND and its internal simulation to Ishai, Sahai and Wagner. The issue here is applying it when the formula reveals every decoder, all the coefficients and the arithmetic before selection. I leave priority open. Success on the augmented family does not give the original cut on arbitrary inputs.
