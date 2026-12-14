# Controlled rotations across mounted copy cycles

A connected sweep can give constant terminal success even when almost no uniform input lies within a small Hamming ball of a solution. For ten source variables it gives $1/4$ on a unique witness, compared with $1/512$ for the same ordered classical corrections. Direct parity propagation solves that family deterministically.

There is a broader classical comparison. In one ordered pass, an arbitrary two-dimensional rotation can depend on **all** earlier outputs and **all** later input bits. With clean work and a computationally tractable input an ordinary randomized algorithm can list all heavy source words. This includes noncommuting rotations and does not require low circuit treewidth. The key is to sample a row of the prefix operation backwards. The list suffices for the isolated-witness application, even without a fast sampler for a diffuse full output.

## The register and the physical controls

Use the public formula and [the same writer, routing and clocks](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#the-public-input-and-three-different-registers) as at `cdeaf0e3`. This access is stronger than just an unlabelled station permutation. Normalize the input and index the occurring variables by the public order. For $n$ source bits write $E(x)$ for the deterministic prefix lift to the stations, including the chosen private link pairs. For a legal board on $M$ triples there are $`2^{6M}`$ station representations. Use one. Fill the four physical names per station by the same fixed rule after the last move. At the endpoint verify all printed clauses and the original source assignment.

A move on source coordinate $i$ acts on the span of canonical lifts. Realize it reversibly as follows.

1. Extract $x$ to zero work bits from the positive data anchors. XOR the recomputed $E(x)$ into the station register, clearing it on the span in use. The inverse computation clears scratch. Initially one can prepare $E(x)$ with no history tag by the reverse procedure.
2. Evaluate the controls from $`x_{-i}`$. In particular, one can compute the discrepant junctions of the two counterfactual lifts at coordinate zero and one. The actual terminal prefix pin occurs in three rotations. One rotation suffices. Compute the unitary description, apply it to $`x_i`$ and clear the description and controls using the unchanged other bits.
3. Recompute the new canonical stations and reset the source work bits from their anchors. All computational paths reaching the same new word now agree on every work bit. Leaving the old candidate in a separate register would instead remove interference between different inputs.

This gives a physical circuit on the used subspace by composition of reversible gates on the full register. A full scan for each move needs polynomial time including the writer, tape routing, controls and their inverses. There is no claim of a single local Hamiltonian term implementing this move. For the [common padded clock](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#preparation-clock-and-costs) multiply the terminal probabilities below by $1/T$ or $1/2$, according to the two time laws. Without an early read at all the factor is one. Repeated trials cost the full preparation and verification per trial. A time change alone multiplies the unswept success by the same factor.

## Connected example

Let $`n=2m`$ with $m$ odd and at least three. Use indices from zero. On every even-odd pair $a,b$ impose $`x_a\oplus x_b=h_{ab}`$ by the clauses

```math
 (x_a\lor [x_b=h_{ab}])\land(\neg x_a\lor [x_b=1-h_{ab}]).
```

Take $`h_{ab}=1\oplus [3\mid a]\oplus [3\mid b]`$. The two complementary solutions have coordinates $`[3\mid i]\oplus(i\bmod 2)`$ and its complement. Duplicate a positive pin on bit zero to retain one solution. Duplicate a tautology there to keep both. For the negative control keep the pin and reverse the edge at indices zero and one. A four-cycle is inconsistent.

Let $`r_i(x)`$ be the parity of the failed clause pins among clauses containing $i$, counting an incident clause once. Each edge contributes its XOR discrepancy, and both duplicate pairs cancel. Toggling bit $i$ toggles $`r_i`$. With $`D_i(x)=(-1)^{r_i(x)}`$ diagonal and $`X_i`$ the bit flip, take

```math
                    U_i=(I-X_iD_i)/\sqrt{2}.
```

The off-diagonal generator is real skew-symmetric and squares to $-I$. Its sign at target value zero specifies the whole rotation, so its control can be cleared. Start with uniform amplitudes and sweep in increasing order. The generators commute because flipping either adjacent variable changes the other's sign and nonadjacent ones do neither. In fact this is a Clifford example, covered by [Aaronson and Gottesman's stabilizer simulation](https://arxiv.org/pdf/quant-ph/0406196). The [commuting clause-sign comparison](source-clause-interference.md) already warns that a coherent gain may coexist with cheap classical sampling. Here there is a direct sampler.

For final $y$ and old $`x=y\oplus d`$ there is exactly one path. At a flip the local sign is $`(-1)^{1+r_i}`$. The old target is opposite $`y_i`$, so that one cancels. Future opposite-shore differences still enter. The total contribution including input amplitude is

```math
  2^{-n}(-1)^{d\cdot r(y)+(\bigoplus_{i\ {\rm even}}d_i)(\bigoplus_{i\ {\rm odd}}d_i)}.
```

Summing over $d$ cancels unless $r(y)$ is constant separately on each shore. Then the four parity classes give amplitude of magnitude $1/2$. These conditions are affine and the norm forces exactly four qualifying outputs. Elimination and uniform sampling on that affine set reproduce the entire law. Still cheaper for decision, propagate either first-bit value along a spanning tree and check every clause. This is linear indexed work in the formula. Every solution qualifies.

With $A$ solutions the clean terminal success is $A/4$. Each measured target has squared transition amplitude $`2^{-n}`$ from **each** source input. Thus time alone, full dephasing before the sweep, dephasing each step, or retaining the old input label gives $`A/2^n`$ at the endpoint. For a fixed solution $y$, the classical rule $`x_i\gets x_i\oplus r_i(x)`$ reaches it precisely when every sum of later opposite-shore differences vanishes. Starting at the penultimate index forces the last difference zero, then the next-to-last, down through index one. The initial bit at index zero is unrestricted. The classical success is $`2A/2^n`$. The fixed-radius list of the [previous support test](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#a-classical-comparison-for-a-whole-sequence-of-supported-moves) misses most inputs, and even the bitwise complement has a nonzero amplitude into a solution. Listing two global parity candidates already solves this example.

## Reversing the row of an ordered pass

Take any public uniform family of one-pass operations, with a specified order on the $n$ bits. The unitary of step $j$ acts on just the current bit, conditioned on every other source bit if desired. Its entries are efficiently computable from that context. Later steps never change the earlier output bits. The initial amplitude array $a$ is computationally tractable in the sense of [Van den Nest](https://arxiv.org/pdf/0911.1624#page=11), with efficient sampling from $`|a|^2`$ and point evaluation of $a$. We assume uniform polynomial bounds on all inputs. For a quantum proposal the initial preparation and controlled rotations must also be implemented and paid for.

For a proposed output prefix $z$ of length $k$ write the old word as $`(x,s)`$ with $x$ of length $k$. Using indices from one in this calculation, put

```math
 R_s(x)=\prod_{j=1}^k
   \left[U_j(z_{\lt j},x_{\gt j},s)\right]_{z_j,x_j},
 \qquad
 P(z)=\sum_s\left|\sum_x R_s(x)a(x,s)\right|^2 .
```

The product follows from the unique path between the old and new prefix with unchanged suffix. Subsequent operations are unitary inside each output-prefix sector and preserve its mass. To sample $x$ at fixed $s$ from $`|R_s|^2`$, proceed backwards from $k$ to one. The two possible old bits have probabilities given by the squared entries of row $`z_j`$. Every control is known because the later old bits have already been drawn. Row normalization proves both normalization and the sample law. This works for unequal magnitudes, zeros, arbitrary complex signs and noncommuting gates.

Draw $`(x,s)`$ from $`|a|^2`$, then $u$ backwards at this $s$. Put

```math
 A=a(x,s)\overline{R_s(u)},\qquad B=a(u,s)\overline{R_s(x)},\qquad
 H=\frac{2\Re(A\overline B)}{|A|^2+|B|^2}
```

with zero at zero denominator. The proposal has mass $`|A|^2`$. The involution swapping $x,u$ exchanges $A,B$ and preserves $H$. Thus

```math
 \mathbb E H=\sum_{s,x,u}\frac{|A|^2+|B|^2}{2}H
 =\sum_{s,x,u}\Re(A\overline B)=P(z),\qquad |H|\le1 .
```

This is an instance of computationally tractable overlap estimation. In [Van den Nest, Lemma 3](https://arxiv.org/pdf/0911.1624#page=11), use the arrays $A,B$ as normalized states. The additional step here is the efficient conditional reverse sample making them tractable in the presence of source-dependent controls. It dispenses with any need to sample the input **given** its suffix. The [earlier Fourier comparison](retaining-fourier-residuals-on-signed-blocks.md) and [product-transform listing](listing-witnesses-after-two-formula-derived-sat-phase-tables.md) are antecedents. [Markov and Shi, Theorem 4.6](https://arxiv.org/pdf/quant-ph/0511069#page=12) independently give deterministic simulation at polynomial size and logarithmic circuit treewidth. The complete bipartite source incidence alone does not prove a circuit lower bound. No circuit-width premise enters the reverse draw.

**Precision.** For desired additive error $`\eta`$ in a prefix, let $`\tau=\eta/100`$ with $`0\lt\eta\lt1`$. Request point amplitudes and entries to any specified additive precision in time polynomial in the input length and requested bit count. With at most $`2^{2n}`$ triples, total proposal mass at denominator below $`w=\tau 2^{-2n}`$ is at most $`\tau`$. Evaluate numerator and denominator to $`\tau w`$ absolute error. This needs only $`O(n+\log(n/\eta))`$ fractional bits at each multiplication with sufficient constant guard bits, since all true factors have magnitude at most one and the products have length at most $n+1$. Set the score to zero if estimated denominator is below $w/2$, otherwise divide to error $`\tau`$ and clip to the unit interval with signs retained. Above the true threshold division contributes at most $`2\tau/(1-\tau)+\tau`$ error. Below it even error two costs at most $`2\tau`$ in the mean. Sample the initial diagonal to total variation $`\tau`$ and each backward coin within $`\tau/n`$, costing at most another $`4\tau`$ in the mean by sequential coupling. All sampling subroutines have worst-case polynomial caps. The mean bias is below $`\eta/2`$. Fresh bounded trials numbering $`O(\eta^{-2}\log(2/\delta))`$ suffice by Hoeffding for remaining error $`\eta/2`$ with failure probability at most $`\delta`$. The empty input can be checked directly. In the quantum implementation a sum of operator norm errors at most $`\epsilon`$ changes any measured event by at most $`\epsilon`$ for pure preparations with unitary dilations, by telescoping. Deduct this from any claimed success. The connected example uses exact signed Hadamard gates.

## What the list proves

Grant the listing and isolation argument at [956d99050](listing-witnesses-after-two-formula-derived-sat-phase-tables.md), including [Schwarz and Van den Nest, Theorems 5 and 10](https://arxiv.org/pdf/1310.6749). At threshold $`\rho`$ estimate prospective child masses to $`\rho/4`$ and retain estimates at least $`3\rho/4`$. Cap each level at $`\lfloor2/\rho\rfloor`$, aborting on overflow. On correct estimates each retained child has true mass at least $`\rho/2`$ and all prefixes of a heavy word survive. A union bound with fresh coins over at most $`1+4n/\rho`$ estimates makes the list reliable to any prescribed failure probability. The cap prices all NO and many-solution calls even on estimation failures. Verify the returned words.

Suppose such a constructor has inverse-polynomial success on **every** unique formula, with a known uniform lower bound. The measured word is the normalized final source register. There is one measured preimage per source solution in this experiment. The exponentially many other station and private words do not contribute. A later unitary on an unread suffix would also preserve the corresponding source-prefix law if all source bits were finalized first. An arbitrary many-to-one decoding would require its own estimate.

Apply [Valiant and Vazirani isolation](https://doi.org/10.1016/0304-3975(86)90135-0) to the formula. Encode parity gates with deterministic auxiliary values and preserve occurring variables. Construct fresh normalized controls and lifts for each new formula, set an inverse-polynomial threshold below the guaranteed mass after all errors and list as above. On an isolated trial the sole solution is returned with high probability. Check its original restriction as well. Repeat a polynomial number of independent trials against the inverse-polynomial isolation probability. Verification prevents false positives. Thus this premise alone would give SAT in RP. The external premise $`\mathrm P=\mathrm{BQP}`$ would then imply $`\mathrm P=\mathrm{NP}`$. The required SAT constructor is unknown. Nothing here estimates all arbitrary events or recovers a solution from exponential dispersion.

## Replay

The first connected calculation took 93 seconds from claim. At `62715950a` run `python3 -B experiments/controlled_sweeps_across_mounted_copy_cycles.py` to check the recorded hashes and the exact probabilities. For the byte test use the [previous clean-build commands](moving-between-witnesses-at-a-violated-junction-on-the-physical-clock.md#reproducing-the-comparison) with the [connected exporter](../experiments/EmitConnectedRingSweep.lean) and [connected checker](../experiments/controlled_sweeps_across_mounted_copy_cycles.py). The packet concatenation equals `SingleRailSAT.file` at `6c3ed0f0` by `WiringSingleRail.Writer.chunks_eq`. The archived build and Python agreed on all three sources and all three files at $m=3$. Each has 337 source bits, 229 board triples, 48,090 stations, 48,253,993 tape bits and 577,080 printed clauses.

| Source | Clean | Ordered repair | Dephased | Printed losses of the four outputs in order |
| --- | ---: | ---: | ---: | --- |
| Unique, $m=3$ | $1/4$ | $1/32$ | $1/64$ | 6, 33, 27, 0 |
| Both, $m=3$ | $1/2$ | $1/16$ | $1/32$ | 0, 27, 27, 0 |
| Neither, $m=3$ | 0 | 0 | 0 | 21, 18, 12, 15 |
| Unique, $m=5$ | $1/4$ | $1/512$ | $1/1024$ | Source only |
| Both, $m=5$ | $1/2$ | $1/256$ | $1/512$ | Source only |
| Neither, $m=5$ | 0 | 0 | 0 | Source only |

Order is lexicographic in the measured source word. All 64 candidates per smaller input gave the predicted three physical failures per violated source clause at the specified cyclic rows. For every different input leading to the unique output the physical station distance was between 735 and 5481. The two-solution range was 735 to 5355. These checks evaluate the exact reduced evolution and the actual full output strings. They do not construct an exponentially large vector over all stations.

For a separate noncommuting check the rotations use signed entries from the triples $`(3,4,5)`$ and $`(5,12,13)`$ with a nonlinear control on later bits. The direct four-bit simulation and the bounded mean agree exactly on all 62 tested prefixes of two input states, dense and sparse. Out of 10,912 weighted terms, 1368 have both proposal weights zero.

[ControlledPrefixReadout](../lean/ControlledPrefixReadout.lean) checks the complex score bound and the involution sum at a fixed suffix, with no positivity assumption on the amplitudes. The initial [search query](../metrics/lean-search-benchmark/captures/swapping-two-old-prefixes-under-a-clean-rotation.json) used a single vector. The proof uses the two-index array $`z_{ij}=a(i,s)\overline{R_s(j)}`$ so the proposal has its true mass. Substituting that array and factoring the conjugate sum gives the stated squared amplitude. The row construction and cost bounds above are mathematical arguments outside Lean.

Run from `../math` at `c44e0c8ee63ca166450922a373c7409c5d26b00b` with Lean 4.19.0.

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ControlledPrefixReadout.lean
```

The clean signed-source replay returned the same dependencies for `score_le` and `prefix_swap`, namely `propext`, `Classical.choice` and `Quot.sound`.
