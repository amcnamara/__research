# The information in a trajectory on genuine shuffled pairs

December 17, 2026. BIAS, family 947, r1879.

Keep the [shuffled letter construction and notation](random-access-to-the-letters-of-a-shuffled-signed-address.md#stronger-small-space-test). Retain the probe cap $`T\le uL/512`$, the full supplied exterior data without slot locations, and the ordinary output interface. Use no helpers here. Remove the state width and cumulative space cap entirely. We charge information only at fixed times. State sizes may be arbitrarily large and private random bits may persist inside the state.

Take $`k^2D^{96}\le n`$, $`D=2^u`$, integer $`u\ge16`$, $`J=D^4`$, $`d=\lfloor n/D^{68}\rfloor`$, $`a=\lfloor d/D\rfloor`$. Sample the same uniquely satisfiable old inputs, all measurement coefficients, late generator data and uniform shuffle. Denote by $V$ the letters and permutation, by $Z$ the exterior data and any public random tape. Before selection $V$ is independent of $Z$. In particular $Z$ omits the real measured answer. Let $`\mathcal G`$ require distinct labels at the actual measurement and all promises of the genuine pair. Its probability is bounded away from zero. The remaining random bits of the reader are private. All access to earlier private bits must go through the recorded program state. An independently supplied random tape accessible again without storing its bits goes into $Z$.

Divide the probes into segments of length $`w=\lfloor L/J\rfloor`$, with a possibly shorter last segment, padding halted paths with idle steps. Write $`C=(C_1,\ldots,C_r)`$ for the successive outgoing states. The last can be a constant after output. Include every accessible index, clock and persistent storage. A write-only output need not appear. Pad to $`r=uJ/64`$ segments. Put
```math
         b=d/(8J),\qquad \delta=\sqrt k/m,\qquad m=2^k .
```
A reader attaining the [sufficient constant on every true pair](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair), even in mean over the ordering, must satisfy, under the law conditioned on $`\mathcal G`$,
```math
 \begin{aligned}
 \Pr_{\mathcal G}\left[
   \log_2\frac{p(C\mid V,Z)}{p_{\mathcal G}(C\mid Z)}\ge b/2
       \right]&=\Omega_h(\delta),\\[0pt]
 I_{\mathcal G}(C;V\mid Z)&=\Omega_h(b\delta).                    \qquad (1)
 \end{aligned}
```
The first statement prices rare informative trajectories even when the second bound tends to zero. At constant $u$ the first demands order $n$ bits of log likelihood on at least that fraction of the genuine calls. The numerator is unchanged by selection since $`\mathcal G`$ depends on the input and generator, before private coins. The measurement rows retain their specified randomness before selection.

The relevant comparison is [Braverman, Garg, Li, Wang, Woodruff and Zhang, version 1, page 4, Lemma 1.1](https://arxiv.org/pdf/2403.20283v1#page=4). Their multi-pass information cost concerns individual stream elements under a product law. Its conditioning on earlier states suggested keeping the entire history here. We have adaptive jumps in one placement and the letters are linked to the row by the genuine-input event. The argument below uses the likelihood of the whole path and does not require that product premise on the selected inputs.

## A reference distribution without the locations

For every $Z$ take a reference law $`Q(C\mid Z)`$, initially arbitrary. For (1) choose the marginal on genuine inputs and define a probability law arbitrarily for unused values of $Z$. Complete unreachable transition kernels arbitrarily as well. Write
```math
 P_j=p(C_j\mid C_{j-1},V,Z),\qquad Q_j=Q(C_j\mid C_{1:j-1},Z),
 \qquad M=\sum_j\log_2^+(P_j/Q_j).
```
Here $`C_0`$ is fixed. Conditional on the input and entering state, the next segment uses fresh private randomness. Thus $`P_j`$ is also its conditional probability given all earlier states. If an observed denominator vanishes take $`M=\infty`$.

First consider the unconditioned generator. On $`M\le b`$, the likelihood of any state prefix through a segment start is at most $`2^b`$ times its reference likelihood. To bound excess letter hits in this segment, enlarge the event by retaining just this **prefix** test. Given the starting state, expose fresh random bits. Under the reference prefix the state is independent of the permutation given $Z$. As in the [fresh exposure calculation](random-access-to-the-letters-of-a-shuffled-signed-address.md#hidden-order), integrating over all reference prefixes now costs one. Therefore
```math
 \Pr[M\le b,\ \text{some segment touches more than }16d/J
          \text{ distinct letter slots}]
       \le r2^b(\mathrm e/8)^{\lfloor16d/J\rfloor+1}.
```
In particular this is $`\exp(-\Omega(d/J))`$. No state count enters.

Use the [same sampled incidence record and first missed sets](random-access-to-the-letters-of-a-shuffled-signed-address.md#choosing-the-split-without-an-uncharged-selection). For every realized trajectory of probes with no excess hits a coloring with many missed letters exists. Sample independently of the reader. The probability of no usable selected split together with $`M\le b`$ is at most the preceding bound plus $`4\exp(-8k^2)`$. Retain exactly the selected-split test there. We will **not** filter on $M$, since testing its true value can require both sets of letters.

## Two separate caps

Fix the sample, the state sequence, the sampled incidences and both first missed sets. Fix all other letters, placement and exterior. For each color consider only its own segments with the specified incoming states. Run them independently, requiring the stated outgoing states, sample hits, avoidance of the prescribed missed slots and coverage of earlier indices for that color. These checks neither inspect nor need a missed slot of that color. Their joint success mass $`m_R`$ for red is a function of only one varying side, and $`m_B`$ for blue of the other. Their product is exactly the probability of this path record on the fixed input. In fact each segment starts with its prescribed state, and all its private coins are independent. Each color mass is at most the product of the full $`P_j`$ over that color.

For each color $A$ use the retention factor
```math
       \lambda_A=\min\!\left(1,\frac{2^b\prod_{j\in A}Q_j}{m_A}\right)
```
with value one at zero mass. Discard unusable splits. On usable splits weight the original path by $`\lambda_R\lambda_B`$. Both factors are local since the entire reference path is fixed. The possibly input-dependent full transition probabilities $`P_j`$ play **no role** in computing the factors. On $`M\le b`$ every subproduct of the ratios is at most $`2^b`$. Thus no path there loses any weight through the two caps. On every input the retained mass for the record is at most
```math
               2^{2b}Q(C\mid Z).
```
See [price and clip](../lean/ClippingTheSignedProbePath.lean). A single cap on the joint mass could mix the two legs. A cap tested using the unrestricted transition kernel could depend on letters absent from every retained path.

The retention factor is defined on the original probe run without reference to the guessed answer, support or evaluator. In particular it is **the same** on actual and substituted evaluations of the chosen output. This is an analysis of the distribution. A reader need not implement the factor.

## Bound the difference before conditioning

Use **one** call and the [single-code Fourier identity](random-access-to-the-letters-of-a-shuffled-signed-address.md#applying-the-sign-test-to-the-whole-pair). For each summand, also record the states of the small streaming evaluator at the boundaries. For a fixed record, the signed contribution from each color, before multiplying by its retention factor, has magnitude at most its $`m_A`$. Requiring the given evaluator states only restricts the paths. Hence the two resulting legs can be bounded by one by taking out the displayed cap for each color. Zero reference terms with positive original mass are erased. These legs may still depend arbitrarily on all measurement signs.

For the remaining fresh table product use [the fourth moment argument](random-access-to-the-letters-of-a-shuffled-signed-address.md#a-fourth-moment-on-two-fresh-copies-of-each-side). For fixed sample record, missed sets, exterior and placement, the fourth-root bound for the two legs depends only on the table on the varying vertices. It is identical for **all possible program state sequences** at this record of hits and missed sets. Sum the weights $`Q(C\mid Z)`$ first, obtaining one, even if the reference law depends on the row. The cost in bits apart from choosing the missed sets is
```math
                       2b+2qr+O_h(kr)\le a
```
for $`q=16(r+k^2)D^2`$, as before. There are no helper actions. Averaging over the fresh sign tables, then summing over records and frequencies, bounds the absolute difference of the two weighted mean scores by $`2^{O_h(k)}D^{-a}`$. This bound is on the weighted scores themselves, with no clipping error added to the substituted side.

Now apply the parent simultaneous bound to the **substituted** mean. For each output, the weight lies in $`[0,1]`$ and is fixed throughout the independent replacement. Multiplying by it preserves the bound on the negative part. The same error terms therefore give a lower bound $`-A_4\delta`$. On the actual side, erasing a signed score costs at most the fraction erased. The actual distinctness indicator is zero outside distinct inputs. Distinct draws failing the genuine promises have probability $`O_h(m^{-4})`$. By the previous two sections and the original success premise, the weighted actual mean is at most
```math
     -2p_*B_{1,h}\delta+\Pr[\mathcal G,\ M\gt b]
           +O_h(m^{-4})+\exp(-\Omega(k^2)).
```
Here $`p_*`$ is the original probability of distinctness. Since $`2p_*B_{1,h}-A_4\gt1`$ with the cited constants, we have $`\Pr_{\mathcal G}[M\gt b]=\Omega_h(\delta)`$. This use of the substituted envelope is important. Simply counting every high-information path on both sides could charge the entire result to calls failing the promises.

## From positive increments to the full record

Under $`\mathcal G`$ fix $`V,Z`$. For every fixed subset $U$ of segments,
```math
               \mathbb E\prod_{j\in U}(Q_j/P_j)\le1.
```
Sum successively from the last segment. Even conditioning on the whole past, the expectation of one ratio is at most one because the sum runs only over possible transitions. Taking a union over subsets shows that the sum of the negative parts of the log ratios exceeds $`b/2`$ with probability at most $`2^{r-b/2}`$. This is negligible beside $`\delta`$ since $`b\ge k^2 D^{24}/16`$. Subtract those negative parts to prove the likelihood claim in (1).

Finally put $`z=\log_2(p(C\mid V,Z)/Q(C\mid Z))`$. Under the true selected law, $`\mathbb E 2^{-z}\le1`$. Hence
```math
 I_{\mathcal G}(C;V\mid Z)
   =\mathbb E z\ge
   \mathbb E\!\left[z+(2^{-z}-1)/\ln2\right]
   \ge (b/2-1/\ln2)\Pr_{\mathcal G}[z\ge b/2].
```
The integrand is nonnegative everywhere by convexity. This avoids an additive constant in the information bound at weak bias.

## Controls and remaining scope

[The private-state replay](../experiments/pricing_the_joint_state_record_on_a_signed_probe_path.py) at `3206912bb` uses the three nonzero two-bit inputs and a private mask followed by four noisy updates. Every state alone is uniform independently of the input. The joint record carries approximately 1.111524 bits. All 32 inverse moments equal one, and 3,072 color and path checks passed. On a separate one-bit input, a successful transition of probability $`1/4`$ uses no probe, and a second possible success branch of mass $`3/4`$ reads the bit and requires one. At reference price $`5/8`$, clipping the full transition would change the first branch's retained weight from $`1/4`$ to $`5/32`$ when the unseen bit changes. The restricted cap keeps $`1/4`$ in both cases.

The replay was identical from a signed archive. The two scalar Lean 4.19 checks passed at trust zero with only standard axioms. The information argument and application to the full print are handwritten. These controls test the path accounting. The [signed generator check](random-access-to-the-letters-of-a-shuffled-signed-address.md#checks-on-the-actual-ingredients) supplies the physical embedding.

This excludes small-information trajectories at the stated probe budget, even with large private random states. A reader can always store the entire print, making the trajectory informative. The rate in (1) does not exclude that possibility, further probes or a general polynomial-time search for the two words. The sufficient constant and the class comparison remain open.
