# Copying the omitted parity at every middle prefix

[The conditional parity equalities](one-erasure-flag-from-all-the-cubic-parities.md) give one flagged measurement including the opposite word reference, together with a preparation in the other direction.

Consider the [twelve-site experiment](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#input-and-protocol) at mask $`641`$. Keep exact product answers, the original purification, independent free prior entanglement, finite schedules of arbitrary length and all environments. Let $`C_j`$ be the half receiver information on edge $j$ in bits. The ranks are $`0,1,2,3,4,5,4,3,2,1,0`$. Write
```math
 E=\sum_{j=1}^{11} C_j-12,\qquad s=200\pi\sqrt E+2E .
```
Use the middle cut with left and right sides $`A,B`$. At **any** physical boundary let $`u,v`$ be the cumulative half charges towards $`B,A`$ respectively and $`q=u+v`$. The cross term of the sign is $`(-1)^{X^\top Y}`$ on two independent uniform five-bit actions. We obtain three restrictions.

* On the actual state, reading the classical action from the untouched word copy gives $`I(X:B),I(Y:A)\le124E`$. Each individual parity reveals at most $`2E`$ even when summing all its incoming information through the schedule.
* At any prefix consisting of separate signals in both directions, including the transcript form below, $`q\le10E`$. This applies before completion, even if later messages use other techniques.
* In general
```math
 |u-v|\le16s,\qquad
 |x-5q/4|,\ |y-5q/4|\le18s .
 \qquad (1)
```
Here $`x,y`$ measure the same classical actions against systems **including the opposite word reference**, on a decoded state defined below. In particular a near-minimum protocol must balance its two prices at every prefix. At the end $`u,v`$ must both approach one. A one-direction run pays at most $`32s`$ by subtracting the two prefix inequalities.

The [interval estimate](recovering-the-tagged-endpoints-only-where-the-input-lives.md) priced a bounded number of changes, and the [earlier path comparison](one-physical-turn-with-many-reference-splits.md) priced the variation between reference splits. We use the absolute price along the same trajectory. A coherent controlled exchange shows how **all** the middle tests with optimal initial differences can hold with equality. That example pays other cuts. The unrestricted infimum on the line remains open.

## One additional reference bit

Use the [original reference choices](one-physical-turn-with-many-reference-splits.md#the-reference-choices-at-mask-641). For nonzero $`a,b`$ with $`a^\top b=1`$, put $`M=ab^\top`$, $`F=I+M`$. The two orientations of the tagged exchange have equal weight and are distinguished by orthogonal Bell labels locally at the initial cut. Up to fixed entanglement and local phases the two initial cross matrices are $`0,M`$. On multiplying the reference words by the requested phase, they become $`I,F`$. Their ranks change from $`0,1`$ to $`5,4`$.

Now also **copy** $`a^\top X`$ coherently from the left word reference to a fresh right reference register, keeping the left copy. This is a choice of purification fixed throughout the test. The physical density and all its charges stay exactly the same. On conditioning on this bit the rank-one term is local. The remaining left variation has dimension four and the full phase has rank four on it. Both initial entropies therefore gain four under the phase. The entropy of the copied bit occurs on both sides of the difference. This also works with $`b^\top Y`$ copied in the opposite direction. Each test is separate.

For clarity, fix one such split $`R_A,R_B`$ and set $`D=I(R_A:B R_B)^S-I(R_A:B R_B)`$, where the superscript inserts the answer phase on the reference. The physical and reference densities separately stay unchanged under this insertion. By purity $D$ is symmetric under interchanging the two sides. The initial value is four and the final value is zero since the product phase is then local on the physical sides. The [true trajectory inequality](one-physical-turn-with-many-reference-splits.md#a-necessary-condition-independent-of-the-number-of-turns) gives
```math
 4\le D+2q\le 4+2E .
 \qquad (2)
```
More explicitly, when $B$ receives $N$, the gain of $`D+2q`$ equals
```math
 I(R_B:N\mid B)+I(R_A:N\mid BR_B)^S .
```
This follows by subtracting the gain of the ordinary mutual information from the full unhalved charge. It holds with the sides reversed at a send the other way. Thus the sum of $`I(a^\top X:N\mid B)`$ into $B$ is at most $`2E`$, by processing just $`R_B`$. The receiver's information about the parity starts at zero, since the right physical marginal is independent of $X$, and outgoing messages cannot increase it. Hence $`I(a^\top X:B)\le2E`$ always. All $`31`$ nonzero parities occur. Exchange the sides for the opposite test.

### From parities to the whole action

For uniform $X$ and any quantum system $B$,
```math
 I(X:B)\ \le\ 2\sum_{a\ne0} I(a^\top X:B).
 \qquad (3)
```
Here is a direct argument, with natural logarithms on both sides. Write $`\sigma`$ for the average of the states $`\rho_i`$ and $`V_a=\mathbb E_i(-1)^{a^\top i}\rho_i`$. On the support of $`\sigma`$ use the metric
```math
 K_\sigma(V)=\int_0^\infty \mathrm{Tr}\big[((\sigma+t I)^{-1} V)^2\big]\,dt .
```
Grant the relative entropy integral and upper bound from [Gao, Junge, LaRacuente and Li, equations (2.5) and (2.6)](https://doi.org/10.1017/fms.2024.117). The full information is at most $`\mathbb E_i K_\sigma(\rho_i-\sigma)=\sum_{a\ne0}K_\sigma(V_a)`$ by Parseval. For the binary ensemble $`\sigma\pm V_a`$, the information is the signed-pair average of
```math
 \int_0^1(1-z) K_{\sigma\pm z V_a}(V_a)\,dz .
```
For $`0\le z\lt1`$ the average of the two metric terms is at least $`K_\sigma(V_a)`$. Indeed with $`P=(\sigma+zV_a+tI)^{-1}`$, the second derivative of the integrand in the metric is $`6\,\mathrm{Tr}[(P V_a)^4]\ge0`$, since the product is similar to a Hermitian matrix. Integrating gives (3), hence the stated $`124E`$.

This argument is for a boundary. A direct conditional version for individual sends with the same constant fails. For example, let a classical conditioning flag of probability $`1/2`$ give the action posterior with mass $p$ at zero and uniform mass elsewhere, $`0\lt p\lt 1/32`$. Use the complementary posterior restoring the uniform law on the other branch. Announce the indicator of zero only on the first branch. There its full information is $`H_2(p)`$, whereas every parity obtains $`O(p)`$ since its posterior probabilities before announcement are bounded away from zero and one. We make no inference of a constant-factor conditional comparison by summing (3).

## What the coherent difference measures

At this single boundary grant the [endpoint replacement](recovering-the-tagged-endpoints-only-where-the-input-lives.md) $W$ of vector error at most $`10\sqrt E`$ on the true purification. This result uses directed recovery on the actual law, including [Touchette v1, Lemma 2, (6.1)–(6.2)](https://arxiv.org/pdf/1404.3733v1#page=17) and [Berta and Tomamichel v2, Proposition 2](https://arxiv.org/pdf/1502.07973v2#page=4). The same $W$ applies to every split. After local identifications it acts by identity on both original endpoints and by one joint isometry on the interior, possibly writing correlated work into both ends. We require no tensor product of three independent resources.

Evaluate this isometry on the independent input with each half locally purified. Denote the total sides including their own references by $`\mathcal A,\mathcal B`$. Let $`h(L)`$ be the entanglement entropy after phase $`(-1)^{X^\top L Y}`$ on the reference words, and set
```math
 \Delta_L=\mathrm{rank}(L)+h(0)-h(L),\quad
 x=I(X:\mathcal B),\qquad y=I(Y:\mathcal A).
```
The classical action is read by measuring the corresponding reference on the other side, in the state with no phase. All these definitions allow the actual word registers to change. Define
```math
 m=\mathbb E_{a,b}\Delta_M,\qquad
 w=\tfrac12\big(\Delta_I+\mathbb E_{a,b}\Delta_F-m\big)
```
using all $`496`$ choices uniformly. By [the two orientation calculation](one-physical-turn-with-many-reference-splits.md#the-reference-choices-at-mask-641), $w$ is four minus the mean of the original **uncopied** differences for $W$ on the true input. Indeed they are
```math
 \tfrac12(h(I)-h(0)+h(F)-h(M)).
```
The fixed entanglement of each orientation cancels in the entropy differences. The error on each actual difference is at most $`200\pi\sqrt E`$ by that same calculation. Equation (2) thus gives $`2q\le w+s`$.

### Bounding each phase loss

Let $`r=\mathrm{rank}(L)`$, $`U=L^\top X`$, $`V=LY`$. Then
```math
 0\le\Delta_L\le I(U:\mathcal B)+I(V:\mathcal A).
 \qquad (4)
```
To see this, let $`\sigma_i`$ be the right density conditioned on $`U=i`$, and $`\sigma`$ their mean. Apply the controlled sign, with right action $`Z_i=(-1)^{i^\top Y}`$. This maps the classical-quantum law of $`U,\mathcal B`$, after discarding $U$, to the phase marginal. It sends the product of its marginals to the dephasing of $`\sigma`$ in $V$, by averaging over $`\mathrm{im}(L^\top)`$. Both outputs have the same dephasing, so their relative entropy in bits is the increase in entropy from dephasing the first. Data processing bounds that increase by $`I(U:\mathcal B)`$. The dephased entropy equals $`r+h(0)-I(V:\mathcal A)`$, by conditioning the pure state on the $r$ uniform bits of $V$. This proves the upper bound, and dephasing cannot lower entropy, giving the lower one.

Grant [Berta, Sutter and Walter v3, Proposition III.2 (16)](https://arxiv.org/pdf/1909.02383v3#page=8) on conditional quantum Shearer inequalities. For the five independent uniform bits in any basis, sum conditional entropies of the five one-bit deletions, each bit appearing exactly four times. The result is at least four times the joint conditional entropy. Subtracting from the unconditioned sum gives an average information at most $`4/5`$ of the total. Singletons likewise give $`1/5`$. Randomize the basis. The four-dimensional images for $`F^\top X`$ are uniform choices of four independent forms up to output basis, by transitivity on rank-one projections. The same holds for $`FY`$. Thus with $`P=x+y`$,
```math
 m\le P/5,\qquad
 2w\le 9P/5-m.
 \qquad (5)
```

## Two directional readings of the same price

In the original split track $`I(X:B R_B)`$, measuring $X$ from $`R_A`$. Its gain over the whole prefix is at most $`2u`$. An incoming message increases it by at most $`I(R_A:N\mid B R_B)`$, by data processing on $`R_A`$. Sending out cannot increase it. We apply this only on the original physical trajectory. For evaluation at the last boundary we may replace that state by $W$, incurring at most $`60\pi\sqrt E`$ by the [conditional entropy continuity bound](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#measuring-every-middle-delivery-on-the-same-two-inputs) on the five-bit action.

For $W$ the two orientation labels are available at $`B R_B`$, and tracing $`A R_A`$ kills their cross term even after measuring $X$. Each label occurs with probability half independently of $X$. Within either orientation, undo the local controlled payload operations on both sides as in the entropy calculation. The receiver controls use only its references. The sender controls preserve the projectors of the $X$ measurement, so undoing them makes no change to the conditioned receiver. What remains is a word-independent entangled factor and the respective interior states at phase $`0,M`$. Conditioning on $X$, the two right densities differ just by the sign on $Y$. Consequently the two Holevo informations are $x$ and $`x+h(M)-h(0)`$. Initially they are zero and one. Subtracting and averaging the splits gives
```math
 x-m/2\le 2u+s,\qquad y-m/2\le 2v+s .
 \qquad (6)
```
The second comparison exchanges the two directions throughout.

Use instead the split with the extra copy of $`a^\top X`$. The initial Holevo information is exactly one. At $W$, condition on this copy. The rank-one phase is then local on the receiver and independent of the remaining sender label inside each class. Therefore both orientations give the same conditional information $`x-I(a^\top X:\mathcal B)`$. The copied bit itself stays known. Average and use the singleton bound, reversing sides with the other copy for the second inequality, to get
```math
 4x/5\le 2u+s,\qquad 4y/5\le2v+s .
 \qquad (7)
```
All references here purify the very same physical input. The independent input appears in evaluating a decoded boundary. Its information costs are never substituted for the true fees.

From (5)–(7) and $`2q\le w+s`$ one gets
```math
 P/5-m\le6s,\quad
 4P/5-2s\le 2q\le4P/5+4s,\quad
 |x-y|\le30s.
```
For example, adding the first inequality of (6) and the second of (7) and then using the upper bound on $w$ cancels $`m/2`$, giving $`x-y\le30s`$. This proves (1) by substitution. [Lean](../lean/TwoDirectionsAtEveryPrefix.lean) checks the scalar implications in `TwoDirectionsAtEveryPrefix.balanced` and `visible` under their explicit information hypotheses. The entropy and decoding arguments are separate. The pinned command is `lean --trust=0 -DwarningAsError=true lean/TwoDirectionsAtEveryPrefix.lean` with Lean 4.19 and the project mathlib search path. Both axiom checks return the standard three axioms.

## A price for weak signals in either order

Suppose the prefix itself passes the two endpoint inputs through, up to local output coordinates, so $W$ is exact there. Suppose also that $`x,y`$ are visible at the corresponding physical receivers, meaning $`x=I(X:B)`$ and $`y=I(Y:A)`$ on the actual law. Information flow from the zero initial values gives $`P\le2q`$. By (4)–(5) the progress then satisfies
```math
 4-\mathbb E D=w\le 9P/10\le 9q/5 .
```
Thus at least a tenth of the full price is lost from the progress estimate at this prefix, regardless of the number of changes in direction. By (2),
```math
 q\le10E,\qquad w\le18E .
```
For example, reaching the exact answer through such a boundary at completion forces $`E\ge2/9`$. The visible hypothesis is only needed at the tested time.

This includes arbitrary separate signals with both words retained. More generally, let the interior output at fixed actions $`i,j`$ have the form
```math
 \sum_t \sqrt{p_t(i)r_t(j)}\,|t,t\rangle
       |\eta_{ti}\rangle|\zeta_{tj}\rangle ,
 \qquad \sum_t p_t(i)r_t(j)=1 .
```
The two states are unit vectors on separate pairs of work systems, each pair distributed across the cut in any way. The two records of $t$ are orthogonal copies, one at each side. This permits copied public histories with product likelihoods, separate phase factors, private signals of arbitrary strength, and an independent shared basis choice. It does not permit an arbitrary phase depending jointly on $`i,j`$. Conditional on measuring $`X=i`$, tracing Alice makes Bob's record classical. Given $t$, the state coming from the second vector together with the right word copy is independent of $i$, since the conditional distribution of the right action is proportional to $`r_t(j)`$. Thus the entire information about $i$ is in the physical record and Bob's share of the first vector. The real law has the same reduced state on these registers, since it differs only through the untouched endpoint correlations. The argument for the other direction is identical.

## Symmetrization, reversal and a bypass

[Direct calculations](../experiments/symmetric_prefixes_and_the_omitted_cubic_parity.py) check the printed cross term on $`4096`$ words and all $`496`$ splits with and without each extra bit. If a coherent choice of a $k$-element subset of a fixed basis sends those $k$ action bits to the right, keep both selection labels. For a subset $J$, the increase of $`D+2q`$ is half the sum of the indicators that $b$ meets $J$ and that $a$ is supported on $J$. Indeed the receiver has exactly those coordinates. On the remaining variation the full rank drops by $k$, the rank of $F$ drops by $`k-\mathbf1_{\{b\text{ meets }J\}}`$, and the rank of $M$ drops by the second indicator. Averaging over all ordered bases as well makes every split give the same increase, $`(31-2^{5-k}+2^k)/62`$, at charge $`k/2`$. The common label can be retained coherently as one of $`\binom5k\prod_{j=0}^4(32-2^j)`$ choices on each side.

| Sent | Minimum over splits in a fixed basis | Maximum | After averaging bases |
|---:|---:|---:|---:|
| 1 | .1 | .6 | .274194 |
| 2 | .2 | .7 | .435484 |
| 3 | .3 | .8 | .564516 |
| 4 | .4 | .9 | .725806 |
| 5 | 1 | 1 | 1 |

The [idle or full lottery](one-physical-turn-with-many-reference-splits.md) gives the last increase multiplied by the activation probability. For a weak coherent sign of angle $`0.25`$ on the left action followed by angle $`0.25/3`$ on the right action, the successive mean increases above baseline are $`0.091094,0.107452`$. Sending the records back to their sources brings these values to $`0.680807,0.783769`$, with final cumulative charge $`0.391884`$. All four steps also pass down to the tested first angle $`10^{-4}`$. The code contracts joint phases, tests (3) on $`60`$ noncommuting ensembles, and gets a conditional ratio above $`2`$ at $`p=2^{-64}`$ in the rare indicator control.

Here is an exact limit of the tests. Use a shared superposition of the all-zero and all-one flags at all twelve sites with active probability $p$. Keep every flag. On the active branch send Alice's four-dimensional payload to Bob and then Bob's original payload to Alice. Use clean blank slots on the idle branch and exchange the incoming payloads into the designated slots. Implement each step by controlled swaps with a travelling blank. At the end all blank registers are restored in both branches. On the active branch also apply both local tag signs and the pad. On the true support the action of the entire branch is exactly $S$ with the payloads restored as part of the original state. This follows from $`U(Z\otimes Z)F_4=S`$ on that support, with $U$ the pad and $`F_4`$ the payload exchange.

Each active send costs two half-information bits across each edge it traverses. Tracing the tag on the other side kills the exchange term in either local density. Every payload present on a side is therefore maximally mixed and independent of its companions. Both conditional entropy terms of the sent register are two bits. Inactive sends cost zero and the two local copies of the flags make the charge exactly the weighted mean. Before any transfer $`D=4`$. After the first middle crossing the active sign is local as a product, since the receiver has both payloads. So $`D=4(1-p)`$ and $`q=2p`$. After the return $`D=4(1-2p)`$ and $`q=4p`$, since the active state has the reversed phase difference. All these statements hold for every fixed split starting at four. The shifted quantity is constant and there is no differential variation.

At $`p=1/2`$ the product of the local flag measurements in the $X$ basis gives the exact answer. This pays two at the middle, yet costs $`22`$ along the line. In flight the endpoint identities are missing. At the restored boundary the two coherent information terms are each $`5p`$, while the classical physical information is zero. Thus the distinction in (1) is needed even for the state of a completed protocol.

The prior check covered information flow and forgetting, conditional quantum Shearer inequalities, parity-oblivious random access codes and the metric comparison for relative entropy. The additional step uses one freely chosen **reference** bit at no loss of the original optimum. It is not an additional message available to the parties. No computational class implication follows.
