# Using public line scores before rounding to bits

The [public line-score transfer](distinguishing-a-line-through-a-live-public-selector-point.md) at `c1a3b401`, with its opening restored at `9804dfc3`, passes the slot and threshold checks. For **rational scores** one can also list directly and reduce the sufficient field budget from $`q\rho^2\ge16L`$ to

```math
                    4q\rho^2\ge L .
```

This is still a conditional transfer. The score must work on the chosen field and distinguish a random active slot of one genuine solution. Finding such scores on every public YES input remains open. A gap for a sum of three powers can meet even the old budget while identifying no solution.

## The incidence calculation

Use the public scalar code of length $q^2$ with $`2\le L\le q/64`$ binary coefficients and all binary forms $h$ on the field. Let $A$ be the addresses with $`E(v)(a,h)=h(P_v(a))=1`$ for a nonzero valid vector $v$. In the original transfer the auxiliary field has order $q$ a power of four at least $`64\max(L,649)`$. There are nineteen scalar addresses and one field coordinate. Let $U$ be the product of nineteen copies of $A$ with the nonroots of $`P_v`$. Put $`V=\mathbb F_q^{39}`$.

For every ordered origin and direction $(u,d)$ take the public score $`\phi(u,d)`$ in $`[0,1]`$. The count $J(u,d)$ includes each of the $m=649$ slots whose point belongs to $U$, including every repeated position. The law conditioned on one uniform slot being live has mean score $`\mathbb E[J\phi]/\mathbb E J`$. Each point occurs $`m|V|`$ times since fixing the slot and direction specifies the origin. Thus its mean incident score $f(P)$ has the ordinary score mean over $V$, and the conditioned mean over $U$. Counting a line just once when $`J>0`$ would change the experiment.

Let $`\delta=(L-1)/q`$, $b=63/128$ and suppose the absolute gap is at least $`g>\delta`$. Dropping the last nonroot condition costs at most $`\delta`$. Replacing uniform addresses by uniform on $A$ one at a time, one step has absolute change at least $`(g-\delta)/19`$. This signed mean is an average over the other coordinates. Some scalar fiber $F$ has at least this absolute change. Writing $`s=\mathbb E F`$ and $`w=|A|/q^2`$,

```math
 \left|\mathbb E[(s-F)(-1)^{E(v)}]\right|
 =2w\,|\mathbb E[F\mid A]-s|
 \ge \rho,\qquad
 \rho=\frac{2b(g-\delta)}{19}.
```

For the parent threshold step, $H=(1+F-s)/2$ belongs to $`[0,1]`$. The weighted average of the signs of the bits $`1_{H>t}`$ over $`0\le t\le1`$ is $s-F$. Sorting the distinct values and using the left endpoint of each nonempty interval reproduces the average exactly, including ties at zero or one. Hence some threshold word has absolute signed correlation at least $`\rho`$. The unsigned scalar score is at least this large by the triangle inequality.

## One interpolation per fiber

Instead of thresholding, [direct_list](../experiments/centered_rational_line_scores_for_a_public_pair.py) computes

```math
       C(a,y)=\left|q^{-1}\sum_h (s-F(a,h))(-1)^{h(y)}\right|.
```

The desired polynomial has sum of scores at least $`q\rho`$. Parseval gives $`\sum C^2=q\mathop{\mathrm{Var}}\nolimits(F)\le q/4`$, also for biased and tied tables. The [prior scalar interpolation](verifying-a-public-pair-without-a-supplied-lift.md#a-single-scalar-prediction-suffices) and [integer score check](a-selector-on-either-side-of-the-centered-public-cut.md) give the mechanism. Here each symbol receives multiplicity $`r=\max(0,\lfloor SC\rfloor-1)`$. Its derivative cost is $`r(r+1)/2\le S^2C^2/2`$. The true sum of multiplicities is at least $`q(S\rho-2)`$. Use the largest integer $D$ strictly below that number and symbol weight $w'=L-1$.

Try doubling scales through $S=q$. At that last scale the derivative count $K$ satisfies $`8K\le q^3`$. Set $`z=\sqrt{qL}/2`$. The field hypothesis gives $`q\rho\ge z`$, while $`q\ge64L`$ gives $`2z\le q/8`$. Therefore $`D/q\ge z-2-1/q>0`$ and

```math
 (D/q)^2\ge z^2-2z(2+1/q)+(2+1/q)^2
   > q(L-1)/4 .
```

The monomial count $M$ with these weights satisfies $`2w'M>D^2`$ by summing over the symbol degree. Consequently $`M>K`$. Every returned polynomial is filtered by its actual unsigned score and binary coefficients. The public code uses the [factored shortcut](a-selector-on-either-side-of-the-centered-public-cut.md#exercise-the-reader-with-actual-binary-fibers) only when its degree fits, otherwise solving the ordinary homogeneous system. Vanishing after substitution, root extraction and polynomial bit cost of the field operations use the same hypotheses as the parent. The scale and degree are polynomial even on failures. For rational input of polynomial bit length, the sum of the input denominator lengths bounds the length of a common denominator. All the score and rounding operations are exact.

A sharper list size follows as well. The $k$ polynomial graph indicators have squared norm $q$ each and pairwise inner product at most $`q\delta`$. Pair their sum with $C$. Cauchy–Schwarz gives $`4k^2\rho^2\le k+k(k-1)\delta`$. Hence $`k\le(1-\delta)/(4\rho^2-\delta)\le q`$ for a nonempty list. Enumerate all $`19q^{37}`$ fibers after computing the $`q^{78}`$ ordered scores. Check every recovered candidate on the signed formula. A valid assignment still requires the original selector extension, [half-chain split and both verified statuses](verifying-a-public-pair-without-a-supplied-lift.md). All failures count against the clock. This leaves the [random table guarantee](distinguishing-a-line-through-a-live-public-selector-point.md#reducing-the-score-to-a-scalar-prediction) unchanged. The field used for the score need not be the field of the physical verifier.

[PublicScoreRoom.margin and room](../lean/PublicScoreRoom.lean) at `eb26b6de` check the strict squared margin and monomial surplus given the rounded comparison, rate, Parseval charge and monomial formula. The rounded comparison follows from $`D+2q+1\ge q^2\rho`$. On Lean 4.19 at trust zero both declarations use `propext` and `Quot.sound`, with `Classical.choice` also for `room`. The incidence and interpolation arguments are separate.

## Exact comparisons

[The replay](../experiments/check_the_public_slot_before_averaging_line_scores.py) at `05a97f4c` begins with one scalar axis, a last field point, $q=4$, three slots and $`P_v=1+X`$. Among 4,096 lines, the counts for zero through three hits are 1,576, 1,620, 864 and 36. The public zero-direction test has ordinary and slot-conditioned probability $1/64$, but probability $1/140$ among lines with any hit. A constant score has zero gap. A first-slot score of the fixed bit $h(1+a)$ and its complement give gaps $5/24$ and $-5/24$. A score for just the final coordinate being a root has gap $-1/12$ and zero scalar contrast. Six scores including a three-valued one give 24 exact threshold integrations.

At $q=256$, $L=4$ and $`\rho=1/16`$ the improved criterion holds at equality. Use $1+X^2$ and values $1/2$ at its root, elsewhere $1/2$ plus the scalar sign times $16/255$. Allow also an additional sign alternating with the row index. The signed correlations are $-1/16$ and $-1/4080$, but both unsigned scores are $1/16$. Each list is the singleton coefficient vector $(1,0,1,0)$. Amplitude $15/255$ gives an empty list. Direct dot products against all sixteen binary words agree with the interpolation. These are scalar controls.

For field-size pricing, a fixed first-slot score $h(1+a)$ on an instance with genuine vector $(1,1)$ has gap $(q+1)/(2qm)$ by pairwise independence. At $m=649,L=2$ the first allowed powers of four satisfying the new and old inequalities are $`4^{15}`$ and $`4^{18}`$. A visible zero-mask test has gap $`(q-m+1)/q^2\le\delta`$ and qualifies under neither. The large field comparisons use exact arithmetic on the distributions.

## Three powers at a field that meets the budget

Use normalized variable messages $100,110,101$, available for example on the relation $xy=0$ with a leading one. Their polynomials are $1,1+X,1+X^2$. Form their odd sum of powers. Score the first scalar coordinate of slot zero by the fixed public flip $010$, the sum of the first two messages. The flip is invalid.

Outside the four arguments in the subfield of order four, the three evaluations are independent over the binary field. A dependence would give a nonzero binary polynomial of degree at most two vanishing there. At arguments zero and one the evaluations are $(1,1,1)$ and $(1,0,0)$ respectively. At each of the other two exceptional arguments the three bits under a random form are uniform on the even triples. This gives the exact histogram of eight survival masks. The replay also counts every terminal root directly through $q=256$.

For each subset $B$ of the three powers write $`p_B`$ for the scalar probability that all members survive, $`t_B`$ for the same probability with flip score one. Across nineteen independent axes the corresponding two probabilities are $`p_B^{19}`$ and $`t_Bp_B^{18}`$. Inclusion-exclusion yields the probabilities of each exact survivor set. Multiply them by the nonroot fraction of that set's XOR polynomial. Divide the resulting tagged mass by total active mass, subtract the ordinary scalar mean, and divide by $m$ to obtain the ordered-line gap.

At $`q=4^{38}`$ the exact gap is between $`489/10^{12}`$ and $`490/10^{12}`$. Using the lower endpoint as $g$ gives $`q\rho^2>48.49`$, clearing even the old budget $16L=48$. At $`q=4^{35}`$ the same lower gap gives $`q\rho^2>0.757`$, clearing the direct test. Nevertheless the incident average is constant plus the flip divided by $m$. Every threshold word is constant or the flip. For each normalized candidate the unsigned score of those words is at most $2/q$ by counting roots of its own polynomial or its difference from the flip. The direct centered score is also at most $2/q$, by the triangle inequality applied to the constant and flip components. Both are below $`\rho`$. Thus a score against these mixed active points supplies no valid message to either list. This obstruction concerns this gap premise and these lists.

Run from the repository root.

```sh
python3 -B experiments/check_the_public_slot_before_averaging_line_scores.py
lean --trust=0 -DwarningAsError=true lean/PublicScoreRoom.lean
```
