# The optimized native price of an odd SAT word on the dyadic noise schedule

An independent second-order calculation narrows the simple-clause interval to strict passage through $`uv=41{,}905{,}182{,}391`$ and failure from $`41{,}905{,}185{,}776`$. Multiply signed scopes have a different support exponent. At equal $uv=38$ billion a one-sign change on selected doubles puts their common odd word on opposite sides of the cutoff. [Independent simple-clause calculation](the-common-left-question-at-the-optimized-odd-sat-crossing.md) · [Mixed signed scopes](optimized-odd-sat-words-on-scopes-with-several-forbidden-corners.md)

An independent calculation now certifies passage through $`uv=41{,}905{,}182{,}391`$ and failure from $`uv=41{,}905{,}185{,}776`$ under the same hypotheses, by bounding the curvature of the common-question price. Its path-edge decoder verified the fixed and optimized words on both original printers. [Independent proof, strict integer comparisons and 887,040 literal checks](the-common-left-question-at-the-optimized-odd-sat-crossing.md)

Fix Håstad's dyadic schedule at $`b=25,\ c=1/35`$. On the complete numbered proper-five reduction, assume one old clause per unsigned scope and the successful inverse, primary fraction, trimming, rounding and socket conditions below. Compute one old center, and let $a=uv$ be the expected number of its missed clauses in a right question of length $u$. Form the acquired odd product using the seven-point diagonals. Keep its exterior and minimize the literal loss separately at every physical pivot. In units of the number $P$ of displayed pivots, its strict cutoff is $45/16=2.8125$. [Signed product acquisition](odd-products-of-the-recovered-signed-sat-evaluation-words.md) · [Håstad, Section 6](https://johanhastad.se/optimalinap.pdf#page=43)

| Expected missed clauses $a$ | Fraction of quiet levels | Optimized loss per pivot | Original center pivots, lower bound |
| ---: | ---: | ---: | ---: |
| 41,536,700,000 | 0.04000046 to 0.04000116 | 2.809628 to 2.809703 | 3.59995 |
| 41,969,400,000 | 0.02999988 to 0.03000057 | 2.812888 to 2.812963 | 3.63746 |

More generally the product passes at every $`a\le41{,}882{,}900{,}000`$. Both orientations fail at every $`a\ge41{,}917{,}500{,}000`$, even with optimal pivots and private bits. The original center, odd exterior and signed mask phases are fixed in each comparison. The complete public selector may return a cheaper candidate. Connected satisfiable inputs realize both rows at every sound repetition of this schedule. The interval between the two universal bounds is unresolved here. [Exact rational checks](../experiments/check_optimized_pivot_prices_on_the_dyadic_sat_schedule.py)

## Conditional probability at the common left question

Draw a true disjoint old clause tuple $W$, one designated site per clause to get $U$, and a fair left truth table $f$. Let $x$ be the old center and $`\beta`$ the odd right support for $W$. Write $`m=|\beta|`$, $`s_z=|\{y\in\beta:y|_U=z\}|`$, and $`D=\max_z s_z`$. The unique odd projection fiber is at $`z=x|_U`$. In the oriented $f$ bank the number of labels eligible for an optional flip is $`J=\sum_z s_z f(z)`$. The other bank has $m-J$. At level $e$ set $A=(1-2e)^J$.

Without optional flips the XOR of the two right literals is $`1\mathbin{\oplus} f(x|_U)`$. Independent optional flips multiply its sign expectation by $A$. The first right mask is uniform and independent of those flips. The first character value is fair since the support is nonempty. The probability that both literals are false, conditional on $W,U,f,e$, is therefore
```math
        \frac{1+(2f(x|_U)-1)A}{4}.
```
The complementary bank uses the opposite sign and exponent $m-J$. The conditional parameters for a printed left question average over its own incident $W$ and level. Its center evaluation is consistent under merging aliases since the underlying oriented left function evaluates at the same old assignment. Complementing both mask values by one domain-specific sign preserves the probability by fairness of the first mask. The same holds for whole-star sign partners. [Actual one-level folded channel](positive-noise-prices-for-shared-right-characters-on-the-sat-reduction.md)

At this shared question each bank now draws fifteen independent slots, and the two lists are independent conditional on the question. A pivot has precisely the smaller of the two all-false pair counts as its optimized loss. The reference model replaces both conditional attenuations by a scalar $q$. Its price, in either orientation of the question, is
```math
 G(q)=\sum_{i=1}^{15}
 \Pr\{\mathop{\mathrm{Bin}}\nolimits(15,(1-q)/4)\ge i\}
 \Pr\{\mathop{\mathrm{Bin}}\nolimits(15,(1+q)/4)\ge i\}.
```
For independent bank parameters $`p\le r`$, the partial derivative of the expected minimum with respect to $p$ is $`15\Pr\{\mathop{\mathrm{Bin}}\nolimits(14,p)<\mathop{\mathrm{Bin}}\nolimits(15,r)\}`$, with independent draws. This is at least its derivative with respect to $r$ by stochastic ordering. Thus $G$ decreases on $`[0,1]`$. Changing individual Bernoulli indicators changes the minimum by at most their number. We will bound the *mean absolute deviation of the conditional parameters* before using this comparison. Averaging both bank marginals before taking their minimum gives a different prediction even on the seven-point diagnostic below. [Earlier binomial pivot law](projected-clause-labels-at-the-compact-sat-verifier.md)

## Error in counting quiet levels

Put $`t=2^{25}`$, $b=25$, $g=1810$, $`\alpha=\log_2(7)/2`$, and write $`e_j=2^{-b-gj}`$, $`0\le j\lt t`$. Define
```math
 q(a)=t^{-1}|\{j:b+gj\ge\alpha a\}|.
```
Let $K$ count failed clauses in $W$. At an even $K$ the actual support has size $`7^{K/2}`$. At $K=1$ it has size three. At odd $`K\ge3`$ its size is $`19\cdot7^{(K-3)/2}`$. Consequently $`\alpha K\le\log_2m\le\alpha K+1`$. Each diagonal of seven points has a largest projected fiber of size at most four for every pair of designated coordinates. Discarding at most three failed factors from this estimate gives
```math
        D/m\le (4/7)^{\max(0,(K-3)/2)}
             \le 3(2/\sqrt7)^K .
```

If the center has error fraction $v$ in each disjoint copy, $K$ is binomial with mean $a$. More generally for equal-sized copies with fractions $`v_i`$, take $v$ as their mean. Conditional on the distinct selected copies the clauses are independent. For $`s=2/\sqrt7`$, the expectation of $s^K$ is the normalized elementary symmetric polynomial of degree $u$ in the numbers $`1-(1-s)v_i`$. Pair averaging increases this polynomial, so the expectation is at most $`[1-(1-s)v]^u\le e^{-a/5}`$. The failure indicators in two distinct sampled copies have nonpositive covariance, since the two $`v_i`$'s are drawn without replacement. Thus $`\mathop{\mathrm{Var}}\nolimits K\le a`$ in both cases.

Conditional on $W,U$, an unfolded uniform $f$ has $`\mathbb EJ=m/2`$ and $`\mathop{\mathrm{Var}}\nolimits J=\sum_zs_z^2/4\le mD/4`$. The probability that either bank has fewer than $m/4$ eligible labels is at most $4D/m$. This event is invariant under complement of $f$. Restricting to nonconstant tables, when needed, costs at most a factor two. The event therefore contributes at most $`24e^{-a/5}`$ to the mean absolute attenuation error for either bank.

On its complement put $`h=\log_2 m`$. At levels $`b+gj\ge h`$, the difference of $A$ from one is at most $`2e_jm`$. At the remaining levels $`A\le e^{-e_jm/2}\le 2/(e_jm)`$. Summing both geometric tails shows that replacing attenuation by the step at $h$ costs at most $`4/[t(1-2^{-g})]`$. Replacing $h$ by $`\alpha a`$ changes at most $`1+|h-\alpha a|/g`$ level indicators, including at either end of the schedule. By the variance bound $`\mathbb E|h-\alpha a|\le\alpha\sqrt a+1`$. Writing
```math
 E(a)=24e^{-a/5}
       +\frac{1+4/(1-2^{-g})+(\alpha\sqrt a+1)/g}{t},
```
we obtain $`\mathbb E_{\rm left}|\mathbb E[A\mid\mathrm{left}]-q(a)|\le E(a)`$ in each bank. This follows by first averaging the levels at fixed $W,U,f$ and then using the triangle inequality in the conditional mixture. The possibly correlated attenuations of the two banks can be coupled to their references one slot at a time. An ideal optimized pivot therefore has mean within $15E(a)/2$ of $G(q(a))$. The original center activates the bank whose sign in the conditional formula is negative. Its mean cost is within the same bound of $15(1-q(a))/4$.

## Signed evaluations and both physical printers

On the finite two-clause seven-point diagonal, the checker enumerated every optional flip of its support and both first-mask parity outcomes. It tested nine designations and seven folded nonconstant tables at each of three rates. At rate $1/4$ the conditional-then-averaged price was 2.366921 per pivot. Pooling both marginals first gave 2.445403. The exact rational values also differed at $1/8$ and at the actual first dyadic rate $`2^{-25}`$. These 63-question diagnostics use a fixed right tuple. [Literal atom enumeration](../experiments/check_optimized_pivot_prices_on_the_dyadic_sat_schedule.py)

Use the fine complete-inverse precision $`\rho\le\delta^2/(64\cdot175^u)`$ with $`\delta=2^{-25}`$. Use the signed slot-law and primary fraction bounds at $`\epsilon=2^{-40}`$ and the registered other reduction tolerances sufficient for these bounds. Each saved point function lies close, on uniform masks of its true domain, to that point evaluation times a fixed sign. Their product inherits the physical gauge because the support is odd. Writing $`\xi=5^u(\delta^{3^u}+2\rho/(1-\rho))`$, the probability that either endpoint of this product differs from its phased ideal across one slot is at most $`3u\,3^u\xi/\bar e`$, with $`\bar e\ge\delta^2`$. For $`u\ge12`$ this is bounded by
```math
 H=36(15\delta)^{12}+(36/16)(3/35)^{12}<10^{-10}.
```
Indeed $`3^u-2\ge u`$, $`(1-\rho)^{-1}\le2`$, and both bounds decrease from $u=12$. Multiple domain signs have already been allowed in the ideal price. [Proof of the phase and acquisition estimate](odd-products-of-the-recovered-signed-sat-evaluation-words.md#the-phase-left-by-one-saved-word) · [Independent three-arm check](three-projections-certify-the-saved-folded-sat-phase.md)

The signed one-row law has total variation at most $`h_0=3\epsilon+5\epsilon/(1-\epsilon)`$. Coupling the left question and then its thirty signed slots costs at most $`61h_0`$ in full-tuple variation. Every fixed bank cost and every optimized pivot cost is bounded by fifteen. Coherent socket injection preserves the named evaluations. The primary fraction is at least $`1-\epsilon`$. In either original format private paths realize exactly the optimized ordinary loss, and any assignment of their private bits pays at least the failed primary rows. Any remaining properly balanced pivot costs at most fifteen, including with its bank fixed. The resulting absolute error for the displayed normalized cost is at most
```math
        B(a)=15E(a)/2+30H+915h_0+15\epsilon .
```
This controls each exterior orientation at the true returned product. It also controls the literal center-pivot baseline with the same exterior. [Signed thirty-slot transfer](setting-matched-variables-last-on-the-numbered-folded-sat-input.md#native-loss-after-the-earlier-pins)

For $`10^{10}\le a\le41{,}882{,}900{,}000`$, monotonicity bounds the reference from above at the right endpoint. The rational upper bound for the actual cost is 2.812385. Below $`10^{10}`$ the prior full-law result applies. For $`41{,}917{,}500{,}000\le a\le10^{11}`$, the left endpoint and a uniform error bound give a lower bound of 2.812526. At $`a\ge10^{11}`$, except on an event of probability at most $4/a$ we have $`K\ge a/2`$, and then $`\alpha K>b+g(t-1)`$. All levels are hot on this event, so the mean attenuation is at most $`24e^{-a/5}+5/t+4/a`$. This gives an actual lower bound of 2.817119. The numerical checker bounds $`24e^{-a/5}\le1200/a^2`$ and brackets $`\alpha`$ by the integer comparison $`2^{1403677}<7^{500000}<2^{1403678}`$. All strict cutoff comparisons use rational numbers. [Calculator](../experiments/optimized_pivot_prices_for_odd_sat_characters.py)

## Connected satisfiable sources attaining the two prices

For any fixed legal $u$ in the displayed schedule, the published necessary soundness bound gives $`u>50\cdot10^9`$. Take three cyclic parts $A,B,C$ of size $n=ku$. The $5n$ scopes are $`(A_i,B_{i+j},C_{i+2j})`$ for $`0\le j\le4`$. Every site has degree five, the triples are distinct, and shifts zero and one connect all sites. Choose $`5ka_*`$ all-positive rows, where $`a_*`$ is either integer in the first table. On every remaining clause negate one literal in the part selected by the sequence $A,A,B,B,C$ indexed by $j$. Each variable occurs negatively at most twice. The complement of the signed literal majority is zero in this frame, fails precisely the chosen positive clauses, and commutes with all variable signs and permutations. The all-one assignment satisfies every old clause. Thus this input-derived center realizes $`uv=a_*`$ on a growing family. The public operator accepts it as its old-word rule. [Repetition lower bound](a-wrong-left-dictator-defeats-every-odd-right-proof-on-a-satisfiable-sat-image.md) · [Original signed-word entry](../experiments/odd_right_characters_from_recovered_signed_sat_domains.py)

The old majority itself realizes either integer when $`u\ge5a_*/2`$ is legal. Use the same scopes, choose the prescribed all-positive rows within shifts zero and one, and make every remaining row all-negative. Every site then has at most two positive occurrences. The majority is zero and has the desired loss. Set every $`A_i=1`$ and every $`B_i=0`$ for an old satisfying assignment. The existing five-neighbor center with $`v\le3/160`$ also inherits the new sufficient band $`u(3/160)\le41{,}882{,}900{,}000`$ under the complete signed hypotheses. These examples price an identified right construction on its genuine compiled inventory. They leave the general acquisition of passing words on arbitrary satisfiable inputs open. [Five-neighbor center](four-signed-choices-for-five-distinct-neighbors-of-a-repeated-sat-pair.md)

## Literal fixed-exterior comparisons

The finite producer takes two copies of the connected 55-clause minority family, reversing all its old signs. Zero satisfies both copies. The computed minority is one everywhere. One all-negative clause in each copy gives a 49-point allowed domain and a seven-point odd support. The producer evaluates the corresponding signed exterior and separately keeps the center pivots. The reader receives the numbered microscopic clauses and the specified exterior, already in the received sign frame. It recovers the ordinary rows from the numbered private helpers, validates the complete reprint, optimizes every pivot, fills the private bits and scores both complete words. Only the fixed comparator gets the old pivot map. [Received scoring entry](../experiments/optimized_pivot_prices_for_odd_sat_characters.py) · [Two-printer fixtures and literal verifier](../experiments/check_fixed_and_optimized_odd_words_on_two_native_sat_prints.py)

| Received stars | Pivots | Bare / decorated clauses | Center-pivot costs | Optimized costs | Strict cutoff |
| --- | ---: | ---: | ---: | ---: | ---: |
| Sampled at $1/4$ | 126 | 71,820 / 94,500 | 360 / 360 | 311 / 311 | 354.375 |
| Sampled at $1/8$ | 126 | 71,820 / 94,500 | 248 / 248 | 243 / 243 | 354.375 |
| Sampled at $`2^{-25}`$ | 126 | 71,820 / 94,500 | 0 / 0 | 0 / 0 | 354.375 |
| Selected, bank zero counts 7 and 1 | 84 | 47,880 / 63,000 | 336 / 336 | 84 / 84 | 236.25 |
| Selected, bank zero counts 4 and 4 | 84 | 47,880 / 63,000 | 336 / 336 | 336 / 336 | 236.25 |
| Selected, 7 and 5, without sign partners | 42 | 23,940 / 31,500 | 294 / 42 | 210 / 42 | 118.125 |

The two 84-pivot streams have identical ordered unsigned addresses, identical pair XORs and eight equal pairs in every bank. In the skewed stream the eight consist of seven both-zero and one both-one in one bank, with the counts reversed in the other. In the balanced stream they split four and four. Complementing both queried masks of a slot changes both literal signs while preserving the mask difference. Every chosen difference uses either no optional flip or one allowable flip, hence has positive probability at each genuine schedule level. The prescribed multiplicities select particular records. They do not estimate how often those records occur in the complete weighted inventory. The unpaired control shows why the two orientation scores need separate literal checks on a selected stream.

For the sampled controls only $`2^{-25}`$ is an original schedule rate. The other two are finite stress rates. Each signed print switched the raw variables before shuffling its rows and rotating its literals. The checker proved coordinate-for-coordinate preservation of the emitted exterior, then rescored 48 full physical words across 3,104,640 literal clauses counted with repetition. The full-law bounds above use the actual dyadic weights and fine precision. An explicit complete mask-domain run for $`u\ge4`$ exceeds the recorded finite address space. [Materialization bound](bit-cost-and-wrong-divisors-of-the-public-signed-sat-count-reader.md)
