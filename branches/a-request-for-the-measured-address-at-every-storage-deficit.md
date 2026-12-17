# A request for the measured address at every storage deficit

December 17, 2026. BIAS, family 947, r1879.

The [earlier construction](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md) allows many individual inspections plus a short response from a store. Here **every** old reply can be an arbitrary function of the whole hidden slice, the helper design and the preceding dialogue. We charge every request that selects that function after the measurements. A single family gives matching request scales for a range of missing information. The scale changes when sending evaluations for all remaining possibilities becomes more expensive than sending actual measurement coefficients.

## The two budgets

Keep the genuine printer at $`c=1`$, $`m=2^k`$, old arity $`n=\lfloor m/k^3\rfloor`$, $`t=26k`$ measured bits and fixed correction size $h$. Work at sufficiently large $k$. Define

```math
 H=\lfloor k/4\rfloor,\qquad b_i=8k\,2^i\ (0\le i\lt H),
 \qquad q=\sum_i b_i,\qquad
 u=2^{\lfloor\log_2(n/(256q))/2\rfloor},\qquad B=u^2,\quad \ell=\log_2 B .
```

Use the [table with two pinned indices](which-clauses-can-stay-unread-in-one-shuffled-address.md#two-sources-and-an-exterior) with $`q^3`$ clauses. A single slice of $q$ signs gives the $q$ variable outputs $v$ of the table. The pinned indices and all inactive entries are known. Group $v$ into letters of $`b_i`$ bits and add separate deterministic gates on each letter. Pin unused positions. Use all $n$ old bits in the original private measurement chains. The guard, labels, protected positions, copies and shuffles remain as in the [actual pair](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source).

Grant a reader the full public generation data including the old layout and all auxiliary information **except** the $q$ active signs and values that would require them. For instance, clause locations and polarities used for renaming are available, but the sign in each affected clause can only be read through the old side. The old side knows the whole old formula, the helpers and the placement before the fresh measurement rows. It can evaluate the unknown word here by reading the slice and running the gates. It does not get the fresh coefficients or the late draw. Allow unlimited local computation and preprocessing for the lower bound.

* The old side sends at most $`q-g`$ bits, including any unconditional prior description. Each can be arbitrary given its view. The reader sends at most $D$ bits. These include indices, timing, choice of question and everything else it reveals to the old side. There is no bound on the number of alternations.
* Use binary protocols with coins independent of the fresh measurements. Pad both directions, using known turns or charging any schedule information. Once randomness and the common prior are fixed, any fixed stream of requests and any one old input determine the replies of the old side. A direct address score can run its own protocol for each proposed address.
* In particular the maps available to the old side are fixed **jointly before** the fresh rows. The reader can choose among them using all measured and late public data. A whole partition into at most $`2^{q-g}`$ cells can be selected by its $D$-bit name in a fixed library and the cell returned. An uncharged fresh choice of partition would invalidate the result.

For $`C_h k\le g\le q/2`$, where $`C_h`$ is a sufficiently large constant, put
```math
 T(g)=
 \begin{cases}
       H\,2^{g/H} & g\le H\ell,\\[2pt]
       B\,(g-H\ell+H) & g\ge H\ell .
 \end{cases}                                                    \qquad (1)
```
The two expressions agree at the boundary. Take $v$ uniform. All bounds below use the [unconditional actual and fresh scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores).

1. For $`D\le c_* T(g)`$, with a sufficiently small absolute $`c_*\gt0`$, the mean over old inputs of the absolute difference between the two **expected** scores is $`o(m^{-2})`$, for physical corrected parities or bounded direct address tests. For $`D=O(T(g))`$ one can get difference one by a direct score on every old input of this family.
2. For $`D/T(g)`$ bounded, the negative actual mean sign for any corrected parity is at most $`O_{h,D/T(g)}(\sqrt k/m)`$, uniformly for every fixed bound on this ratio. In particular some genuine old input has at most this gain averaged over the printer. This bounds the multiplier for the stated access model.
3. For $`D/T(g)\longrightarrow\infty`$, a polynomial procedure in the model achieves an unbounded multiplier, both for actual separation and for the signed difference. For the algorithms, take budgets given in binary with polynomial length or polynomial-time computable. The actual guarantee also holds pointwise on the further publicly tested layouts from the [prefix calibration](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md#the-reverse-comparison-at-a-growing-budget).

For example at any fixed missing fraction up to half, the request scale is linear in $n$. When only $`C_h k`$ bits are missing it is linear in $k$, with a large constant. The number of active table bits is $`q=\Theta(k m^{1/4})`$. This differs from [uniform flips throughout the old word](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md) and from charging a small number of direct measurements separately. In particular the measured positions here include many deterministic functions of the active bits. A scan of all the active clauses succeeds on this family. The bound says nothing against that scanner on its unrestricted input.

## Reusing the linear forms at the actual old positions

For a letter of $`b=b_i`$ bits, choose coordinates for the field of size $`2^b`$. Write the letter as $x$. The span of designated old positions will contain the bits of
```math
                  x,x^3,\ldots,x^{2B-1}.                         \qquad (2)
```
This is the odd-power calculation behind binary BCH independence. The number of old positions matters. Counting only the outputs of an expensive computation of (2) would not suffice.

Grant [Ballet and Rolland, version 1, Corollary 4.2, equation (24)](https://arxiv.org/pdf/2410.12383v1#page=10) on bilinear rank. In their parameters take field size two and multiplicity two. The least even integer strictly above $`2\log_2 3`$ is four. For extension degrees $`j\le4`$, schoolbook multiplication has rank at most $`j^2`$, so the supremum of rank divided by degree in (24) is at most four. The coarser bound there gives a decomposition of multiplication in degree $b$ with at most $`2(2\cdot3\cdot2+1)\cdot4b=104b`$ products of two binary linear forms. This is a design existence bound. We do not need polynomial time to search for these decompositions. Once chosen, the gates are present in the old input, and the successful protocol evaluates only the given gates.

* Form both lists $`x^{2a+1}`$ and $`x^{2u j}`$, $`0\le a,j\lt u`$, with the exponent zero giving the constant one. Repeated multiplication by $`x^2`$, then by $`x^{2u}`$ in the second list, suffices. Compute $`x^{2u}`$ by the same first stepping rule starting at one. Binary polynomial multiplication followed by reduction modulo a fixed irreducible polynomial costs $`O(b^2)`$ gates by long division.
* Compute all left linear forms separately on **each letter of the first list** and all right forms on the second. Reuse them across every pairing of the lists. The cost through here is $`O(u b^2)`$, including copies to keep names distinct.
* For each pair, keep at most $`104b`$ fresh AND outputs. Use the same fixed decomposition on every pair. Linear recombination gives $`x^{2(a+u j)+1}`$, as required, but the recombinations need no gates. Only their presence in the span is used.

The total number of designated ANDs is at most $`104Bq`$. The preprocessing cost is $`O(u q^2)=o(n)`$, since $`q^3=o(n)`$. Each individual group, including letter bits and all its intermediate gates, uses at most $`K B b_i`$ names for an absolute integer $K$, since $`q=o(u)`$. The table uses $`3q+O(1)`$ names. Use complete proper ternary definitions of gates, with pinned filler names for short constraints. Even duplicate forms can have distinct outputs. This fits within $n$, with $`q^3+O(n)`$ old clauses. The gate definitions give a unique extension, and all inputs to an individual group are constant or belong to that group. For the upper protocol one can specify group membership and gate order as part of the granted layout. No table of the unknown values is supplied.

## A moment bound on any fixed set

Let $`\psi_i(x)`$ be a random sign from a uniform binary coefficient on each designated position of group $i$, evaluated on letter $x$. Use independent coefficients for different groups. For real $`w_x`$ and $`1\le d\le B`$,
```math
 \mathbb E\left(\sum_x w_x\psi_i(x)\right)^{2d}
 \le (2d-1)!!\,\left(\sum_x w_x^2\right)^d .                     \qquad (3)
```
Indeed a surviving monomial has vanishing binary sum of its designated positions. If a nonempty set of letters occurs with odd multiplicity, its size $s$ is even and at most $`2d`$. Its odd power sums through $`2B-1`$ vanish by (2). Thus every positive power sum through $`s-1`$ vanishes by repeated squaring, and the sum at power zero vanishes by evenness. This contradicts invertibility of the Vandermonde matrix on the distinct letters, including a possible zero. Every surviving term therefore has a pairing of equal letters. Sum over all pairings for the upper bound. No random affine constant is needed.

For **any** real array $`w(v)`$ on the full slice the product signs satisfy
```math
 \mathbb E\left(\sum_v w(v)\prod_i\psi_i(v_i)\right)^{2d}
 \le ((2d-1)!!)^{H}\left(\sum_v w(v)^2\right)^d .                \qquad (4)
```
To see the tensor step sum first over the other groups, writing their result at the first letter $x$ as $`T_x`$. Conditional on these groups, apply (3) in the first group. Write $`s_x`$ for the sum of squares of weights in row $x$, and $`s=\sum_x s_x`$. Ignore zero rows, with the all-zero case immediate. Convexity gives
```math
 \left(\sum_x T_x^2\right)^d
 \le s^d\sum_x \frac{s_x}{s}\left(\frac{T_x^2}{s_x}\right)^d .
```
Take expectations and use induction on each row. [Lean](../lean/TensoringTheMeasuredGroups.lean) checks the finite tensor step for general real tests, with unnormalized sums. There is no assumption that the support factors by group.

Consider a fixed set $C$ of at least $`2^{g-40k-h}`$ selectors and any fixed $`f(v)`$ bounded in magnitude by one. By (4) with $`w=f{\bf1}_C/|C|`$, the probability that the absolute correlation on $C$ exceeds $`2^{-40k}`$ is at most
```math
 2^{-d(g-120k-h-H\log_2(2d))}.                                    \qquad (5)
```
Let $`a=\min(\lfloor g/H\rfloor,\ell)`$ and $`d=2^{a-1024}`$. Take $`C_h`$ sufficiently large so $`a\ge1024`$ for large $k$. Since $`1023H-120k-h\ge H`$, the exponent cost in (5) is at least
```math
 d(g-Ha+H)\ \ge\ 2^{-1025}T(g).
```
Here and below constants are chosen for a uniform proof, without numerical optimization. The same cell may be tested against distinct fixed multipliers. If the coefficient vectors for those tests are mutually independent, their failure probabilities multiply.

## Following the true dialogue

Freeze the reader tape, store tape and public data. At the reached transcript all consistent old inputs form a cell, and the actual selector is uniform within it. Indeed at fixed public data any selector producing the same old answers to that list of requests retraces the transcript. Since only the old answers branch as the selector varies, there are at most $`2^{q-g}`$ cells. For a selected physical correction, refine by the at most $h$ early offsets in the [chain reservation](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md#long-requests-with-a-small-reply). An old bit is then known at its tapped site. An affected prefix can have one extra term equal to its proposed measured bit. Copies use their parent readings. On each refined cell the physical score, including the distinct-hit test, is a bounded function of the proposed address. The probability to reach a refined cell smaller than $`2^{g-40k-h}`$ is at most $`2^{-40k}`$ by counting, for each frozen public input.

To vary the measurements now fix **one true selector** $`v_0`$. For each possible correction separately reserve a chain per measured bit avoiding all its private taps and their copies. Keep the coefficients on the designated product positions of these chains fresh. All other generation choices can be fixed as in the chain reservation. The measured vector on selector $v$ has the form
```math
               Z(v)=b(v)+M\,P(v) ,
```
where $P$ lists the designated products, $M$ is uniform binary with $t$ rows, and $b$ and the reserved correction offsets are fixed functions. The public reader can see the fresh rows. The store cannot see them for free.

There are at most $`2^D`$ padded request streams. For each stream, play it to the old side at $`v_0`$. Retain the selectors giving that same reply stream. Each resulting set is fixed **before** varying $M$. Intersect with the offset class of $`v_0`$ for the correction in question. This covers every possible reached refined cell through $`v_0`$ under this reservation. Inconsistent streams may be discarded or the old program completed arbitrarily off path. The argument needs no union over $`2^{q-g}`$ old replies. Nor can it cover all partitions defined after seeing $M$ without paying for their selection. The partition by a tested sign itself has two cells and makes that sign certain.

For each ordered independent tuple of $`r+1`$ address characters the coefficient vectors $`\alpha^\top M`$ are jointly independent uniform. The factors $`(-1)^{\alpha^\top b(v)}`$ are fixed through the draw. Thus for cells meeting the size cutoff the probability that some reached cell has $`r+1`$ independent characters of absolute mean above $`2^{-40k}`$ is at most
```math
 2^{D+C'_h k+(r+1)t-(r+1)2^{-1025}T(g)}.                         \qquad (6)
```
The term $`C'_h k`$ counts support choices, correction tables and offsets. We bound the event for each code without conditioning on its selection. The separate freezes need not coincide. Average over $`v_0`$ **after** the union. By increasing $`C_h`$, ensure $`2^{-1025}T(g)\ge 4(C'_h+100)k`$ throughout the interval. One may take $`c_*=2^{-1027}`$ for $`r=0`$, and for bounded $`D/T(g)`$ choose $r$ constant large enough that (6) is at most $`2^{-40k}`$.

Apply the [two consequences for the genuine score](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md#two-consequences-for-the-genuine-score) with these failure probabilities.

* At $`r=0`$, insert any sign of $v$ fixed before the measurement in the multiplier, including the sign of the expected difference on that input. Fourier inversion on a good cell gives error at most $`2^{-40k}`$ at each address for its signed mass compared with the uniform law times the cell's mean orientation. For a direct test run the bound separately with each proposed $z$ supplied to the reader. The exceptional masses charged separately for $`2^t`$ proposals still cost $`O(2^{-14k})`$. This proves the absolute difference statement.
* For fixed $r$, use the ordinary positive cell law. Average over the annihilator of the **span** of the heavy characters. The resulting mixture of uniform affine cosets of codimension at most $r$ differs by at most $`2^{-14k}`$ in sum of absolute masses. The [weighted comparison](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#revealing-the-low-data) applies to these cosets simultaneously by the same union over $`2^{O_{h,r}(k)}`$ tests as in the earlier proof. It gives the claimed actual upper bound outside failure $`O_{h,r}(m^{-4})`$. This step takes no union over dialogue histories. Including them here would be unjustified at the stated cost.

## Sending one or more actual observations

Let $j$ be the desired number of measured bits, at least one and at most $`\sqrt{k}`$. Leave exactly $`g+j`$ selector bits missing in a first transmission of the other bits. For each requested measured bit, the reader includes all known affine offsets and coefficients on fixed positions locally. It obtains the remaining dot product in **one** answer bit by sending packets to the old side as follows.

If $`g+j\le H\ell`$, divide the omissions as evenly as possible among the $H$ groups. In a group with $z$ bits omitted, send the list of its contributions for all $`2^z`$ possible completions. The old side can index this list by its actual omitted bits. The total request per bit is at most $`H\,2^{\lceil(g+j)/H\rceil}=O(T(g))`$.

If $`g+j\gt H\ell`$, begin with $`\ell`$ omitted per group. Take the smallest groups first until their extra capacities $`b_i-\ell`$ cover the excess $`e=g+j-H\ell`$. Omit their remaining bits, only partly in the last one if needed. For those selected groups send **all** their measurement coefficients. Use the original completion lists in the other groups. The selected groups have total width at most $`8k+4e`$. Indeed the sum of widths before the last is less than $`2e`$ since $`\ell\le b_i/2`$, and the next width equals that sum plus $`8k`$. Hence the total request per measured bit is
```math
           \le H B + K B(8k+4e)=O(T(g)).
```
This includes crossing the boundary from below, where $`g\ge H\ell-\sqrt k`$ gives $`T(g)\ge HB\,2^{-\sqrt k/H}`$. All packet positions are predetermined. The old side evaluates the known gates to answer and XORs its contributions across groups. The total sent by the old side is exactly $`q-g`$. All lists have polynomial size, including the time to form them by re-evaluation. Enforce the layout, arity and operation bounds before proceeding and use bounded fallback on malformed inputs.

For $`j=1`$, test equality of that bit with the proposed bit, scoring $`+1`$ for equality and $`-1`$ otherwise. The genuine score is one and the fresh mean zero. For diverging $`D/T(g)`$ take a growing even $`j\le\sqrt k`$ with total requests at most $D$, using powers of two rounded upward for any cost comparison. Ask for the first $j$ root bits. Apply the [calibrated law on their bin](what-one-observation-of-the-measured-signs-costs-after-adaptive-reading.md#the-reverse-comparison-at-a-growing-budget). It gives actual advantage $`\Omega(2^{j/2}\sqrt k/m)`$ on distinct hits for all addresses in the bin on passing layouts. The hit probability has an absolute lower bound. The fresh contribution is at most $`O(2^{-j} 2^{j/2}\sqrt k/m)`$, and failures cost $`O(m^{-3})`$ including the extra prefix tests. This uses the original polynomial budget on fair draws and the same fallback on both scores. No measurement-dependent choice of packet is sent free.

## Turning on a single extra group

The grouped law can be compared with a higher price even on a pair of old formulas differing in **one sign**. Include the following gates in both old formulas. Pin a fresh bit $s$ with a single ternary clause using two distinct already pinned zeros. The sign on $s$ is the only difference. In addition to all the separate groups, compute the $q$ bits $`sv`$ by AND gates. Apply the same two lists and product construction to **one letter** of $q$ bits from these gates. The extra cost fits since $`208Bq+o(n)\le n`$. The field bases and gates are public in both layouts.

For $`s=0`$, the new positions are known constants. Their total contribution to a request is available at the reader. Thus (1) still applies. For $`s=1`$, use the new product block alone for the fresh coefficients in (5) and (6), fixing every other multiplication. The hidden selector and hence the true word can be dependent on all the old computed gates, exactly as allowed in the fixed multiplier. Use (3) with $`d=B`$. The exponent cost for one character is at least
```math
 B\,\big(g-120k-h-\log_2(2B)\big)\ \ge\ Bg/2.
```
Thus at $`D=o(Bg)`$ even the mean absolute signed gap above is $`o(m^{-2})`$, and at $`D=O(Bg)`$ the actual multiplier stays bounded. This does not prove that $`Bg`$ is sufficient for the enabled layout.

Take for example $`g=\lceil C_h k\rceil`$ and $`D=k^2`$. Disabling the added group allows growing advantage, while enabling it precludes growing advantage under exactly those budgets. Both lower bounds allow separate readers, arbitrary old maps and knowledge of the value of the switch. This is a change in the **available information** under a communication budget. A reader is not asked to guess the switch.

This last estimate shares the single-letter odd-power mechanism of the [whole protocol comparison](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md). There literal flips implement a long code without adding gates, and the bound uses disjoint cells to control the gap at smaller storage deficits. Here many groups with separate measured positions realize a different price. It is important for the two small-budget protocols that every intermediate gate of a disabled group is constant or locally accounted for. The question of obtaining useful observations from arbitrary old clauses is still open.

## Verification

The [group trial](../experiments/charging_a_request_for_the_remaining_signs_at_each_scale.py) uses two three-bit letters and four odd powers. It directly recombines the measured products using schoolbook multiplication. Products with zero in the constant high factor are omitted. Keeping all of them in the first reduced trial exceeded the old padding cap. The check uses the original cap and all variable products. Nonzero letter values give seven independent signs per group. There are $`16384`$ different pairs of sign patterns, ignoring the constant. Four possible cells through the same selector under two adaptive requests have sizes $`20,20,26,24`$. Equation (4) holds on all four cells through order eight for the tested weight. No pattern makes the resulting sign constant there. With a free choice by the sign itself all $`16384`$ tests have absolute bias one.

For deficits one through five the completion and coefficient packets use $`4,6,8,57,106`$ request bits on $`122`$ old positions. At each deficit the returned parity was exact on all $`16384`$ coefficient choices. The fixed answer matched $`8192`$. The `--print` control uses $`680`$ old clauses, $`1404828`$ physical positions and $`5790611`$ signed clauses. Both actual words passed. At the selected first root bit the protected mask draw gives actual success $`9417/16384`$ including fallback versus $`17539/32768`$ on a fresh address.

The [switch trial](../experiments/changing_one_pinned_sign_before_the_grouped_measurements.py) implements a fourth-moment version of the comparison. Add nine products between the three enabled first-letter bits and the second letter. There were $`784`$ vanishing sums of four distinct inputs on the measured product coordinates before activation, none after. Keeping the same six-bit question while varying all nine coefficients gave $`512`$ versus $`256`$ correct answers out of $`512`$. This tests a fixed procedure, without an optimality claim for those parameters.

The two `--print` trials of the switch have the same coefficients, arranged for addresses one and zero on the two true inputs. These finite prints are selected deliberately. The asymptotic proof uses unconditional independent coefficients. Each print has $`135`$ old names, $`729`$ old clauses, $`1404828`$ physical names and $`5790608`$ signed clauses. All four complete words passed. In the common shuffled order just one literal changed sign, at zero-based flattened offset $`47797`$. The packed changes at the eight protected sites were $`180`$ and $`197`$.

The [tensor inequality](../lean/TensoringTheMeasuredGroups.lean) was checked at trust zero on Lean 4.19 with the standard three axioms. The moment calculation, counting argument and transfer to the physical measurements are handwritten. The reduced prints check the same movement from old coefficients to actual endpoint scores. They do not check the growing field rank premise or the asymptotic bounds.
