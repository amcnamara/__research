# How much common information an affine change can lose on the genuine pair

BIAS, r1878, December 17, 2026. I test a certificate of the [larger advantage](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md) using uniqueness. An affine operation may read either of the two proposed words or both. If its output differs from both genuine words, the output must incur a full unit of clause loss. Can this remove the competing addresses at low cost?

There is a distinction between changing a word reversibly and using the other word to cancel everything common. On some genuine prints **all** affine permutations of a word, even applied together with separate squared weights, still need stretched exponential coefficient cost to certify the larger constant. The obstruction tolerates losing a fixed fraction of the **old** length in directions of change. A map that cancels the common word completely can give a cheap certificate. For such a map the test of whether the obstruction still applies is exactly a list of ordinary verifications. These bounds concern the certificate only. They leave direct algorithms for the actual words open.

## What the identity may use

Take $c=1$, $`m=2^k`$, old length $`n=\lfloor m/k^3\rfloor`$ in the [full protected printer](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with the [additional public tests](one-public-parity-law-with-equal-gain-at-every-legal-address.md). Let $l$ be the entire printed arity, including copies. Fix the correction bound $h$. Write $P(A,B)$ for the probability of separation on candidate strings $A,B$ by **any one law** on the allowed cuts after the print is given. Every cut is a parity plus a Boolean correction on at most $h$ positions.

Write $L$ for the count of violated printed clauses on one word. For each binary affine map
```math
      T(A,B)=U A+V B+c',\qquad
      G_T(A,B)=L(T(A,B))-{\bf1}_{T(A,B)\notin\{A,B\}},
```
we have $`G_T\ge0`$ on the genuine ordered pairs. This does not penalize exchanging the two good words. Use the following identities of **real functions on the entire two-word cube**, writing $a$ for the absolute sum of ordinary Walsh coefficients.
```math
 \begin{aligned}
     P-\beta&=\sum_j p_j H_j + \sum_i q_i^2+\sum_T G_T f_T^2,\\[0pt]
     C&=\sum_j a(H_j)+\sum_i a(q_i)^2+\sum_T a(f_T)^2 .
 \end{aligned}                                                           \qquad (1)
```
There may be any finite number of terms, including repeated maps. The $`p_j`$ can be either copy of any original violation, or the indicator of $A=B$. Also grant the following true consequences. Either outer guard must be zero and the two old words must agree at each old position. Use their separate violation indicators if desired. They follow from the private contradiction and uniqueness of the old formula. The reader need not be able to recover their locations. No correct address or old word is given.

For each sufficiently large $k$ there are such prints and constants $`\gamma,\alpha\gt0`$ and $`C_h\lt\infty`$, independent of $k$, on which
```math
                  \beta\le\tfrac12+C_h\sqrt{k}/m
                                +2^{-\alpha\sqrt n}(1+C)                 \qquad (2)
```
when every map has
```math
                        \dim\ker(U+V)\le\gamma n .                         \qquad (3)
```
The dimension is measured on the full $l$ positions. The matrix $`U+V`$ is the response to a common displacement of the two inputs. In particular (3) includes every bijective affine update on one of the two strings. The sufficiency comparison allows any sufficiently large leading constant. A larger constant than $`C_h`$ would require $`2^{\Omega(\sqrt n)}`$ cost in (1). This is a coefficient bound, allowing coefficients of large bit length, and gives no unconditional circuit or time bound.

### A more precise test

In printer coordinates, for a proposed $`t=26k`$ bit measured answer $z$ and old word $w$, define the two full lifts
```math
                      A_z(w)=D w+d_z,\qquad B_z(w)=D w+e_z .              \qquad (4)
```
Set the outer guard, its private variables, the private gate outputs and the markers to zero. Keep all early measurement prefixes and their share additions as affine functions of $w$. At the interface use $z$ on the measured positions, replacing the last aggregate outputs if necessary. The suffix markers elsewhere are zero. All odd powers and their checks are fixed from here on. In the following protected chains only the power and suffix positions have nonzero coefficients. Consequently every later value is fixed, except for copies of earlier values. The two array readings give the two lifts. This defines them even if the proposed measurement is inconsistent, or one array reading is repeated. At consistent answers these assignments fulfill every clause except possibly old clauses. They have the same linear part independent of $z$. Arbitrary signing and reordering transport these formulas.

Write $E$ for the subspace spanned by the old coordinate directions of the separate inter-cluster product positions specified below, and $`d_*=\dim E`$. In place of (3) it suffices for each map to pass **either** of these tests.

* The common response retains rank at least $`d_*-\gamma n`$ on $`D E`$. This follows from (3) since $D$ includes the old word itself.
* The matrix $`(U+V)D`$ has rank at most $`\gamma\sqrt n`$, and no affine image $`T(A_z(w),B_z(w))`$ contains a satisfying printed word as $w$ varies over the whole old cube. Use both orderings and all $z$ in this test.

For rank $j$ in the second test an image list needs at most $`2^{t+1+j}`$ ordinary clause verifications given the layout and the map. This is polynomial for $`j=O(\log m)`$, per explicitly supplied map. We use only the existence of these images for the bound. A positive verification gives an actual word and its other reading by the layout. The intermediate ranks are not covered.

## Which stored products must survive

Use the [old-word construction](allowing-every-affine-permutation-in-the-old-address-test.md#what-the-old-formula-stores) at `f9ba053a8` with the following changes.

* Take the base with enough constant layers for [the weighted private test](charging-the-private-guard-after-an-affine-change.md) at $`\epsilon=1/256`$. The switch in this base is distinct from the outer guard. The base has $`r=\Theta(N)`$ bits $b$, with $N$ the number of logical sites.
* As there, $p$ pad groups of $M$ bits each form clusters of six. Take $`M=\Theta(\sqrt n)`$ with the required divisibility and small enough constant, then take $`r=\Theta(M)`$ with a sufficiently small constant. Use $u$ for the combined pads and $`W(b,u)`$ for the complete old extension, ignoring base checks and pad locks. Write $F$ for the ordinary graph of full products between groups and $H$ for the graph of within-cluster and reserved pairs. Use the same subspace tests on the reserved directed pairs. Require every graph homomorphism from $F$ into $`F\cup H`$ to be the identity, including the noninjective case.
* Take $E$ from the stored products for $F$ and the stored products on the reserved pairs. They are $`d_*=\Theta(M^2)`$ independent homogeneous squarefree quadratics on $u$. Each ordinary edge supplies $`M^2`$ distinct monomials. Each reserved arrow supplies $`M^2/2`$ independent products because the first factor runs through a basis of an annihilator of dimension $`M/2`$ and the second through all coordinates in the other group. No unordered pair is reused. The remaining old coordinates together span only $O(M)$ dimensions as functions of $b,u$. In particular the many XOR registers for the reserved bases are linear in the pads. The two banks in each cluster cost $O(M)$ positions by the linear total check length. This count does not charge one dimension for each unused pinned name.

**Existence of the graph.** Fix the maximum degree bound on $H$ first. Take $p$ sufficiently large and choose each available edge independently with probability one half. The [ordered-pair distinguishing condition](allowing-every-affine-permutation-in-the-old-address-test.md#two-finite-ingredients) still holds with high probability, by the same independent trials. In particular there are no isolated vertices. Every independent set of $F$ has size at most $`s=C_0\log p`$ with high probability for a large enough absolute constant. Use a union bound on subsets, since only a linear number of their pairs can belong to $H$. The fibers of any homomorphism to the loopless target must be independent.

Now test all maps with fibers of size at most $s$, without conditioning the graph. If $j$ vertices move, at least $`j(p/2-1)`$ unordered pairs move, counting collapsed pairs as moved and allowing transpositions. Omit pairs in $H$, pairs with equal images and pairs mapping into $H$. This loses $`O_H(js)`$ pairs since each moved pair has a moved endpoint. For each remaining moved pair draw an arrow to its image pair. Indegree is at most $`s^2`$ and outdegree at most one. Greedy selection gives $`\Omega(jp/s^2)`$ arrows with disjoint endpoints in this graph **of pairs**. Each violates containment independently with probability a quarter. The union bound over at most $`p^j`$ maps for each $j$ gives the claim. The stronger homomorphism requirement is used because the argument below no longer counts point preimages.

## A rank estimate on any dense set

Fix $b$ and let $S$ be a nonempty set of pad strings of density $\nu$. The rank lost by restricting the $`d_*`$ product functions to $S$, over the binary field, is at most
```math
                       2pM\log_{4/3}(1/\nu).                                \qquad (5)
```
Here is the elementary monomial argument. Evaluate all squarefree monomials on $S$ in order of increasing degree and then lexicographic order on the masks. Keep an evaluation column if independent of those already kept. The resulting set has size $`|S|`$ since point indicators are polynomials. If a monomial is discarded all its multiples are discarded. Multiply its reduction to earlier terms by the extra disjoint variables. A term overlapping an extra variable loses degree after Boolean reduction. An equal-degree term disjoint from the extras stays lexicographically earlier. Thus if the rank loss is $j$, at least $j$ quadratic monomials have been discarded. Indeed already on the subspace of homogeneous quadratics there are $j$ independent relations.

Among the discarded pairs choose a maximal matching with $a'$ pairs. Its endpoints cover all discarded pairs, so $`2pM a'\ge j`$. The kept monomials avoid containing both members of any of these pairs and therefore number at most $`2^{pM}(3/4)^{a'}`$. This proves (5).

Fix also the input answer $z$. On $`(A_z(W),B_z(W))`$, the coordinate functions of the affine output have span on $S$ of dimension at least
```math
                  d_*-\gamma n-2pM\log_{4/3}(1/\nu)-O(M)                   \qquad (6)
```
under the first rank test. Indeed its columns on $E$ give the stipulated rank, the restriction loses at most (5), and the other inputs and constant span only $O(M)$ dimensions.

Suppose now on $S$ that the output has correct old extensions and correct exterior, including guard zero, at one **fixed** output measurement and one fixed array choice. Its old word has the form $`W(b',u')`$. If a whole group of $u'$ is fixed on $S$, that group has an incident ordinary edge. All $`M^2`$ products of this edge together have dimension at most $M$. All other products together cost at most $`d_*-M^2`$. By (4), all other values cost only $O(M)$ more. Comparing with (6) gives
```math
                         \nu\le2^{-\rho_0 M}                                \qquad (7)
```
for an absolute $`\rho_0\gt0`$, taking $`\gamma n\le M^2/4`$ and $M$ large. This prices entire directions of common change, even though the output old positions alone could have a large kernel on the ambient physical cube.

## Nontrivial outputs with no failed extension

Here is the needed strengthening of the [old success estimate](allowing-every-affine-permutation-in-the-old-address-test.md#how-a-large-success-set-would-identify-all-pad-groups). Fix $b,z$ and the output measurement and array choice. For uniform pads, the probability of **correct output extensions and exterior with guard zero and a changed old word** is at most $`2^{-\eta M}`$ for an absolute $`\eta\gt0`$, whenever the first rank test holds. Input measurement consistency may also be imposed.

Use the [fixed-change and affine-fiber counts](allowing-every-affine-permutation-in-the-old-address-test.md#two-counts-on-correctly-stored-words) there. They apply to the projected output old positions since these are affine on the whole input old word by (4). Denote the fixed-change exponent by $\rho$. Take $`0\lt\tau\lt1/512`$ sufficiently small, then $\eta$ sufficiently small, with
```math
 \begin{aligned}
   2^p(3\eta+128\tau)&\lt\rho_0,\quad
   2^p(3\eta+(128+p)\tau)+\eta\lt\rho,\\[0pt]
   4\eta&\lt(\tau/2)\log_2(4/3),\qquad r\le\eta M .
 \end{aligned}                                                               \qquad (8)
```
The last condition is a choice of base size. All constants in the rank comparison can be fixed before shrinking the base fraction.

Suppose the claimed bound fails. The new pad groups, read directly from the output, are affine on each input group line. At each success mark $`i\to j`$ for rank at least $`a'=\lceil\tau M\rceil`$ from varying group $i$ alone into new group $j$. Freeze all marks on a set of unconditional density at least $`2^{-2\eta M}`$ since their number of patterns depends only on $p$.

* If a target has no incoming mark, its values on each axis line meeting the set number at most $`2^{\tau M}`$. By the [label count](allowing-every-affine-permutation-in-the-old-address-test.md#keeping-a-fixed-label-on-a-dense-set) some fixed target value has unconditional density at least $`2^{-2^p(2\eta+\tau)M}`$, contradicting (7).
* For an edge between two targets in $F$, **any** choices of their marked sources must be distinct and adjacent in $`F\cup H`$. Otherwise the source word is jointly affine on the fiber varying those groups, including the case of a single source. On each such fiber meeting the frozen set the two families each have rank at least $a'$. The required products on this edge then agree on at most a fraction $`(3/4)^{\lfloor a'/2\rfloor}`$, by the affine-fiber count. This contradicts the density by (8). Thus choosing one incoming source at each target gives a homomorphism, necessarily the identity. Every diagonal is marked and no off-diagonal is marked.
* Write $`A_i`$ for the linear part from group $i$ into the same new group on its axis line. For each outgoing reserved arrow with subspace $K$, remove points at which $`\dim((A_i K+K)/K)\ge a'`$. The source word is affine jointly along $K$ in group $i$ and the whole group at the other end of this arrow. On each such fiber containing a removed point the two required families have rank at least $a'$, by the quotient condition and the diagonal mark. Thus this costs at most the preceding affine-fiber bound per arrow.
* The [subspace estimate](allowing-every-affine-permutation-in-the-old-address-test.md#two-finite-ingredients) now gives rank less than $`128\tau M`$ for $`A_i`$ or $`A_i-I`$. Freeze the choices, keeping a set of density at least $`2^{-3\eta M}`$ by (8). In the first case the corresponding target takes at most $`2^{128\tau M}`$ values on every axis, including off-diagonal axes by the marks. The label count and (7) give another contradiction.

Every displacement $`u'+u`$ therefore takes at most $`2^{(128+p)\tau M}`$ values on each axis line meeting the set. The label count gives one displacement with mass at least $`2^{-2^p(3\eta+(128+p)\tau)M}`$. Also fix the new base at cost at most $`2^r`$. Either it or the displacement must change because the old extension is unique on the given base and pads. The resulting mass contradicts the fixed-change count by (8). This proves the success estimate.

## Signed weights on the actual print

Let $`\Lambda(F')=\mathbb E_u\mu_b F'(W(b,u))`$ with the base functional from the weighted private test. It is normalized, supported at the inner switch one, and has point weights of Euclidean norm $`O(2^{-pM/2})`$. Indeed the pads and base are retained and the base point weights have Euclidean norm at most one by bounded character means and Parseval. Use the [base bounds](allowing-every-affine-permutation-in-the-old-address-test.md#what-the-old-formula-stores), in particular
```math
 \|\mu\|_1\le 2^{r/2},\qquad
 \big|\mu(p_j H')\big|\le e^{-\Omega(r)} a(H'),\qquad
 \mu(I f^2)\ge-e^{-\Omega(r)}a(f)^2,                                  \qquad (9)
```
where $`p_j`$ here denotes a base violation, and $I$ may specify a conjunction of binary quadratic equations each of polar rank at most two. Use [the estimate for a single restricted square](one-ball-of-quadratic-signs-until-the-first-failed-check.md#the-estimate). An indicator of any affine system has Walsh cost at most one, since it is zero or an average of signed characters.

Take the genuine independent uniform affine measurements $Q$ on $`(1,w)`$, including the separate physical shares. For each $z$ set $`I_z(w)={\bf1}_{Q(1,w)=z}`$. By pairwise independence at distinct old strings,
```math
               \mathbb E_Q(2^t\Lambda(I_z)-1)^2
                      =(2^t-1)\|\Lambda\|_2^2 .
```
The norm on the right is on point weights. Thus with probability tending to one, simultaneously for all $`2^t`$ measured answers, $`2^t\Lambda(I_z)=1+e_z'`$ with $`|e_z'|\le2^{-\Omega(M)}`$. Use this good choice of early measurements. At each answer with two distinct readings use the normalized signed functional
```math
              \mathcal E_z(J)=
           \frac{\Lambda(I_z(w)J(A_z(w),B_z(w)))}{\Lambda(I_z)} .         \qquad (10)
```
The denominator costs only a polynomial. It concerns the signed law, not the fraction of old solutions. Only one answer is genuine.

**The cut law.** Use the [simultaneous cut estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate) averaging once over the $`2^{26k}`$ measured addresses with $`2^{24k}`$ per field element. Here is why the same comparison applies despite the signs in (10). For each support of a correction, at each measured answer the joint law on at most $`2h`$ early readings is nonnegative up to an additive $`e^{-\Omega(M)}`$ per entry. At fixed pads, the early bits in (4) are affine in the base. Intersect their prescribed values and the measurement with the weight using (9) and normalize as in (10). The entries sum to one. Clip the negative entries and renormalize, at total error $`O_h(e^{-\Omega(M)})`$. This can be done separately per support, **before** choosing the late polynomials. Copies of early positions stay early.

The ordinary parity on common positions cancels. The resulting conditional correction sign, averaged over this clipped table at the point in question, is bounded by one and equals one if no visible array hit changes a tapped cell. It still has just the visible dependence of the cited comparison. The private table does not depend on any late coefficient and adds no union over its possible entries. Thus that estimate and the [normalization on surviving readings](when-one-parity-law-has-to-serve-all-the-surviving-addresses.md#one-fixed-law-of-addresses) give a choice of late data meeting the public checks and the genuine promise. On averaging (10) uniformly over measured answers with nonzero endpoints and distinct hits, for every allowed cut simultaneously,
```math
                            \mathcal E(P)\le
           \tfrac12+C_h\sqrt k/m+2^{-\Omega(M)} .                        \qquad (11)
```
The estimate therefore holds for any mixture chosen on this print. No clipped table is used to test the algebraic identity.

The indicator of coincident words and the extra guard and equality violations vanish under (10), even after multiplication. So do all original violations except base violations. Indeed the measurement is consistent, the outer guard is zero, the two choices are genuine readings of the formal array, and the inner switch is one on the support so all pad locks hold. By (9), multipliers of base violations cost at most $`2^{-\Omega(M)}a(H_j)`$, since conditioning at fixed pads only intersects an affine event and divides by the denominator in (10). Ordinary squares cost the analogous error with $`a(q_i)^2`$. Pullback by any affine map cannot increase Walsh mass.

## Charging an affine update of the full word

First take a map passing the first rank test. For (10) restrict to the measurement event, and write $Y$ for the single output of $T$. At fixed input pads all its bits are affine in the base, including private outputs. We must bound the possible negative contribution of
```math
                   f_T^2\left(L(Y)-{\bf1}_{Y\notin\{A,B\}}\right).
```
On any affine cell it suffices to charge $`L(Y)-1`$ if we can. Adding back the indicators of equality with $A$ or $B$ costs only the error from (9), since the two input words are distinct on the event.

**Changed guard one.** Choose the private core with the additional ordinary violation fraction in the [weighted private comparison](charging-the-private-guard-after-an-affine-change.md#the-changed-outer-guard). That comparison charges $`L(Y)-1`$, including the actual helper gates. This is the point where an ordinary minimum loss argument would be invalid under the signed functional. Both the measurement and the changed guard are affine conditions at fixed pads and can be included in the squared root.

**Changed guard zero.** Use polynomially many disjoint affine cells to check the output exterior, leaving its old positions free. Here and below a first failure is charged by identifying an actual printed violation, refining by the constantly many gate and padding signs when needed.

1. Check every private variable and marker is zero and each guard helper agrees. A nonzero variable or marker breaks the printed implication, and a wrong helper breaks its gate. Check the unused pins.
2. Compute the expected shares and their additions as affine functions of the output old positions. Check first disagreement in order, including endpoints. Partition by the $`2^t`$ possible correct measured answers. All power values, redundant tests and later computations are now fixed, because the later chains have zero coefficients on the other early positions. Check successive values in gate order and every copy from its parent, keeping the actual old positions themselves exempt from these tests.
3. A cell of the array with zero change is constrained to the base reading. If there is a changing cell, branch on one such value. Every other changing cell has a fixed required parity with it by the [pair clauses](../experiments/hidden_symmetric_words_on_a_public_noise_table.py). A first mismatch violates one of these rows. If none changes only the fixed reading is possible.

In each failure cell subtract the identified unit from $L(Y)$ and count all other violations separately. Each is an affine setting indicator, after fixing pads. Thus (9) gives the desired error. This partition works on arbitrary output strings. It does not need the answer to be admissible in the late-data comparison.

On a surviving exterior cell let $J$ count failures of old **extension** gates, including pins for unused old positions, and let $L'$ count all remaining output violations. The original input old word is correctly extended. On the input measurement event we therefore have the identity
```math
          G_T=L'+(J-1)_+ -
             {\bf1}_{J=0,\ \text{output old word differs}} .              \qquad (12)
```
Indeed if the old word stays unchanged, the same measured answer and the two allowed readings exhaust the possible outputs. If any extension fails or the old word changes, neither input word is the output.

At fixed pads use (9) on $L'$ and the [first-failure identity](one-ball-of-quadratic-signs-until-the-first-failed-check.md#use-on-the-signed-comparison) on $`(J-1)_+`$. Each check is one XOR or AND equation or pin, represented at unit failure cost. Thus the indicators for a first failure and a specified later failure each require just a conjunction of equations of polar rank at most two apiece. Intersect the cell and measurement too. All these errors together, after the polynomial cost of normalization, are $`2^{-\Omega(M)} a(f_T)^2`$.

For the subtraction instead fix the base and average the pads. The success estimate applies to the event in (12) at this specific output measurement and array choice. There are only polynomially many cells. The total absolute cost of the subtraction is at most
```math
            \mathrm{poly}(m)\,2^{r/2-\eta M}a(f_T)^2
                      \le 2^{-\Omega(M)}a(f_T)^2
```
using (8), (9) and $`\|f_T\|_\infty\le a(f_T)`$. This argument requires neither independence of the proposals nor nonnegative weights on the base.

**Small common rank.** For a map passing the second test, at each answer partition by the actual output in the indicated image. Every part is affine at fixed pads. Each output has at least one known violation by the test. Charge it exactly as on the exterior failure cells. The extra factor at most $`2^{\gamma\sqrt n}`$ is absorbed by decreasing $\gamma$ after the choice of layers and sizes. No counting on a singular image of the product space is being assumed.

Apply $\mathcal E$ to (1) and use (11) and the three estimates. This gives (2). The order is one print, then **all** laws and identities on it, even ones chosen knowing the layout. Affine labels, lift constants and supports may depend arbitrarily on this print. No union bound over maps or certificates is required, since the estimates apply to every term with its own charged coefficient.

## Two ways to escape the test

Both examples use the granted input consequences and certify $`\beta=1`$ for a single differing coordinate. The first works on any print of this grammar given its two words. The second uses the special stored extension, with no satisfying word in the image of any of the chosen maps.

**Canceling both inputs.** Write $x,y$ for the distinct genuine printed words. Take $P$ to be the test of one coordinate separating them. Partition the cube by the first violated granted consequence concerning the guards and old agreement, then by the exterior check on each input as above. On any failed cell $I$ the contribution $`I(P-1)`$ is the identified violation times that same function. This has bounded Walsh cost. If the words coincide use the corresponding granted indicator. On remaining cells, equality of the old positions yields a common measurement. The difference $`d=A+B`$ is fixed by the two array readings.

Only cells with $P=0$ need to be covered. Here $`d\ne x+y`$. Use $`T_c(A,B)=A+B+d+c`$ for each of $`c=x,y`$. The change $`(A,B)\mapsto(A,T_c(A,B))`$ is even an affine permutation of the joint cube. On this cell its second output is the constant $c$, so $`G_{T_c}=-e_c`$ with $`e_c={\bf1}_{c\notin\{A,B\}}`$. At least one constant is absent. Therefore
```math
              -I=G_{T_x}I^2+G_{T_y}I^2+(I e_x e_y)^2 .                 \qquad (13)
```
These indicators have bounded Walsh cost by products of complements of affine events. There are only polynomially many cells. This operation is invertible in either input while keeping the other fixed. It loses **all** common directions. The second rank test would catch its genuine outputs by checking the corresponding constant lists.

**Resetting the pads at rank $r$.** Now use only the first input. Fix two distinct nonzero pad vectors whose first bits differ. On the inner switch-one event choose the vector $v$ opposite the first pad bit in that input. Keep just the base $b$ and send
```math
                      A\longmapsto A_{z'}(W(b,v))
```
using a partition by the measured answer $`z'=Q(1,W(b,v))`$. At fixed $v,z'$ this map is affine, including the extension and the full exterior. Its common rank on (4) is exactly $r$, since the base coordinates are retained. No string anywhere in its image solves the printed formula. The true pad vector is zero. The maps themselves do not use a true endpoint.

On these cells require old agreement between inputs, charging any first failure as above. The output differs from both inputs at the first pad. By construction its only losses are the original base violations of $A$, because the pads are unlocked and the answer is consistent. Consequently
```math
                  G_T=\sum_{j\ \text{base}}p_j(A)-1 .
```
Intersect with $P=0$ and multiply by the square of the cell indicator. Subtract the individual violations in (1) with the corresponding signed multipliers. This proves the required negative unit on that cell. On the inner switch-zero event require both inputs to pass the granted rows. In order, check the base clamps and pad locks, then the affine equations of the extension, then the ANDs and the exterior. The affine checks can be tested directly in any order. Passing all of them fixes their variables uniquely at the clamped inputs, even for a code specified by parity checks. The remaining products are fixed successively by their gates. Hence these too are first failures on polynomially many affine cells. On passing everything the distinct inputs are the genuine pair and $P=1$.

This gives polynomial cost for the same perfect cut on the adverse family. The small-rank threshold in the second test cannot extend past order $`\sqrt n`$ just by demanding that every image avoid solutions. More simply, with the layout one can directly complete the clamped setting and read a differing diagonal. None of these observations obtains an actual word from an arbitrary uniquely satisfiable old formula.

## Checks and boundary of the argument

At `0bf6db37c` the [graph and monomial control](../experiments/rank_of_the_products_on_a_successful_pad_fiber.py) tried two fifteen-vertex examples with one reserved pair. Both pass the ordered-pair and permutation checks. One still maps into just five vertices. Only the other passes the new homomorphism test. Across all 65,535 nonempty subsets of the four-bit cube, 39,167 lost product rank. The disjoint-pair count was tight with positive loss in 330 cases.

Run the [two full signed controls](../experiments/affine_updates_of_two_genuine_measured_words.py) with `--full`. Each reduced print has 1,740,700 positions and 7,133,859 proper clauses. The true measured answers are 14 and 15. Each signed test scored both genuine words and 64 formal words, two at every proposed answer, before and after a triangular affine change adding the first old bit (one on all tested inputs) into the outer guard and six live pad bits to private variables. With helper and alias updates, this added one to five losses on each word. Before the change the two genuine words had no losses, the other words one each. The same parity of diagonal positions under transport read one and zero. A chosen true separating diagonal missed 20 and four of the 32 formal pairs respectively. The check tested (13) on the missed cases, including verification of both constants against the signed clauses. A separate enumeration gave 672 cases each with one or both constants absent.

At `b1ad15386` the [reset control](../experiments/affine_restrictions_missing_both_genuine_words.py) with `--full` tested both signed layouts again. Each had 64 maps from two pad choices and 32 prescribed readings. All sixteen images of each rank-four map failed at least one clause. The 1,024 settings in each test had losses one to ten, exactly the sum of base, lock and measured-answer disagreements. There were 32 consistent answers across all maps and settings per layout. The two genuine words again passed. Neither the small graph nor its short codes stand in for the asymptotic properties.

[Lean 4.19](../lean/ProductsOnASuccessfulPadFiber.lean) checks the disjoint-pair density count, the signed second moment from pairwise independence, and the absent-constant identity at trust zero with the standard axioms. The graph and monomial arguments, signed mixture, cells, maps and transfer are handwritten. This comparison shows where two methods of using proposed affine updates diverge. It leaves open how to obtain a sufficient actual advantage on every required old input or to rule it out even for an algorithm using direct verified search.
