# Which adaptive questions survive all pruning at a proposed address?

December 17, 2026. BIAS, family 947, r1876. Working proof.

A first test may miss a contradiction that appears only after conditioning, or only when the answer sets from several tests must coexist. Here is a stronger restriction on the [signed comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). Use the same unique planted old inputs with the guard set to zero, or with its private contradiction removed and its markers set to zero.

**There is one real positive moment table whose ordinary conditional tables realize exactly the surviving histories.** For each history the positive table can be matched by a signed integer table of the same kernel and supports. The integer test can use equations obtained at other histories. Arbitrary deletion rounds, returning equations from both branches, and the polynomial identity rule for the matched tables still leave the same exact decision. One can ask adaptive questions, including nonlinear functions given by small parity decision trees.

This extends the [joint table test](what-the-positive-and-integer-address-tables-can-imply-together.md), using the distinction in [the parity pruning proof](pruning-a-parity-table-on-the-two-actual-words-in-several-fields.md) between support after a pin and truth of the predicate on a global solution. For the usual iteration of singleton deletions see [*Toward a Uniform Algorithm and Uniform Reduction for Constraint Problems*, page 2](https://arxiv.org/pdf/2604.06335v1#page=2). We charge total path length here. There can be many more questions across the different paths.

There is a useful consequence for the actual prefixes. Observe old bits and private prefixes, adaptively after seeing the whole print. On each path leave at least one unobserved raw chain of each aggregate. For a bounded score depending on the proposal only through the surviving answer sets, the signed difference is exponentially small. A more general estimate below allows every chain to be touched, subject to a condition on the remaining suffixes. A gate that directly outputs the proposed address does not meet this condition.

## The proof and its budget

Use $N$ old letters as in the [affine question test](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#source-and-rules). Fix the vocabulary and its interpretation across the histories of a calculation. For large $N$ put
```math
 K=\lfloor N^{1/25}\rfloor,\qquad
 e=\lfloor N^{29/100}\rfloor,\qquad
 d=\lfloor N^{7/20}\rfloor.
```
Use the actual printed names, including all helpers, and any chosen intermediate affine names. Call these the primitive names. Any extra affine definition can use the original names and earlier affine definitions. Add Boolean outputs of decision trees of depth at most $K$, whose queries are primitive names or their negations. An arbitrary affine query can use its own primitive name. The definition of a tree requires the indicated output on each path. Count at most $`2^K`$ total names. Redundant node names for subtrees can be included within that count. The chosen trees may depend on the complete printed input.

A history $H$ is a conjunction of requirements on primitive names at cost one each and tree outputs at cost the depth of each tree. Constant trees can be removed. Use all histories of cost at most $K$. Denote the indicator by $`I_H`$. The empty one gives the root. Lines at a history hold under those requirements.

* Use the arithmetic and field rules of [the arbitrary precision test](why-higher-powers-of-two-still-lose-the-measured-address.md#exact-scope) of degree and local width $e$, including the local joint semantics and square deletion. At the root keep the unrestricted joint rule on all old quadratic premises and all characteristic-two quadratic premises on primitive names. At other histories use the local and table rules. The unrestricted rule is not applied to premises obtained only under a conditioning event.
* Pass lines to extensions. Return the same conclusion from two complementary extensions. One can also impose $`I_H f=0`$ at any node for an equation $`f=0`$ at $H$ whenever the product fits. In particular one may exclude impossible histories throughout the calculation. Allow the following matched-table rule at each node.

Use one real table $P$ through degree $`e+2K`$, mass one and positive semidefinite through half its degree, obeying the initial real equations and their multiples in budget. For every $H$ with $`P(I_H)\gt0`$ take
```math
                   P_H(f)=P(I_H f)/P(I_H)
                         \quad(\deg f\le e).
```
Require a signed integer table $`Z_H`$ of mass one through degree $e$ matching its moment kernel and supports on tests of up to $`\lfloor e/2\rfloor`$ named positions. Impose all current lines as in [the joint table rule](what-the-positive-and-integer-address-tables-can-imply-together.md#the-rule). This includes their indicated products with room. At each such node also impose every $`I_G f`$ coming from a line at any other node $G$, with products in budget. As before the real table takes the exact real lines, the signed table all indicated fields and moduli. Signed entries can be negative. There is no division of an integer entry by the mass of a branch.

To infer at $H$, use all such packages with $`P(I_H)\gt0`$. If none exist, reject the history. Any polynomial identity on $`P_H,Z_H`$ holding for every such package may be imposed on words at that node, exactly as in the joint table rule with weighted degree at most $e$. This includes modular polynomial identities on $`Z_H`$. Repeat with newly derived lines. This is sound by using the point mass of any true word realizing $H$ for all its positive branches.

## Exact decision

For each requested tree output choose a path giving that output. Combine the paths into at most $K$ primitive requirements. At a fixed proposal, substituting the supplied constants and unfolding the affine definitions turns these requirements into questions on the old bits. Run the [held-letter test (1)](which-affine-questions-on-the-old-letters-can-change-with-the-address.md#a-small-test-before-the-private-changes) with those requirements. Call a history live if **at least one** path choice passes. In particular this is a test of joint feasibility as seen by the indicated algebraic systems. It is not satisfiability of the whole old input with those requirements.

If no path passes, the proof can reject. For each path tuple separately derive that its indicator is zero. Indeed the held-letter refutation can leave the primitive answers open and infer the exclusion by local semantic transfer on its small set. It costs $`O((K+R)N^{1/5})=o(e)`$ positions with $R$ raw rows. The equations equating each output to the sum of its accepting path indicators follow by multiplying by individual path indicators and summing. Their sum over all paths is identically one on the Boolean cube of primitive names. Substituting them in the history indicator costs at most $`O(K)`$ degree. Expand into the path tuples and add the exclusions. This proves the upper direction.


## One induction on all histories

Replace a tree output by its sum of accepting path indicators on primitive names. A line of degree $j$ now costs at most $Kj$ in primitive degree. A history costs at most $K$ in total. In particular $`4K(e+2K+1)\lt d`$ for large $N$.

Take a separate base construction at degree $d$ for **each** live history, with one successful choice of paths through it. Apply the [integer and positive construction](what-the-positive-and-integer-address-tables-can-imply-together.md#simultaneously-testing-all-linear-conditions) to the primitive names, fixing its path answers. Use indices $`i\in I`$ for these constructions, $`P_i`$ for their positive tables and $`\mathcal L_i`$ for their signed lattices. Each such table realizes its own path with mass one, including after multiplying the path equations by other expressions within budget. All mentions of tree outputs at this level mean their primitive expressions.

Maintain this assertion at **every** history $H$. For each line $f$ there, $`I_H f`$ has the base invariant in **every** construction $i$. Equivalently it is annihilated in the appropriate ring or field by every evaluation in every $`\mathcal L_i`$. This equivalence includes exact real lines. It gives annihilation of exact real lines by every $`P_i`$ as well. It permits multiplication by primitive polynomials with room at the base cost. In particular we need never change the private choices during the induction.

Initial and defining equations obey the assertion. The history requirements hold after multiplication by the indicator. Arithmetic and passing an equation to an extension use ordinary multiplication in the base argument. Returning from both branches adds the two indicators. If a sum of squares vanishes at $H$, use $`I_H^2=I_H`$ to drop the squares of the individually guarded parents. For local semantic transfer choose paths for the history and all participating names, using at most $`K(e+1)`$ primitive names. Multiply each premise by that path indicator. If a premise fails under the corresponding answers, the result is a nonzero constant times the indicator. Even for a nonunit constant this forces the indicator to vanish by local semantic transfer on the primitive names. Sum across path choices to obtain the guarded conclusion. At the root the allowed unrestricted quadratic premises are on the primitive alphabet where that rule was proved. The conclusion may acquire a factor $K$ in its degree after substitution. This fits. These arguments use preservation of the base invariant under the rules, without needing to bound the number of repeated calls.

## Moving the mass without dividing the integers

For the joint step take $P$ to be the average of all $`P_i`$, after substituting tree outputs. Its larger degree fits beneath $d$. Its conditional tables are positive since $`I_H`$ is idempotent and there is room to multiply each side of the moment matrix by it. Each live history has positive mass by its own path. Every other one has zero by the exclusion argument, which did not need the table step. Thus $P$ has the desired support, and the same holds under a positive history whenever the combined history fits. In particular every current equation required on the real side holds conditionally. Multiply its guarded form by the conditioning indicator before using the base invariant.

For each live $H$ fix one signed anchor $W_H$ from its own base lattice. Use a full affine lattice $`\mathcal A_H`$ generated by this anchor and the following mass-one evaluations, over every $i$ and $`Z\in\mathcal L_i`$:
```math
                   f\longmapsto Z(I_H f)+(1-Z(I_H))W_H(f).          \qquad (1)
```
Here “full affine lattice” means all integer combinations with coefficient sum one. No rank assumption is involved. These evaluations remain integral and annihilate exactly the required lines in their respective senses. Indeed the first term uses the inductive assertion, and the anchor permits inserting $`I_H`$ in its evaluation.

For any line $f$ in the local degree budget, annihilation by all of $`\mathcal A_H`$ implies the base assertion for $`I_H f`$, by subtracting the anchor term and using the linear tests of the base proof. We will need the same observation for integrality. If $`f_i`$ are rational expressions of positive charged weights $`w_i`$ in this alphabet with integral evaluations everywhere on $`\mathcal A_H`$, then $`I_H f_i`$ give integral evaluations on every base lattice. This follows from (1), since $`Z(I_H)`$ is an integer. Their primitive costs are at most $`K(w_i+1)\le2K w_i`$. Now apply the [base binomial test (2)](what-the-positive-and-integer-address-tables-can-imply-together.md#divided-products-are-integral-on-the-lattice) to those guarded expressions. In a product of positive total order, replacing each argument by its guarded version gives precisely the original binomial product times $`I_H`$. Indeed the binomial at zero of every positive order is zero. Hence each such product of weight at most $e$ evaluates integrally on the whole of $`\mathcal A_H`$, also for the anchor by its own path. Order zero is immediate.


## Preserving the ordinary conditional relation

Every $`Z'\in\mathcal A_H`$ can be considered on root expressions as well, by (1) on the larger primitive budget. Fix any one such representation. Its mass is one and it is supported on $H$ in the sense $`Z'(I_H f)=Z'(f)`$ throughout the needed range. Fix another live history $G$. Suppose a polynomial $g$ belongs to the moment kernel of $`P_G`$. Then
```math
          0=P(I_G g^2)=\frac{1}{|I|}\sum_{i\in I} P_i((I_G g)^2).
```
Each summand is nonnegative, so each is zero. Thus the exact class vectors of $`I_G g`$ vanish in each construction. Multiply by $`I_H`$ and every other factor needed in a moment matrix entry. Formula (1) shows that the signed form $`(f,g)\mapsto Z'(I_G fg)`$ kills this kernel. The same proof with the empty history works at the larger root degree. All used products fit by the earlier slack. For a dead history the indicator is annihilated even with these products by the direct exclusion and its available multiplication.

It follows that for sufficiently small real $t$ we may replace the positive root by
```math
                            (1-t)P+tZ'.                              \qquad (2)
```
For each live history the unnormalized conditional matrix still kills its old kernel and remains positive definite on the complement. Each live mass stays positive. There are only finitely many histories. The dead masses stay zero. Every real equation required in each conditional table still holds because the guarded form can also be multiplied by $`I_G I_H`$ when testing (1). After normalizing, the kernels, small event supports and all these equations are unchanged.

Separately, at each live $G$ take a member $`Z_G^*`$ of $`\mathcal A_G`$, using $Z'$ at $H$. Extrapolate through the **original** $`P_G`$:
```math
                      Z_G^*+nB(P_G-Z_G^*).
```
Use sufficiently divisible positive $B$ and large positive integer $n$. This gives a signed table with the same kernel and supports as $`P_G`$ and hence also as the conditional of (2). The nonzero minor argument and the factor clearing all congruences are [the same as at one node](what-the-positive-and-integer-address-tables-can-imply-together.md#matching-the-positive-kernel). For clarity, the additional factors needed for $`B P_G`$ come from the finitely many rational averages and nonzero conditioning masses. Each $`P_i`$ is applied to the **guarded** required lines, possibly with additional multipliers. The base change of kernels and the fixed isolation factor therefore still clear their coefficients simultaneously. We may also include any desired test modulus in $B$.

These are feasible simultaneous packages. A real polynomial identity imposed at $H$ holds on all these packages. Clear the denominator coming from the mass at $H$ in (2). The resulting polynomial in $t$ vanishes on an interval, hence at one, where the conditioning mass equals one and the conditional evaluation is $Z'$. Varying the integer progression and specializing it to zero as well gives the diagonal identity on $Z'$. A congruence on the signed table transfers by taking $B$ divisible by its modulus. This works for every $`Z'\in\mathcal A_H`$.

Apply the [triangular binomial argument](what-the-positive-and-integer-address-tables-can-imply-together.md#returning-from-tables-to-words) to this lattice using the divided products above. We obtain annihilation of the asserted word equation by all its members, hence the induction assertion at $H$. The construction gives a feasible package at every stage, with support on **all** live histories. Since a live history has its own base evaluation with mass one, it can never acquire a contradiction.

[MassOneAfterAParityHistory.lean](../lean/MassOneAfterAParityHistory.lean) at `6d1a8d8f2` checks the mass, localization and integrality of (1), the idempotent and vanishing-at-zero identities, and the product budget. Lean 4.19, trust level zero, standard axioms. The simultaneous perturbation, the connection to the base calculation and the application to the signed histories are mathematical arguments here.


## Pricing a prefix on the print

We now compare the same tests at different proposals. Take observations of individual old bits and prefixes of the raw chains in the signed pair, including copies and whole raw answers. Allow any affine combinations of the observed positions and adaptive decision trees. Count the underlying observed positions on each path, with at most $K$ distinct positions on a path. This restriction concerns **additional observations**. Intermediate proof names can still use arbitrary masks in any order.

For a fixed path, (1) of the held-letter test takes the column span on letters outside a set $U$ of size $`O((K+R)N^{1/5})`$. If every linear combination of the path readings and a nonempty sum of aggregates still uses a letter outside $U$, then this span, projected to readings and aggregates, contains the whole aggregate space with zero readings. This is the binary dual criterion. At any fixed held assignment the aggregate can therefore vary without changing the prescribed responses.

When one raw chain per aggregate is unobserved, each such combination before selecting $U$ uses a whole fresh row. Compare letter zero to letter one at every site, conditioning on the other rows. The coefficients are fair independently across letters. Except with probability $`2^{-\Omega(N)}`$ the support exceeds $`N/4`$ simultaneously for all such paths. In the union bound count the possible underlying old positions and prefixes on the fixed printed chains, all subsets of these readings, and the nonempty aggregate subsets. This costs at most $`2^{O(K\log n+k)}`$, with $n$ the number of old bits. It covers selection after seeing the measurements and all signed permutations. No history changes status. For a score bounded by one in absolute value using the proposal only through the surviving sets, coupling gives
```math
                            |\Delta|\le 2^{-\Omega(N)} .
```

Even with every chain touched, fix a subset of observations and a nonempty aggregate subset as above. Mark a bit position if on at least one raw chain the number of selected prefixes including the position differs modulo two from the flag of that chain's aggregate. Use only the positions among the $`55N`$ encoding bits. If there are at least $`N^{1/4}`$ marks, they hit at least $`N^{1/4}/55`$ letters. At each such letter some marked position changes on a suitable pair of digits. Choose this pair before drawing coefficients for that fixed path and subset. The binary difference is independently fair at these letters. Except with probability $`2^{-\Omega(N^{1/4})}`$ the combination uses more letters than $`|U|=O(N^{6/25})`$. The same union bound applies. If all tested combinations on all paths meet this marking condition, the corresponding absolute signed difference is at most $`2^{-\Omega(N^{1/4})}`$.

These conclusions concern the supporting questions and the returned sets. In particular observing all the terminal readings of an aggregate can give the proposed value directly. A change in a path that reads such a value need not indicate that the old clauses were useful. The proof makes no comparison of arbitrary computations on the old input, and neither class conclusion follows.
