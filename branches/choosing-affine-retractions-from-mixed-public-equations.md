# Choosing affine retractions from mixed public equations

December 14, 2026. Working proof and checks for [one witness](../FRONTIER.md#one-witness-from-fully-mixed-equations). The [reader](../experiments/choosing_an_affine_retraction_of_mixed_public_equations.py) at `97a65952e` finds **one** signed word, deterministically, in time polynomial in input size alone under the promises below. It may try unsuccessful directions. It never searches a tree of children.

Two results have different scopes.

* For **any** binary point set, all maximal sequences of affine hyperplane retractions end at affinely isomorphic sets. This says nothing about our ability to find a retraction.
* We can find a retraction on a class with hidden Boolean variables that can be turned off individually. The test uses only the public equations. It still works when each surviving flag has its own distinct, unknown affine condition. The conditions can be linearly dependent across flags. A growing example has exponentially many words and defeats the earlier hidden-control solver even with no limit on its polynomial list. Its product space has no graph basis. Two signs of the actual clauses, and a connected version, also defeat the earlier assignment step after successful separation of the extra equation.

The direct comparison is [Freuder, AAAI 1991, page six](https://cse.unl.edu/~choueiry/Documents/FreuderAAAI91.pdf#page=6), substituting one value for another in every solution. For the related order independence for neighbourhood substitution see [Cooper, 1997](https://www.sciencedirect.com/science/article/pii/S0004370296000185) and the [later comparison with merging](https://pageperso.lis-lab.fr/cyril.terrioux/en/publis/ijcai2016.pdf#page=2). Those procedures use the displayed variables and constraints. Here a fresh binary affine coordinate change is allowed at every step and the criterion concerns the solution set. An individual substitution can move many displayed bits. The proof below includes the interactions of such changes.

## Two moves from the same point set

Work over the binary field. A move on $Y$ in dimension $n$ is a nonconstant affine form $h$ and direction $v$ with linear part $`h'`$ satisfying $`h'(v)=1`$ and

```math
 r(x)=x+h(x)v,\qquad r(Y)\subseteq Y.
```

Thus the child in the hyperplane $h=0$ consists of exactly the solutions there. All affine retractions onto hyperplanes have this form since the displacement vanishes on the hyperplane. Work modulo affine changes of chart, with the full hyperplane as the new ambient space.

Consider moves $`(g,u)`$ and $`(h,v)`$. There are two cases.

1. If $`g'(v)=0`$ then the second move restricts to the first child. On the second child use $g$ with direction $`u+h'(u)v`$. This is transverse to $g$, lies in the kernel of $`h'`$ and gives a legal move by applying the first and then the second. Both orders end in the intersection. This includes the projected returning direction $`u+v`$ pointed out in the synthesis handoff. Interchange the moves if the other cross coefficient is zero. In this case the two linear parts are independent.
2. If both cross coefficients are one, moving along $v$ also takes every solution with $g=1$ to a solution with $g=0$. Indeed, if $h=1$ use the second move directly. If $h=0$, move successively by $u$, $v$ and $u$. All three tests allow their respective moves, and the net displacement is $v$. Projection along $v$ identifies the two children by an affine isomorphism. The forward test is $h$ and the inverse test is $g$. This covers equal hyperplanes and complementary tests as well.

This proves the assertion about maximal sequences by induction on dimension. In the first case continue from the intersection to a terminal set. Induction in each of the two children identifies that terminal set with the result of any maximal continuation. In the other case transport the continuation by the isomorphism and use induction. The argument works even for an empty set. It concerns maximal sequences among **all** legal moves. A program that runs out of proposals might stop earlier.

[ChoosingAffineRetractions](../lean/ChoosingAffineRetractions.lean) at `262dd1eea` checks the three-step move (`exchange`), the two slice maps (`slice`, in both orientations) and the projected move (`project`). Its parameters are commuting translations, the affected bits and the solution predicate. No polynomial equations or particular cardinality enter these statements. The induction, algebraic algorithm and clocks below are mathematical arguments.

## What is available on a public child

Use the [signed parser](../experiments/acquiring_a_partial_multiplication_space_from_signed_triples.py) at `ae9ec42b`. On its supported proper signed triples it removes forced names, recognizes shared signed AND gates and parity equations, eliminates the auxiliary parity names, and returns Boolean quadratics on $n$ bits and a lifting map. Unsupported syntax gives `outside`. The public input supplies neither a solution nor an ordering of the original primary bits or equations. The outputs of the quadratic system may be mixed by any invertible row operation. All products below are Boolean, so squared variables reduce to themselves.

Take the degree-three saturation of the primary rows and retain its echelon basis $R$ through degree two. As in [the static degree bound](extending-public-evaluation-spaces-with-two-extra-degrees.md#the-interface-and-the-degree-bound) at `1430292f`, let $`M_D(R)`$ be the span of products of rows with square-free monomials, charging their degrees **before** multiplication. Let $`I_d(Y)`$ consist of the polynomials of degree at most $d$ vanishing on the common zeros $Y$. For a fixed allowance $`e\ge 1`$ suppose

```math
 I_d(Y)\subseteq M_{d+e}(R)\qquad (1\le d\le n+1).
```

In particular on NO the constant one is available. [The code](../experiments/choosing_an_affine_retraction_of_mixed_public_equations.py) uses $`e=2`$ by default and computes just the part through degree two at bound $`2+e`$. This is **all** of $`I_2(Y)`$. For the selection algorithm alone, having this equality at entry suffices.

For a proposed nonzero $v$ solve linearly for $h$. In addition to $`h'(v)=1`$ require

```math
 h\Delta_v f\in I_2(Y),\qquad
 \Delta_v f(x)=f(x+v)+f(x)
```

for every row of that low basis. The difference is affine. These conditions are equivalent to a legal move by direct substitution. Even with incomplete rows, passing the tested memberships certifies preservation because every generated row vanishes and the original rows lie in the span.

Let $i$ parametrize the chosen hyperplane and $p$ give coordinates after retraction, so $`pi`$ is the identity and $`ip=r`$. If $a$ vanishes on the child, $`a\circ p`$ vanishes on the parent and has no larger degree. Restrict its static expansion by $i$. Neither factor increases degree and the result is $a$. This gives **the same allowance** at every step. Restricting the old low basis and saturating again cannot lose an allowed product. Larger degrees pivot first, so a combination of lower degree always has a representation by rows of at most that degree. In particular the restriction of the full low span gives the full low span of the child by the same pullback. This last fact transports the next acquisition test even if the isomorphism in the two-move argument does not preserve a particular list of input rows. Forced affine equalities are handled together by parametrizing their entire solution flat, with any affine left inverse. All parent solutions already lie in that flat.

For size zero of the solution set, `empty` records a contradiction, possibly a zero terminal indicator. A failed candidate list returns `outside`. On an arbitrary input this status has no negative meaning. At a fixed terminal bound $k$ on the number of independent remaining equations the algorithm multiplies their zero indicators. A minimum-degree surviving monomial gives a word by turning on exactly its support. Its proper subterms are absent, so the indicator takes value one. An empty indicator certifies impossibility. The default is $k=1$.

## Acquiring a direction from one active flag

Here is the structural promise, stated on the full affine hull after forced equalities. In some affine coordinates write one bit as $z$ and the others as $u$. All solutions with $z=1$ remain solutions after clearing $z$. Write $`Y_1\subseteq Y_0`$ for the corresponding sets of $u$. Both are nonempty. Let $P$ be the linear parts of the affine equations on $u$ holding throughout $`Y_1`$. Write $a$ for their right-hand sides in a basis of $P$.

Let $L$ be the linear forms in all the coordinates and $S$ the span of the polars of $`I_2(Y)`$. We use the following additional condition.

```math
 X(P)\subseteq P \quad\text{whenever}\quad
 D_X S\subseteq S,\qquad
 D_X(\ell\wedge b)=X\ell\wedge b+\ell\wedge Xb .
```

This is a condition on an unknown presentation. The procedure is given no witness to it. Write $Z$ for the line spanned by the linear part of $z$. Any quadratic vanishing on $Y$ is a row on $u$ vanishing on $`Y_0`$ plus $z$ times an affine function vanishing on $`Y_1`$. Indeed restrict first to zero, and use containment for the coefficient of $z$. Conversely all such rows vanish. Thus

```math
 S=S_0\oplus(P\wedge Z),
 \qquad S_0\subseteq\bigwedge^2\langle u\rangle .
```

When $P$ is zero the pure flag direction is a global period of all low rows. The implementation includes the period space. Otherwise use [`guesses` at `99b0e7bd`](../experiments/recovering_public_patterns_for_hidden_trigger_products.py). In [the proof recovering the constrained forms](one-public-word-from-hidden-trigger-products.md#recover-the-space-of-constrained-forms), two controls were used to **deduce** invariance of $P$. With invariance as above, the rest applies to this single flag. Here are the exact dependencies.

* Put $`V=L^*`$, $`H=\{v\in V:P(v)=0,\ \iota_v S\subseteq P\}`$ and $`W=\{w\in L:w\wedge P\subseteq S\}`$. The pure flag direction $b$ lies in $H$, and $Z$ lies in $W$. The algebra generated by the transposed preservers preserves $H$ and $`W^\perp`$ and contains every $`d\otimes w`$ with $`d\in H`$ and $`w\in W`$. Thus the first radical layer seen by $W$ contains a separated full matrix block on $`H/(H\cap W^\perp)`$. This uses the [radical calculation and proof of the block](one-public-word-from-hidden-trigger-products.md#the-first-layer-seen-by-the-controls), including the binary radical algorithm of Cohen, Ivanyos and Wales, Theorem 7. Killing the prior layer in the algebra supplies a spanning list for $H$, so a tested vector has nonzero flag component. Its contraction of $S$ is exactly $P$.
* For this $P$, [the simultaneous eigenlabel step](one-public-word-from-hidden-trigger-products.md#recover-all-the-imposed-bits-together) includes $a$. Its descending subspaces all contain $b$. Contracting the public combinations for the products $`z(p_j+a_j)`$ shows that the linear part of $z$ is a nonzero common left eigenvector with label $a$, independent of the linear sections used in that step.

Previously each recovered pattern was pinned immediately and the entire residual passed to the binary solver. **Keep the directions instead.** Choose by elimination $w$ with $`P(w)=a`$ and compute

```math
 K=\{v\in H:f(w+v)+f(w)=0\text{ for each low row } f\}.
```

The polars vanish on $`H\times H`$ by definition. Hence the tests on the coefficients of $v$ in $H$ are linear. For $`v\in H`$ the row differences are constant throughout $`P=a`$. The row description gives $`b\in K`$. Some member of **any** basis of $K$ has flag component one. For this direction the hidden $z$ is a feasible test $h$ since the difference vanishes wherever $z=1$ on $Y$. Public elimination finds a feasible $h$, possibly a different one. This proves acquisition.

## Iteration without a preferred ordering

Suppose a presentation has old coordinates with residual solution set $C$ and a list of flags. Every one may be cleared separately, and with all flags clear the old set is $C$. Assume:

1. The old set has full affine span, admits no affine hyperplane move and its full quadratic vanishing space has dimension at most the fixed terminal bound.
2. After deleting **any** subset of flags by clearing them, the remaining presentation has full affine span. If flags remain, at least one meets the preceding invariance condition.

Take **any** successful public move. Decompose $`h'(v)`$ into the old contribution and the individual flags' contributions. If the old contribution were one, start with all flags clear, apply the move, then clear all flags again. On the old set this would be a legal affine hyperplane move, impossible. Therefore some flag contributes one. Its clear move and the chosen public move have both cross coefficients one. By the exchange proof the new solution set is affinely isomorphic to that obtained just by deleting this flag. This does not require the implementation to know which flag, nor does the proof assume every legal move was proposed. The next step uses the exact transported low space. Induction finishes the argument.

If there are $n$ initial coordinates, there are at most $n$ accepted dimension drops. Per stage there are at most $`n^2`$ candidate spans, $`n^3`$ patterns, and $`n^4+n`$ proposed basis directions including periods, plus at most $n$ coordinate probes. The bounds use the sums of the radical layer dimensions and the common eigenspace dimensions. Forming the algebra, tracing its radical and solving every trial is polynomial even on unsupported quadratic inputs. The largest static monomial table has $`O((n+1)^{2+e})`$ positions, and the terminal product has degree at most $`2k`$. Both bounds take $`e,k`$ fixed. Substitutions, the stack of inverse charts, lifting deleted wires and verifying every signed triple also cost polynomial time. On the degree promise a NO is recognized at entry. On a covered YES all steps succeed, possibly terminating early. This is an input-size bound without an output-count parameter.

## A family with dependent products

Let $s$ be even and at least eight. On $s$ old bits take

```math
 Q(x)=\sum_{j=0}^{s/2-1} x_{2j}x_{2j+1},\qquad Q(x)=1.
```

Choose arbitrary **distinct** nonzero linear forms $`\ell_i(x)`$ and a graph on the indices of these forms. Use a separate bit $`y_i`$ per form and the base equations

```math
 y_i\ell_i(x)=0,\qquad
 y_i y_j=0\quad (ij\text{ an edge}).
```

Allow any invertible affine input substitution and row mixing. The hypotheses above hold for this whole family, including all induced subfamilies after deleting flags.

**Degree.** For the base alone, first remove every monomial whose flags contain an edge, using that edge row. Write the rest as $`\sum_A y_A f_A(x)`$ over independent sets, using the product of the named flags. If this vanishes on the base, fix $x$ with every $`\ell_i(x)=0`$ for $`i\in A`$. Every subset of $A$ is then a possible flag support. Add the evaluations on all these subsets in the binary field to obtain $`f_A(x)=0`$. Use any independent basis among the corresponding forms as part of a linear chart of the old bits. Every surviving monomial of $`f_A`$ in that chart must contain one of these forms. After multiplying back by $`y_A`$, use its corresponding product row. Both substitutions preserve the degree bound. This is exact reduction at the original degree, even for dependent forms.

For a polynomial $g$ of degree at most $d$ vanishing on the full solution set, $`Qg`$ vanishes on the base. Reduce that product at degree $`d+2`$, then add $`(1+Q)g`$. Thus $`e=2`$ suffices. The argument keeps the root allowance through arbitrarily many choices.

**The old residual.** The only nonzero quadratic of degree at most two vanishing on $Q=1$ is $`1+Q`$. On any two coordinates from different pairs, fix their partners to zero and set a third pair to ones. Vary the first two coordinates independently. This eliminates each such cross term. The same test eliminates the linear terms. With just one pair of ones at a time, all remaining pair coefficients equal the constant term. In particular the old affine span is full. For nonzero $v$ the affine derivative of $Q$ is nonconstant and its linear part is zero on $v$. It is thus independent of a transverse $h$. On the flat $`h=\Delta_v Q=1`$ of dimension $`s-2`$, the quadratic is nonconstant since its direction space has dimension greater than $`s/2`$ and cannot be totally isotropic for a nonsingular polar. Some solution would leave the set. This rules out an affine move of the core.

**All the low rows.** Imposing a single linear equation on the old bits leaves polar rank at least $`s-2`$. Imposing two leaves at least $`s-4`$. In particular, on the first hyperplane the set $Q=1$ has full relative affine span, since imposing any one further independent bit still leaves positive rank for both values. Each flag can occur alone, and every pair of nonadjacent flags can occur together. In an arbitrary vanishing quadratic, first remove the old component using $`1+Q`$. Restrict to each single active flag. Its old affine coefficient must be a multiple of $`\ell_i`$. Remove it, then test the nonadjacent pairs. This proves that the displayed rows already give the full quadratic space, and entail no affine equality. For a flag $`y_i`$ its active constraint space is exactly the span of $`\ell_i`$ and the neighboring flags. To see this, compare its singleton support with each admissible two-flag support. In particular every surviving flag has this same description after other flags are deleted.

**Invariance.** The polar space is spanned by the old polar $B$, the mixed wedges and the edge wedges. Fix a derivative preserver $X$. In the derivative of $`\ell_j\wedge y_j`$, the mixed part along any other flag $`y_i`$ would have old factor $`\ell_j`$ if $`Xy_j`$ had a $`y_i`$ component. That is impossible by distinctness. Also $`X\ell_i`$ has old part in the line of $`\ell_i`$ and possible flag components only at $i$ and its neighbors. The old-to-$`y_i`$ coefficient of $X$ defines a direction $d$ on old coordinates. In $`D_X B`$ the mixed part at $`y_i`$ shows $`\iota_d B`$ is a multiple of $`\ell_i`$. Nonsingularity and alternation imply $`\ell_i(d)=0`$. Thus $`X\ell_i`$ has no $`y_i`$ component either. Finally differentiating $`y_i\wedge y_j`$ for each neighbor $j$ puts the old part of $`Xy_j`$ in the line of $`\ell_i`$. These claims give the required invariance.

The proof permits an unbounded number of independent quadratic rows. It does not require the graph, an old coordinate, a flag, or the chosen signs of any of their affine representatives as input.

## Which earlier algorithms suffice

In all these examples the extra equation can be separated by [linear Pfaffian consequences](separating-mixed-quadratic-conditions-on-public-binary-clauses.md). Restrict the polar to two whole old pairs. The four-index Pfaffian there gives the exceptional coefficient squared, equal to that coefficient. All the base generators have rank two. Changing the basis preserves the span of the four-index equations by multilinearity of the alternating four-form. What matters is the first **word** after this separation.

### A non-graphic base

Use three forms $`a,b,a+b`$ on every old pair $`a,b`$, with no edges between flags. There are $`3s/2`$ products and $`5s/2`$ bits. In one block $`00`$ admits eight flag assignments and each of $`01,10,11`$ admits two. Distinguishing odd and even parity of the $`11`$ blocks gives

```math
 \#Y=(14^{s/2}-10^{s/2})/2.
```

The degree-two vanishing space for the base alone consists of its product rows by the same expansion. Its only rank-two nonzero polars are the generators. Indeed a sum has rank twice the dimension spanned by its old forms, by the old versus flag block matrix. In a graph basis, two adjacent edges would sum to another rank-two element. Consequently this hypothetical graph would have to be a matching with more than half as many edges as vertices. This contradicts the [graphic criterion](when-the-saturated-polar-graph-suffices-for-hidden-binary-clauses.md).

The [indexed filter](../experiments/filtering_a_hidden_binary_system_by_one_more_quadratic.py) also fails operationally here. For the base polar, every preserver acts on the old forms of a pair by the same scalar, independently per pair. To check it, differentiate the three products. Each old form can only acquire its own flag in addition to its own line. Their linear dependence forbids all these flag terms and equates the three scalars. Each flag can map into its own line plus the line of its old form. These actions are all allowed. Thus the maps sending one flag to its old form and zero elsewhere, and the projections on the two old forms in any pair, pair to trace zero with **every** preserver. Their common kernel on forms is zero. This is the actual [`trace_kernel` test](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py), so there is no first block. Adding the full polar $B$ leaves the same actions since doubling a scalar is zero.

This example also admits a simpler special-purpose solution once the private direction space is found. Here the Jacobson radical on directions is generated as a vector space by the individual maps from old directions to the corresponding flag direction using its old form. Their images span all the flag directions. Quotient by that space, solve the induced single quadratic from the separated row combination that does not involve the flags, and solve linearly in the remaining directions. More explicitly, take combinations annihilating all flag directions under contraction and with zero differences along them. The old quadratic is such a combination, uniquely up to zero. With no flag edges an old solution always extends and all rows become affine on its fiber. This bypass is limited to a particular form of the equations. The retraction proof applies also with edges.

### Matched positive and negative systems

Use one flag for each $`x_i`$ and all flag edges. On the positive system all products are $`x_i y_i`$. On the negative use $`x_i(1+y_i)`$ instead. This preserves **every polar** under the same simultaneous input and output changes. On the negative every old one requires its flag. At most one old bit can be one, contradicting $Q=1$. The base is binary in both cases. The old Pfaffian separation followed by the indexed binary filter works on this example, which is why the dependent products above matter.

At $`s=8,12`$ the numbers of positive words are respectively 568 and 13,920. In general there are $`2^{s-1}-2^{s/2-1}`$ with no flags and $`2^{s-2}-2^{s/2-1}`$ for each possible single flag. This follows by counting even and odd sums of disjoint products, then doing so again with one coordinate fixed to zero. The dimension after all affine elimination at entry is $`2s`$ and the row count is $`1+s+\binom{s}{2}`$.

### Why the earlier pattern trials cannot finish

This compares the actual binary return rule at `4adac7e7` inside the [old solver](../experiments/recovering_public_patterns_for_hidden_trigger_products.py), without changing its stopping rule. We prove refusal for the positive clique and for the three-dependent-forms example at every $`s\ge 8`$ in the indicated range, even granting different lifts and trial orderings. Write $`i^*`$ for the partner index.

In the dependent example the generated algebra on directions has a scalar on each old two-dimensional block, independent flag scalars, and all the individual maps to the flags described above. The radical is just those last maps since the quotient is a product of fields and those maps have square zero as an ideal. Its kernel is the flag space. The first-layer commutant gives the separate flag directions. On the old quotient the commutant contains the full matrix algebra on each old pair, so it has no common eigenline there. Killing prior layers cannot introduce another block into a flag image. Thus every pattern pins at most one form in one old pair.

For the clique, a derivative preserver acts on forms by

```math
 Xy_i=c_i y_i,\qquad Xx_i=a_i x_i+b_i y_{i^*},\qquad
 a_i+a_{i^*}=\lambda
```

with the same last sum at every pair. Indeed the mixed row rules put the old part of $`Xy_i`$ in the line of $`x_i`$ and also in every other old line by the flag edges, hence it is zero. The invariant-space calculation already excludes other flag components. Differentiating the old polar now gives both the partner constraint and the diagonal sums. All such maps are allowed. On directions the generated algebra has arbitrary diagonal entries and the individual maps from flag $i$ to old direction $`i^*`$. To isolate one old diagonal multiply a pair projection by a diagonal choosing one coordinate of every pair. Again the off-diagonal maps form the radical. Its kernel is the old direction space. The first layer separates old lines and the second separates flag lines. Images of a lift of flag $i$ by operators killing the first layer lie in the span of that flag direction and old direction $`i^*`$. Hence the nonzero contractions used in the first pattern trial are of the types

```math
 \langle y_i,x_{i^*}\rangle,\qquad
 \langle x_i,\ y_j\ (j\ne i)\rangle .
```

Neither touches more than one old pair. Constants play no role in this bound.

In either case the subsequent [binary assignment step](../experiments/pinning_maximal_classes_of_affinely_hidden_binary_clauses.py) computes the infinitesimal preservers of the saturated polar space. It can pin only forms in the common kernel of all preservers that pair to trace zero with every preserver. We show why it cannot finish.

**Clique.** Suppose the binary step succeeded. Fix its final word. Leave aside the pair touched by the initial pattern trial, and the pair of the unique active flag in the word if there is one. At least two intact pairs remain. Denote those old bits by $u$ and everything else by $w$. As long as the pins have only involved $w$, take affine coordinates for the remaining $w$ slice centered at the final word on these bits. No flag of an intact pair is active there. The equations before saturation have the shape

```math
 G(w),\qquad u_i L_i(w),\qquad Q_*(u)+g(w),
```

where the middle type allows several homogeneous linear forms per index, and $`Q_*`$ sums the intact products. At $w=0$ a whole quadric of one parity on $u$ remains. It has full affine span for either parity even at two pairs. For parity one vary one coordinate while a different pair is set to ones, keeping its own partner zero. For parity zero use the origin and units.

These shapes persist under degree-three saturation. In one round take all multiples by single variables, add rows and keep consequences of degree at most two. Multiplying the last row by any $`u_i`$ gives a cubic term with that variable and a different intact pair, uncancellable against any other multiplier. Exclude these products. Multiplying that row by a $w$ variable only contributes two-old-bit terms at degree three. So does multiplying a mixed row by a distinct old variable. Cancellation of such terms leaves only pure $w$ rows. All remaining cubic cancellations are separate by the single index $i$ or involve only $w$. Thus after subtracting the original quadratic if needed the low span is generated by pure $w$ rows and rows $`u_i L_i(w)`$ separately. Their coefficients have zero constant by the affine span at $w=0$. This proves persistence by induction on rounds. The echelon implementation gives the same closure since it multiplies every independent low row, and affine chart changes preserve this rule. Any affine elimination still involves only $w$.

Projecting forms onto any two whole intact pairs is a preserver. Its derivative keeps or kills each mixed wedge and kills the old sum. For every preserver the sums of the two diagonal entries on each intact pair must agree, by taking the pure $u$ part of the derivative of the last row. Our projection pairs to trace zero since the common sum occurs twice. Such projections cover every intact coordinate. All selected pins therefore involve only $w$, completing the induction. The nonzero old sum can never disappear. This contradicts a successful return.

**Three forms per pair.** At most one block of two old variables and its three flags is affected by the initial single pin. Call the coordinates left in it $w$. There are at most four. The intact blocks retain all their private products and share the sum of their old products plus a term on $w$. As long as later pins concern only $w$, every solution of the separate constraints on $w$ extends, since the intact old bits can supply either parity with their flags clear.

At the first stage, after a linear pin on one old pair the affected product rows are just flag times a literal of a single bit, or unary or zero. Their affine consequences are obtained by degree-three saturation by [binary implication closure](finding-binary-clauses-in-a-mixed-public-quadratic-system.md#implications-recover-every-needed-low-row). After any further nontrivial pin on $w$ there are at most three bits. Every system of quadratic equations on that many bits has all its affine consequences in this saturation. To see this, even for a single row one can obtain all point indicators supported on its ones. A nonconstant affine row permits multiplication through degree three. A quadratic in three bits can be written after affine substitution as $`ab+c`$ with an independent third bit, or $`ab`$ or $`1+ab`$. In the first case its four ones are affinely independent, so affine multipliers isolate each. In the second case they isolate the two ones. In the last case the row and its products with $`a,b`$ give $`1+a,1+b`$. This covers smaller dimensions by padding. Add indicators for the union of all violations.

Thus, after eliminating affine equalities, the remaining $w$ values have full affine span. At each such value the low space on intact blocks is exactly their private products plus the specified parity row. The earlier proof applies since at least three pairs remain, also for parity zero. In any vanishing quadratic on the whole system, the quadratic coefficients on intact variables are independent of $w$. Subtract the corresponding public combinations of the private products and the total row. All remaining linear coefficients on intact variables must vanish at every feasible $w$, hence identically. Consequently the saturated polar space is the direct sum of those private product wedges, an arbitrary subspace on $w$, and the line of the total row. This sandwich uses only soundness and retention of the input rows on restriction.

As in the non-graphic base calculation, projection on the two old forms of **each** intact pair, and the individual maps sending an intact flag to its old form and all else to zero, are preservers. Differentiation of each intact product gives the same scalar on the two old forms in that pair and excludes any other old component, including all $w$ terms, from their images. Indeed an extra mixed term times that private flag cannot occur in the span. The three-way dependence again rules out flag components. Thus these projections and maps pair to trace zero with every preserver. Their common kernel uses only $w$. Inductively no binary step ever acts on the intact blocks. This again excludes success.

## Controls and exact returns

The [first checks](../experiments/check_the_public_directions_before_restricting_a_mixed_system.py) at `30000d250` start with just a matching of old bits and flags and no edges among flags. For $`s=6`$ this has 193 solutions. [The two child profiles](keeping-the-degree-when-a-public-bit-has-several-repairs.md) at `a2409d18c`, proof `bf5436c84` corrected at `91e24a79`, changed the chosen test. Trying to keep one of the two values of the first old coordinate loses a degree-preserving extension on **both** sides, first in degree one on one side and degree two on the other. This alone does not disprove static exactness on either child. Instead use the certified directions. In one mixed chart the successive counts verified from all actual points were 193, 145, 113, 80, 58, 40, 28. This small computation is outside the stated $`s\ge8`$ range. The inactive two-flag example with only 28 solutions is a separate regression. Two affine equations remove its flags immediately.

The [weighted repair procedure](keeping-the-degree-when-a-public-bit-has-several-repairs.md) also handles a connected product of rank-six quadrics where **no** affine hyperplane move exists. Its own example permits the cheaper whole-block solution once the blocks are known. On our final single quadric the [bound on the number of translations](how-many-weighted-translations-does-one-quadric-pin-require.md) explains why there is no reason to insist on a polynomial list of shifts to the end. Use the terminal indicator. The common mathematical requirement is to account for the degree at every step.

There is also a useful preprocessing comparison. The [simultaneous private pair procedure](../experiments/repairing_private_pairs_on_a_common_quadratic_space.py) at `ae010bf43` can hand its residual to this solver. On its shared quadratic tests (`shared(3)` and `shared(4)`, seed 37) I obtained verified primary words 360 and 8630. Ahead of that reduction the present affine procedure gave `outside` on each. Conversely, its `reduce_pairs` retained all twenty dimensions and thirteen rows on the dependent example at seed 37. Thus the two tests serve different parts of a search. The shared-pair handoff adds an alternative first step. It is not needed for the proof of the dependent family.

**Odd parity.** On a triple subject to all three negative pairs, requiring parity one means exactly one true bit. Repeated arbitrary choices of that kind include the NP-complete problem of [Moore and Robson, section 3.1](https://arxiv.org/pdf/math/0003039#page=7). Our certificate maps **every** current solution to the proposed branch and transports the degree bound. Take a central triple with three disjoint outer pairs, each forming a second triple with a different central bit. Apply just the negative-pair constraints. To enforce odd parity on the center by a retraction, the zero word would have to move to a word selecting one central bit. That word must avoid its two outer neighbors. Now start with one such neighbor alone. It too must move, producing a forbidden pair. The test tries all 512 directions. The center has none, each outer triple has two, and the joint exact-one system has twelve words.

**Fixed matrix.** The [fixed-prime check](../experiments/check_a_fixed_prime_host_on_both_public_signs.py) replays all 256 center patterns against all eight assignments. Each chosen signed clause removes its unique corner. The matrix alone cannot distinguish the patterns. The [general construction](choosing-the-first-public-pair-on-a-fixed-prime-matrix.md) can encode arbitrary proper formulas with the same matrix at that size. Reading centers recovers clauses, with no promise of a recognized quadratic presentation or of the active constraint invariance. Our test uses the actual signed equations, including affine constants, in computing the pattern values, the shift kernel and every candidate membership. It makes no inference from an unsigned matrix or the success of an isolated restriction.

### Mixed signed returns

The experiments use invertible input changes, an invertible output mixing, shared signed gates, distinct parity chains and shuffled names and clauses. Only the resulting clauses enter `read`. In the displayed output mixing the first row is the extra quadratic plus all base rows, and each other row is the extra quadratic plus its own base row. For even base size, adding all rows recovers the extra quadratic. All rows therefore contain the exception. Sizes in the table count actual signed triples per sign.

| Public control | Primary bits | Triples | Independent rows | Old pattern trials | Public retractions | Outcome |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Clique | 16 | 9,631 | 37 | 24 | 8 | 568 words |
| Matched negative | 16 | 9,599 | 37 | — | 0 | Empty at entry |
| Clique | 24 | 44,551 | 79 | 36 | 12 | 13,920 words |
| Matched negative | 24 | 44,139 | 79 | — | 0 | Empty at entry |
| Dependent triples | 20 | 5,701 | 13 | 12 | 12 | 14,208 words |
| Cycle of pair sums | 24 | 9,986 | 17 | 16 | 16 | Verified |

Word counts in the table are from the formulas, with the 568-word row also enumerated. The proof uses no counts to find the word. The old pattern trials all failed to return a word. Some individual slices were impossible. On the larger clique one stage tried 53 directions, including the successful one. On [the dependent and cycle checks](../experiments/returning_one_public_word_after_retracting_dependent_products.py) at `0e99c1bcd` the two Pfaffian masks were 8191 and 131071. The cycle uses the old forms and the sum on each consecutive pair around the eight old positions. The experiment uses both signs except on that last row, where it uses sign zero.

**Two verifications.** Recheck every original clause after lifting. Use the [order-twenty public selector](../experiments/compressed_public_address_on_a_verified_sat_assignment.py) at the one-percent parameters with its **separately appended** public bit $y$. Its `first_address()` streams the nonzero positions of the first address. Toggling the two prescribed core rows by the public shift gives the mate. By the [half-chain theorem](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) at `3743784e`, both calls to the [unchanged verifier](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) at `5ce4818e` have status `verified`. Each dense cost is at most $`649/2^{20}`$, below the allowed bound. Construction, output and both verifications have polynomial cost at fixed order. Every covered YES therefore succeeds with probability one. No negative input can supply a checked SAT word.

In both 5,701-clause runs the returned bit at the source polarity marker was opposite the prescribed $y$. The tests use the latter. They queried original order-twenty lead and stitch rows at field size $`2^{38}`$ on all three positive dependent and cycle prints. The full large checks are by the theorem. For a literal end-to-end regression on the separate shortened print they evaluated all 3,144,952 checks on both arms and both signs. The accepted weights were 270,336 and 306,240 or 306,242, with budget 393,119. A separate heavy coset at the same size gave `verified` on the first arm and `decline` on the second. Both bits were zero there, which would be misleading without the two statuses.

### Replay

The following commands from a clean archive at `262dd1eea` reproduced the two transcripts and the Lean checks. The Python interpreter was 3.14 and Lean was 4.19.0. All three local declarations reported no axioms.

```sh
python3 -Bu experiments/check_the_public_directions_before_restricting_a_mixed_system.py
python3 -Bu experiments/returning_one_public_word_after_retracting_dependent_products.py
lean --trust=0 -DwarningAsError=true lean/ChoosingAffineRetractions.lean
```

The general open case includes finding any useful restriction when the active form space is not invariant, and preserving the clock when there is no long sequence of such moves. The geometric confluence assertion does not supply either algorithm. No inference about the unresolved complexity classes follows.
