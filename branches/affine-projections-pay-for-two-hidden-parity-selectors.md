# Keeping the affine equations when two selector sites share a component

December 14, 2026. Family 947. **The hidden Horn deletion budget alone suffices on the paired parity family.** No bound on the number of components, maximum degree, or rank lost by separating repeated positions is needed. If the hidden cost is at most $k$, the [public witness algorithm](../experiments/affine_projections_before_selecting_hidden_parity_defaults.py) uses at most $2k$ binary decisions along a path, trying at most four candidate decisions at each node. For input length $L$ the time bound is

```math
 8^{2k}\mathop{\mathrm{poly}}\nolimits(L).
```

This includes a polynomial-time test for logarithmic hidden cost. The procedure is deterministic. A positive answer supplies a zero of the original mixed equations. A negative answer rules out every original zero. The bound concerns a promise on one recovered reading. It leaves the general activation problem and both project objectives open.

## What the receiver gets

Take the dimension, rows of the [single mixed quadratic system](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and a nonnegative integer $k$. Input coordinates may undergo any invertible affine change and the equations may be replaced by any list spanning the transformed rows. The receiver gets no old coordinates, generating indicators, renaming or deletion set. Grant the earlier [ordered readings and section](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). There are at most six retained readings. In each, $H$ contains every signed triple indicator in the recovered cubic span. Its common zeros correspond to the required solutions. The known section restores a physical word from a satisfying assignment of the old bits.

Require one reading with all three properties below.

1. Each occurring scope in $H$ has exactly two forbidden corners, agreeing at exactly one position $i$. The common value $s$ identifies the arm of selector $i$.
2. Each component of the endpoint graph defined below contains at most two selector positions.
3. Some generating list $`F\subseteq H`$ of the measured cubic span admits a set $B$ of at most $k$ deleted positions and an orientation $z$. Each corner of $F$ agrees with $z$ on at most one of its undeleted positions. This is deletion to renamable Horn, with one common renaming.

The sum of the two disjoint indicators on a scope is the product

```math
 f=[x_i=s]p,\qquad p=x_u+x_v+c,
```

where $i,u,v$ are distinct and $c$ is opposite to the forbidden endpoint parity. We work over $`\mathbb F_2`$, with functions in multilinear form. An arm consists of all the endpoint equations $p=0$ with that selector and value. A position used as both selector and endpoint has the same value in every occurrence.

The endpoint graph uses all old positions and all edges $uv$ from the products. A selector with no endpoint occurrence forms an isolated component. There can be many components with two selectors each. Components below always refer to this full graph.

Let $Q$ be the span of the measured products. Compute $A$, its subspace of affine functions, by eliminating the quadratic terms. Any affine system in this note is represented by functions required to vanish, retaining the constant term. In particular, $`1\in A`$ is an immediate contradiction. The selector and endpoint labels stay identified throughout this computation.

The **hidden products** are the products on scopes where the generating list $F$ has both corners. They span $Q$. Indeed, in any linear combination of $F$ of degree at most two, the top monomial private to each scope has to cancel. This forces use of both corners or neither. The measured products already belong to the span of $F$. In particular the hidden products, the measured products and $H$ have the same solution set.

## Comparisons that fix the decision

The [previous two-selector test](when-two-selectors-share-a-parity-component.md) prices the rank lost by separating the two roles. Its [unpinned control](when-two-selectors-share-a-parity-component.md#a-loss-that-changes-the-required-cover) has hidden budget two and requires split cover cost $2m+1$. In the original equations the $m+1$ unbalanced relative parities have only one degree of freedom. This suggested testing linear consequences before choosing any signs.

Grant the earlier [cryptographic and polynomial isomorphism comparisons](recovering-the-activated-cubic-system-from-one-hidden-map.md#comparison-before-using-the-affine-data), [rank cover and backdoor comparisons](choosing-between-two-parity-graphs-without-finding-the-hidden-basis.md#entrance-and-comparison), and [basis obstruction](the-hidden-horn-budget-after-merging-affine-copies.md#a-parameter-preserving-obstruction-to-finding-a-basis-first). Enumerating candidate deletion sets and assignments with unit propagation already gives the [earlier bound polynomial at each fixed budget](the-hidden-horn-budget-after-merging-affine-copies.md#prior-comparison). The issue here is the dependence of the exponent on $k$.

For affine elimination and branching I checked ElimLin, multistep guessing, variable selection, hidden linear equations and parity propagation. Courtois, Sepehrdad, Susil and Vaudenay, [FSE 2012, Corollary 2 and Theorem 7](https://doi.org/10.1007/978-3-642-34047-5_18), give the first linear-span extraction and the iterated elimination procedure. Grant both. The [checker](../experiments/check_hidden_parity_defaults_without_the_rank_loss.py) compares full elimination and substitution both on the public rows and after recovering the products. La Scala and Tiwari, [arXiv v4, Theorem 3.6](https://arxiv.org/pdf/2506.09950v4#page=10), compare counts of Gröbner solver calls for trivial and perfect prediction in their multistep strategy. Grant their comparison. Our obligation is to exhibit a bounded list of new splits with at least one guaranteed rank advance in an **unknown** space on either child. I did not find a matching result in the searches. Priority remains open.

## The local search

Maintain a consistent affine system $E$, initially $A$. Every subsequent equation added to it is supported on one component. Row operations may of course mix their supports. A contradiction rejects the current branch.

**Propagation.** At each selector $i$, test each sign $s$ by adding the equation $`x_i=s`$ and every endpoint equation in that arm to $E$. If neither sign works, reject. If only one works, permanently add that pin and the arm equations. Iterate until no rank increase. These implications preserve every genuine solution in the branch. Every pinned selector has its selected equations enforced. Every unpinned selector has two feasible tests.

**Free choices.** At an unpinned selector call an arm free if the following implications hold for each of its equations $p=0$.

* If the endpoints are in the selector's component, $E$ together with the sign implies the equation.
* If the endpoints are in another component, $E$ alone implies the equation.

All these tests are row reductions. Mark a selector with exactly one free arm with that sign as its default. A selector with both arms free can take either sign.

**Splits.** If some unpinned selector has no free arm, propose its own bit and one failing endpoint form from each arm. Otherwise test the defaults in each component for simultaneous compatibility with $E$. If they conflict in one component, it has exactly two unpinned selectors with unique defaults, since each individually is feasible. Propose their two bits and one failing endpoint form from each of their nondefault arms. Every proposed form is undetermined on $E$. A selector with two feasible signs cannot be pinned. An endpoint form that is identically one would make the corresponding arm infeasible. An identically zero form already passes the implication test.

For each proposal try both binary values, adding the selected bit or endpoint equation with its guessed right side. Return any verified word found. A proposal rejected on both values refutes the current node. A depth cutoff with unresolved obligations returns OPEN, so failure to find a word by the cutoff is never itself an exclusion.

**Completion.** If there is no split, take separately for each component an assignment satisfying $E$ and the defaults of that component. Retain its bits on that component and combine the pieces. All selected internal equations hold by the local test. A selected external equation holds on its own endpoints because it follows from $E$ alone. This includes the already pinned cases. Thus all measured products vanish on the assembled word. It satisfies $A$ and all additions to $E$, the latter by their single-component supports. This proves that adding all defaults to $E$ simultaneously is consistent. The implementation can simply solve that one affine system and verify every corner.

## Why a useful proposal always exists

This is an analysis of the public search. None of the following hidden objects are supplied to it.

Call a component **clean** if it misses $B$, and **dirty** otherwise. Extend $z$ arbitrarily to deleted sites. Two consequences of the orientation apply to each hidden product.

* If both endpoints are undeleted, their parity agrees with $z$. Otherwise one forbidden corner would agree at both.
* If the selector is undeleted and the trigger is on at $z$, both endpoints are deleted. Otherwise one forbidden corner would agree at the selector and at an undeleted endpoint.

Let $D$ be the span of one and the forms $`x_u+x_v`$ for pairs of deleted positions within the same component. Let $R$ be the span of $A$, $D$ and the selector bits in dirty components. In a dirty component with $b$ deletions, even-weight vectors on the deleted positions have dimension $b-1$. At most two selector bits are added. Thus

```math
 \dim R-\dim(A+\langle 1\rangle)\le \sum_{C\ \mathrm{dirty}}\bigl(|C\cap B|+1\bigr)\le 2k.
```

### One restriction gives two conclusions

Fix a clean component $C$. Write $P$ for the linear operator on functions substituting $z$ on all positions in $C$. A hidden product $g$ disjoint from $C$ has $Pg=g$. On an incident hidden product, $Pg$ belongs to $D$.

Indeed, if the endpoints are in $C$ then their parity is satisfied at $z$. Otherwise the selector lies in $C$. Substitution either kills the product or leaves a parity on two deleted positions. This checks **every hidden product**, irrespective of satisfiability.

Suppose $`f\in Q`$ and $Pf$ is affine. In a hidden expression for $f$ let $g$ be the sum of its disjoint terms. Then $`Pf-g\in D`$, so $g$ itself is affine and lies in $A$. We obtain

```math
 Pf\in A+D. \qquad (1)
```

For the second conclusion keep the same hypothesis that $Pf$ is affine. Let $w$ be any assignment satisfying $A$. Suppose replacing its bits on $C$ by $z$ gives a word $`w'`$ on which **every incident hidden product** vanishes. Then

```math
 f(w')=g(w)=0. \qquad (2)
```

The same disjoint sum works in both statements. In particular (2) holds for every member of $A$ and for every measured product incident to $C$, because restriction leaves at most an affine function in either case. This argument requires only an affine trial $w$. Requiring an original solution at this step would leave a gap on NO.

### A clean selector whose default is missing

For an unpinned selector $i$ in a clean component, consider the arm triggered at $`z_i`$. We call that sign its hidden sign.

For an external equation in that arm the corresponding measured product $f$ has $Pf=p$, so (1) puts $p$ in $R$. For an internal equation, the conditional test always succeeds. To see this, translate all bits by $z$, writing $`t_j=x_j+z_j`$. In **each** hidden product the projection retaining only degree-two monomials wholly in $C$ is either zero or the whole product. A product with all three positions inside is homogeneous there by the two orientation consequences. Every other product has no quadratic term inside $C$, since its two endpoints are in a common component. Thus this projection preserves $Q$.

For the internal measured product in the hidden arm write

```math
 f=(1+t_i)(t_u+t_v+\delta),\qquad \delta=z_u+z_v+c.
```

Removing its internal degree-two part leaves $`p+\delta t_i\in A`$. When the hidden sign is selected this implies $p=0$. Consequently, any failing equation on an unpinned clean selector's hidden arm is a form in $R$. The distinction between the internal and external tests is essential.

### A conflicting pair of defaults

Consider a path on which every guessed form thus far belongs to $R$. Propagation may have added other equations. If two unique defaults conflict in a dirty component, both proposed selector bits belong to $R$. Now suppose the component $C$ is clean. We show the two defaults cannot both be their hidden signs.

If they were, take any assignment $w$ satisfying the current $E$ and replace its bits on $C$ by $z$. Both selectors in $C$ are unpinned and these are **all** its selectors. Every incident hidden product now vanishes. Those with endpoints in $C$ vanish by the orientation. A product going out from $C$ is off or its external equation was on a free default arm, so it already held at $w$ without conditioning on the selector.

By (2), the new assignment still satisfies $A$. All guessed forms keep their values because they lie in $R$, whose other generators avoid $C$. No propagated pin lies in $C$. A propagated arm equation with endpoints there belongs to a measured product with a pinned selector outside $C$. The product vanishes by (2) and the selector still activates it. Every other propagated equation is unchanged. The new assignment therefore satisfies $E$ and both defaults, contradicting the conflict.

It follows that at least one of the two proposed failing equations is from a hidden arm. That proposal is in $R$. In the remaining type of failure, a selector with neither arm free, its own bit is in $R$ if its component is dirty, and the representative of its hidden sign is in $R$ otherwise.

### Depth and both verdicts

The search can try all proposals because there are at most four. At least one belongs to $R$ on every path of the indicated kind. It is undetermined modulo the current equations and constants, so it raises the rank of guessed forms modulo $`A+\langle1\rangle`$ by one. Both of its values continue the path condition. The dimension bound prohibits a further unresolved split after $2k$ such choices.

Induct on the remaining rank allowance. The useful proposal has two children decided within the allowance, so the node obtains a word or a full refutation. Guesses outside $R$ can terminate early or return OPEN. They cost at most the same global depth cap. At most eight child calls per level and polynomial-time linear algebra per node give the claimed bound. Any complete answer works even on a retained reading lacking the budget promise. The promise on at least one reading ensures some complete answer is obtained.

Besides spanning, the proof uses only the two orientation properties of the hidden products. It does not search for a Horn orientation or minimize the cost of any supplied list.

## Tests that distinguish the methods

### The same hidden cost and increasing split cost

Use the [unpinned family](when-two-selectors-share-a-parity-component.md#a-loss-that-changes-the-required-cover) on $a,b$ and $m$ private quadruples $x,y,u,v$. The unsplit affine equations are $x=a+b$ and $u+v=1+a+b$ in each part. On the unbalanced pairs the remaining rank is one, whereas measuring all pair differences would cost $m+1$ after these affine equations. The receiver uses one binary split. For the bare family the zero branch of $a+b$ already suffices.

For a growing YES and NO comparison, add two of the [blocks forcing a common parity](choosing-between-two-parity-graphs-without-finding-the-hidden-basis.md#both-answers-with-large-excess) sharing just their common sites with $a,b$. Use the labels $0,0$ on YES and $0,1$ on NO. The same two deletions work with the indicated missing mask in each added block. The old selectors on $a,b$ now sit in a component with additional private endpoints and remain its only selectors. The added selectors are isolated in the endpoint graph. There are no further measured corners. Changing the selector sign would introduce the product of the two endpoints, absent throughout the quadratic parts of the products. Changing just one endpoint would give odd total weight in the quadratic part, whereas each product has weight two. The omitted corners are recovered by the same original relations, and a new scope would require a new cubic monomial.

The coupled solver returned YES or NO through $m=16$, using respectively two or three nodes. At that size there are $76$ old positions, $394$ generating masks and $412$ measured masks. The earlier [excess reader](the-hidden-horn-budget-after-merging-affine-copies.md) and [split cover](when-two-selectors-share-a-parity-component.md) declined at two. Gate-level ElimLin stopped with $29$ rows. Greedy propagation by itself solved the YES but left the NO open. These growing tests take the recovered corners as input. The checker also computed the entire span closure directly for the joined cases through $m=7$. Entire mixed inputs are tested separately below.

### Why the free-arm test treats location differently

Using the selector pin even for remote equations would break the combination step. Use two selectors $a,b$ and two private groups $`x_j,y_j,u_j,v_j`$ indexed by $j=0,1$. In each group impose

```math
\begin{aligned}
 x_j=1 &\ \Longrightarrow\ a+b=1, & y_j=0 &\ \Longrightarrow\ a+b=0,\\[0pt]
 a=1 &\ \Longrightarrow\ x_j=y_j, & b=1 &\ \Longrightarrow\ x_j=y_j,\\[0pt]
 x_j=j &\ \Longrightarrow\ u_j=v_j .
\end{aligned}
```

The first four products sum to $`x_j+a+b`$. An erroneous conditional test would treat the first arm as free using this equality even when its selector is in another component. The last link then forces the selected defaults $`x_0=1`$ and $`x_1=0`$. Each component can meet its own defaults, but their combination contradicts the sum equations. The actual reader branches once and supplies a word.

In the other direction, `internal()` checks a clean component with a low arm present in $H$ by completion of a singleton. Two paths through auxiliary sites impose the unconditional equations $a+b=1$ and $y=z$ in the local labels of that test. The four-link block gives $x=a+b$. A path activated at $x=1$ gives $y=z$ as well. Thus the product for $`x=0\Rightarrow y\ne z`$ is generated using those linear equations and that path. The conditional test is valid although $`y\ne z`$ alone fails. The tested low selector setting is itself infeasible. This checks the algebraic implication, without claiming a live two-sign trial there.

### Buying every projection can be quadratic

Give each component $i$ two selectors $`a_i,b_i`$. For each ordered pair of distinct indices $i,j$, add a private $`w_{ij}`$ in the endpoint component of $j$. Use the three links

```math
\begin{aligned}
 a_i=1 &\ \Longrightarrow\ a_j=w_{ij},\\[0pt]
 a_i=0 &\ \Longrightarrow\ w_{ij}=b_j,\\[0pt]
 b_i=1 &\ \Longrightarrow\ a_j=b_j .
\end{aligned}
```

For $m$ components, deleting the $m$ sites $`a_i`$ permits orientation zero. All listed pairs use distinct scopes. Again no other corner can occur by the same endpoint product and parity tests. Between a given two components the quadratic terms cancel only in the sum of all six links. Each private coordinate forces equal coefficients on its two incident links. Each cross term between selectors then ties the matching row and column coefficients. The resulting affine equation is

```math
 w_{ij}+b_j+w_{ji}+b_i=0.
```

Different unordered pairs have disjoint quadratic supports. The equations are independent by their private coordinates. Buying all component restrictions modulo these equations and constants costs one additional direction per pair, since each side has its own private coordinate. At ten components the checker measured $45$ directions. The new search used nine splits, returning the zero word. This example tests the accounting rule. The all-zero solution itself is immediate.

### Six received inputs

The [full checker](../experiments/check_hidden_parity_defaults_without_the_rank_loss.py) uses `hidden` with seed $35901$. The four principal lists take one part of the unpinned family in order $a,b,x,y,u,v$ and new positions $w$ or $w,t$. Each added link includes both corners. Write $e=1$ for the intended YES and $e=0$ for NO.

| Positions | Added links |
| --- | --- |
| Seven | $`a=0\Rightarrow b+w=0`$, $`v=1\Rightarrow b+w=1`$, $`x=1\Rightarrow b+w=1`$, $`y=1\Rightarrow b+w=e`$ |
| Eight | $`a=0\Rightarrow b+w=1`$, $`u=1\Rightarrow a+t=0`$, $`v=1\Rightarrow a+w=0`$, $`x=1\Rightarrow a+w=1+e`$, $`b=0\Rightarrow w+t=0`$, $`x=1\Rightarrow a+t=0`$ |

The source writer puts positions $2$ and $6$ first in zero-based indexing, retaining the remaining relative order. For eight it also complements the new first bit before applying the public mix. Deleting $a,b$ permits orientation zero before those changes. The generating budget is exactly two by enumeration. The original order at seven and the uncomplemented order at eight are separate YES controls.

| Old bits | Physical bits | Public rows | Generating masks | YES old solutions | Recovered old index | NO search nodes |
| --- | --- | --- | --- | --- | --- | --- |
| $7$ | $346$ | $401$ | $31$ | $2$ | $23$ | $3$ |
| $8$ | $543$ | $626$ | $35$ | $4$ | $24$ | $3$ |

Only the dimension, public rows and budget enter `public_word`. Each principal case used three nodes at depth one. The two returned words were checked against every physical equation and against the original masks, with indices in the order used by the writer. Direct enumeration on the original bits confirmed both NO cases. The four SHA-256 values in `DIGESTS` use the received order and one fixed-width little-endian integer per row, packing the constant, the linear part and the square polar matrix.

On both readings of all four principal lists the earlier excess and split procedures at two and greedy unit propagation at zero declined. The width-four interval test and eight-word cap also declined. ElimLin on raw rows recovered no affine constraint. After parity recovery it refuted the seven-bit NO. It left both eight-bit cases with eight nonlinear rows after two rounds deriving respectively two affine equations and one more. The earlier enumeration of two-position subsets in `attempt` solved all four inputs. Greedy unit propagation at zero already succeeds on at least one reading of each extra YES control. The improvement over enumeration is the fixed exponent of the input length when the hidden budget grows. These examples give no lower bound on any competing search.

## Reproduction and verification limits

Run `PYTHONPATH=experiments python3 -B experiments/check_hidden_parity_defaults_without_the_rank_loss.py` at `d0bd58dcc`. This also compared $1067$ small admissible systems against exhaustive truth, giving $849$ YES and $218$ NO. For an independent check on the branch charge, strip redundant generators, compute a minimum deletion and use it only in the audit. At each split take a proposal provably in $R$ and follow both children. The resulting trees included $442$ nodes with two nonfree signs at a selector and $39$ conflicting default pairs. They ended at $235$ contradictions and $1221$ completions. Of the small systems, $54$ lost rank on splitting roles.

[CleanParityComponent.retain and pay_and_repair](../lean/RestrictingTheCleanParityComponent.lean) at `6ba62d12a` verify the linear argument for (1) and (2). Use the hidden product set for $T$, affine functions for the submodule $L$, and evaluations at $w$ and $`w'`$ for the two linear functionals. For (1) alone both functionals can be zero. With Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/RestrictingTheCleanParityComponent.lean`. Both axiom reports use `propext`, `Classical.choice` and `Quot.sound`. The combinatorial hypotheses, recursive search and runtime are argued here and tested in Python. They are outside those two declarations.

The bound of two selectors is used to charge the dirty components, and to ensure that conflicting defaults exhaust a component's selectors. With other selectors present, replacing the entire component could turn on additional outgoing equations. That issue and general corner patterns remain open.
