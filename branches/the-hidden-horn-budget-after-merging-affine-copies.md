# The hidden Horn budget after merging affine copies

December 14, 2026. Family 947. Use the [same single public quadratic map](recovering-the-activated-cubic-system-from-one-hidden-map.md#input-and-decision) and [deletion convention](how-many-horn-exceptions-can-the-hidden-cubic-span-conceal.md#the-cost-that-can-be-recovered). The input is promised genuine on both YES and NO. There is **no degree bound** in the following two sufficient conditions. The tool gives a public word or a proof of nonexistence, with a separate open outcome if the budget fails. The second half gives a parameter-preserving obstruction to obtaining this result on arbitrary maps by finding a generating list of small deletion cost.

## Statement

Let $F$ be any hidden generating list on $n$ old positions which becomes renamable Horn after deletion of $k$ positions. Grant the [ordered signed lists](../experiments/listing_the_active_triples_on_an_affinely_mixed_binary_map.py) at `73ad68cd6`. In a true basis, the maximal measured list $H$ contains $F$ up to bit translations. Each clause is represented by the indicator of its falsifying pattern on its scope $S$. Write $`U_S`$ for the binary linear span of the indicators of $H$ with this exact scope, $W$ for their total span and $P$ for dropping constant and linear coefficients of the multilinear functions. Measure the excess

```math
 r=\sum_S\dim P U_S-\dim P W .
```

The [public reader](../experiments/reducing_aliased_coordinates_of_hidden_horn_constraints.py) with budget $`K=k+2r`$ needs at most $`4^K`$ times a polynomial in the full input length. The total budget can be supplied directly or increased to the desired cap. One surviving basis with that bound suffices. For a linear hypergraph of scopes, meaning that two different scopes have at most one common position, $r=0$ and the **hidden budget alone suffices**, even for a growing parameter and unbounded degree. A single signed clause per triple also gives $r=0$ regardless of intersections, since every cubic is private.

Alternatively let $`\tau`$ be the size of a cover of all pairs occurring in two or more different triples, where a position covers its incident pairs. With budgets $k$ and $`\tau`$, the time is at most $`4^{k+\tau}`$ times a polynomial. This need not be the cheaper bound. In all cases take at most the six basis choices of the [ordered tensor](reading-the-hidden-order-before-solving-an-interval-of-activated-clauses.md). A passing subroutine on any retained basis has the full solution test and lift. The rank and budget arguments ensure termination with a decision on the covered class. Outside these bounds the procedure can decline. Malformed chart computations can stop at the first failed dimension or consistency test.

## Prior comparison

Grant the earlier [affine and polynomial isomorphism comparisons](recovering-the-activated-cubic-system-from-one-hidden-map.md#comparison-before-using-the-affine-data) and the [known generator counterexample](how-many-horn-exceptions-can-the-hidden-cubic-span-conceal.md#prime-clauses-and-identical-public-coefficients). Grant also the earlier $`\binom nk2^k`$ unit propagation test. I compared hidden Horn, renamable Horn, strong versus deletion backdoors, unit-refutation completeness, backdoor depth, affine variable merging and equivalent subformulas. Gwynne and Kullmann, [Lemma 6.5, part 4](https://arxiv.org/pdf/1204.6529#page=25), covers the Horn unit-refutation step. Dilkina et al., [2014, Theorem 2](https://www.cs.cornell.edu/gomes/pdf/2014_dilkina_amai_dynamic.pdf#page=17), separate strong and deletion costs on one explicit formula.

The closest comparison is Gaspers and Szeider, [Backdoors to Satisfaction, Lemma 1, Claim 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=13). Their literal graph with a prescribed matching gives exactly the deletion-to-cover equivalence used at `1474737f1`. Grant it in full. Their [Propositions 4 and 6](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=8) use Hitting Set for weak and strong renamable Horn backdoors. Those tests respectively allow a favorable assignment or let the renaming depend on the assigned branch. Here the renaming is common, and we can choose a basis for a measured space of functions before testing deletion. This distinction suggested testing Hitting Set on that basis choice. I checked the [continued survey](https://doi.org/10.1016/j.cosrev.2025.100868) and [depth comparison](https://doi.org/10.1016/j.jcss.2024.103520) for closer statements. The searches did not settle priority for this input model.

## Local rank and global cancellations

Here and below allow clauses shortened by fixed positions, including singletons and empty clauses. Condition the input by removing satisfied clauses and the fixed literals. This linear substitution preserves equality of spans and containment of the surviving hidden list. Write $`V_S\subseteq U_S`$ for the corresponding hidden spaces. Both systems span $W$. Include zero spaces when needed. Let $L$ denote the affine functions and define

```math
 A_F=\sum_S(V_S\cap L),\qquad A_H=\sum_S(U_S\cap L),\qquad\space
 d=\sum_S(\dim P U_S-\dim P V_S),\qquad t=\dim A_H-\dim A_F .
```

Use $`A_H`$, the span of **local** affine equations. The full intersection $`W\cap L`$ could also contain a long equation from different scopes. The rank charge is

```math
 d+t\le r .
```

Indeed $`W/A_F`$ is generated by images of the $`V_S`$, each contributing at most $`\dim P V_S`$. Thus $`\dim W\le\dim A_F+\sum_S\dim P V_S`$. Use $`\dim A_H\le \dim W-\dim P W`$ and rearrange. In particular at most $d$ scopes have different projected spaces.

The [Lean lemma](../lean/ScopeRankAfterIdentifyingAffineConstraints.lean) `scopeRank` proves the dimension bound for an arbitrary finite sum and any common subspace $L$. It uses the dimension formula on the two sums after adding one scope, with inclusion for the two intersections. The same file checks the final parameter arithmetic as `budget`. In the mathlib project pinned at `c44e0c8ee63ca166450922a373c7409c5d26b00b` with Lean 4.19.0 use `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/lean/ScopeRankAfterIdentifyingAffineConstraints.lean`. The former uses `propext`, `Classical.choice` and `Quot.sound`, the latter uses `propext` and `Quot.sound`. The rest is the argument below.

## The public substitution

Use Gaussian elimination on $`A_H`$. If it contains the constant one there is no word. Otherwise substitute each forced bit and identify positions which are equal or complementary modulo this space, preserving the sign of each occurrence. To implement this, reduce each coordinate function modulo the affine equations, with the constant column last in elimination. Group the resulting vectors by their nonconstant parts. A zero part is a pin. Rewrite the affine system on the representative bits. Let $J$ be the support of this remaining system and $b$ the dimension of its solution space on $J$. All coordinates outside $J$ are free in this system.

If $`b\gt K`$ decline. Otherwise enumerate the $`2^b`$ solutions on $J$ and substitute into the entire measured list. Inconsistent local patterns vanish. Each remaining indicator still forbids a single complete pattern on the image of the original scope after removing pins and merging repetitions. Invoke the [earlier literal graph and Horn solver](../experiments/horn_deletions_on_the_measured_cubic_span.py) with budget $K-b$. A passing word lifts through both substitutions. An empty answer needs a refutation on every assignment on $J$. An inconclusive branch permits returning open or a verified word only. The time bound follows from $`2^b4^{K-b}\le4^K`$.

On a scope with $`P V_S=P U_S`$, any measured indicator agrees with a sum of hidden indicators from this scope modulo $`U_S\cap L`$. After substitution it agrees identically with that sum for **all** choices of the free bits. The surviving hidden terms on the scope are indicators of complete patterns on the same set of free bits. Distinct patterns have disjoint support. Thus any surviving measured indicator is already a surviving hidden one on that scope. This is why the procedure can drop an apparent global cost without identifying the hidden clauses.

## Paying for signs and the affine guesses

For the proof, take $B$ of size $k$ and a successful hidden orientation $z$ on the other positions. Extend $`A_F`$ to $`A_H`$ by $t$ local affine generators and add their positions to $B$, obtaining $C$ with $`|C|\le k+3t`$. The added equations are independent and consistent, so the set of possible assignments to $C$ satisfying them has size at most $`2^{|C|-t}`$.

Every generator of $`A_H`$ in this description is one of the following.

* A constraint only on $C$, or a constraint determining a single outside bit from $C$. All scopes with at most one ordinary position have this form.
* A pin, or an equality up to complementation of two outside positions, consistent with their hidden orientation in the two-position case.

To see the second assertion, a scope with at least two outside positions has at least one literal mismatching the forbidden pattern at their oriented zeros, since at most one of these literals is positive. All assignments on $C$ with those outside positions at zero in the renamed system therefore satisfy every local hidden clause. Any affine combination has no coefficient on $C$. With two outside positions an affine relation has at most two remaining terms. With three, each generator has at least two mismatches and vanishes at every one-bit neighbor as well. Thus the affine part on that scope is zero.

Form the graph of the two-position relations outside $C$ for this proof only. A component with a pin or one of the determining equations has all its values fixed by the restriction to $C$. Every other component has exactly one free representative, independently of all others and of $C$. It cannot be merged by Gaussian elimination with any other class. Its orientation is consistent through all the signed identifications. These representatives are absent from $J$.

Let $h$ count the classes outside $J$ which are determined by $C$, excluding pins. These classes are independent of one another and of the assignments on $J$ in the public affine solution set. The whole of $J$ is determined by $C$. Counting restrictions gives

```math
 b+h\le |C|-t\le k+2t .
```

Delete the $h$ classes. Every remaining literal on a good scope inherits a compatible orientation from an outside position, and identifying equal literals cannot increase the number of positive literals. On each of the at most $d$ other scopes delete enough additional classes to leave at most one literal. This costs at most $2d$. Hence $`b+h+2d\le k+2r`$. The receiver never needs $`B,C`$, the hidden orientation or the favorable decomposition.

For the second bound, compute a vertex cover of the repeated pairs within the specified allowance by branching on an uncovered edge. The implementation uses the existing above-LP cover routine at absolute budget $`\tau`$. Try all settings on the cover. Each remaining pair occurred on only one original scope. Distinct residual scopes have disjoint nonconstant monomials of degree at least two, giving $r=0$. Hidden deletion cost does not increase upon conditioning, even on a branch with no solution. This proves the claimed bound.

## Tests beyond a bound on degree

The [signed checks](../experiments/check_public_horn_search_after_quotienting_the_affine_rows.py) use a core on bits zero through six. Represent each scope by the integer with its bits turned on. Use the six scopes $`25,97,42,82,76,52`$. Forbid the two constant patterns after complementing bit zero, denoted by $e$. For NO additionally forbid patterns $`40,8`$ on scope 42, $`20,48`$ on scope 52 and $`8,0`$ on scope 25. All patterns here are integers in the original bit positions. Trying the 128 words gives ten solutions before these additions and none afterward.

Attach $s$ arms with fresh $x,b$ on each. On $`(x,e,b)`$ forbid every pattern with $x=1$. On $`(x,u,v)`$ forbid $x=1$ with at least one of the other two bits one. On the first arm use core positions one and two for $`u,v`$. Use fresh pairs thereafter. This maintains linearity. Each first scope pins its axis to zero in the affine span. Every missing fourth mask on the second scopes appears in $H$ by adding the other three and that pin. There are no other additions. On the six core scopes the masks are individually independent modulo affine polynomials, checked by rank. Thus only combinations of the axis pins can make a difference, and no axis lies on the core.

The first arm costs four deletions on $F$ and five on $H$, checked exactly. For both signs the deletion mask 57 and orientation 64 suffice on $F$ at all sizes, by orienting all new axes and leaves at zero. Each further arm requires deletion of at least one fresh leaf on $H$ since all four polarities occur. Deleting position two as well as mask 57, then one fresh leaf per further arm, suffices. Thus the costs are four and $`4+s`$. With no initial guesses, the earlier greedy unit procedure gets stuck. In the old order it tries zeros at the first two positions. No initial unit conflict rules out that pair, and no core word extends it. Fresh arms can add no such early refutation as their axes can simply be zero.

At one arm on each sign, seed 7102, the 804-bit physical maps have 923 rows each. The two surviving readings on each gave open results for greedy unit propagation with zero guesses and the earlier maximal-list budget four. The earlier width-four and eight-assignment affine readers declined too. The new method gives NO and YES respectively. The returned physical word passed every original row with old reading 57. The same comparisons at up to twelve arms used the measured old lists, with 53 positions at the largest size. I also checked 900 seeded small instances against exhaustive answers under both budgets, obtaining 823 feasible and 77 empty. The [previous prime collision](how-many-horn-exceptions-can-the-hidden-cubic-span-conceal.md#prime-clauses-and-identical-public-coefficients) has $r$ equal to its number of blocks. The affine step alone with budget one fails from two blocks on, even though a cheap witness exists.

Two other controls test the rank accounting.

* For every unordered pair of $k$ exceptional bits create its XOR as a new bit, using the four forbidden patterns. Make a complementary copy on a second triple whose third bit is another exceptional position. Use both values of this third bit. All the scopes are linear. Deleting the original inputs works by orienting each output and its copy oppositely. The residual support has size $`k(k+1)/2`$, with dimension $k$. The check at $k=11$ had 121 old bits, 66 residual coordinates and eleven free choices.
* In the [no-pin test](../experiments/check_hidden_horn_growth_without_pinned_literals.py), take three deleted bits $`b_i`$ indexed modulo three. Set $`x_{i,0}=1+b_{i+1}+b_{i+2}`$ by forbidding the four even patterns. At step $`j\ge1`$ copy the preceding bit to $`x_{i,j}`$ by forbidding the two unequal patterns with both values of $`b_{i+j-1}`$. This cyclic choice keeps all scopes linear. On the three new bits forbid the three weight-two patterns. The orientation zero works after the three deletions. The XOR of the three new bits is one in the affine system, so the missing all-zero corner belongs to $H$. Each step now costs at least two distinct deletions. Every bit still takes both values in genuine solutions, since the three starting bits are arbitrary. At eleven steps we measured 177 versus 188 masks on 39 positions. There are six classes and three free affine choices. Pinning forced literals alone changes nothing.

## A parameter-preserving obstruction to finding a basis first

Given the measured space, ask for **some** generating sublist with a common orientation after at most $k$ deletions. Equivalently in a fixed genuine coordinate system one may request a basis since discarding dependent indicators preserves the certificate. For this decision the [following construction](../experiments/check_hitting_sets_among_generating_hidden_horn_presentations.py) makes the optimum exactly the minimum Hitting Set size. The equality holds even allowing other genuine presentations of the physical input. This gives $`\mathrm{W}[2]`$-hardness in the budget and NP-hardness classically. Use the Hitting Set source of [Gaspers and Szeider, Proposition 1](https://cgi.cse.unsw.edu.au/~sergeg/papers/backdoor-survey.pdf#page=7). Require at least two nonempty sets, duplicating one if needed. Empty sets are a trivial negative case.

Give each universe point a position $e$. For each input set $T$ use private $`x,y,z,a`$. On the following implications include both forbidden corners per triple.

```math
 x=1\ \Longrightarrow\ y=e,\quad x=1\ \Longrightarrow\ z=e\quad(e\in T),\qquad a=1\ \Longrightarrow\ y\ne z .
```

Every unlisted corner on those scopes extends. With a trigger off, keep both private triggers off and the other two bits arbitrary. To activate $x$, set the positions in $T$ and $y,z$ all equal and disable every other trigger. To activate $a$, take unequal $y,z$ and disable all others. Hence each clause is prime, since the other forbidden corner on its scope differs in two positions. No further same-scope indicator can be in the span. Top terms exclude other scopes. The measured list is exactly this list.

A generating sublist induces a generating sublist in each block. Indeed every monomial of a term contains the private trigger of that row, and no other trigger. If a block sees no deleted position, a successful orientation satisfies its entire generating sublist on the radius-one ball. So the ball satisfies all the displayed implications in the block. This is impossible. In a Horn orientation the paired forbidden corners on a link require its two endpoint values to obey the indicated equality or inequality, independently of the trigger orientation. Thus $y,z$ must agree with each other via any one $e$ and must also disagree. For each private deletion charge an arbitrary member of that block to the hitting set. Include all deleted universe positions too. The resulting size is at most the deletion cost.

Conversely, delete a hitting set and in each block designate one deleted member $`e_0`$. Use orientation zero except at all $z$ positions, which receive one. Retain both forbidden patterns on every $y$ link, on the $z$ link to $`e_0`$ and on the final inequality. On every other $z$ link omit just the mask $`(x,z,e)=(1,1,0)`$. The remainder passes the orientation test. The pair sum on any equality link is the trigger times the sum of its endpoints. Recover each omitted indicator by adding its mate and the three pair sums along the chosen path, since

```math
 x(z+e)=x(z+e_0)+x(y+e_0)+x(y+e).
```

This already gives a basis. The retained doubles on the equality links form a tree on $`T\cup\{y,z\}`$, so their pair sums are independent by leaf elimination. Distinct scopes give independent top monomials. The inequality contributes two further independent terms with its own trigger. Thus the local rank is $`3|T|+3`$. This proves the exact optimum with an orientation fixed even in advance on the source coordinates.

Use the first two private $a$ positions as the first two old bits. Any nonpermutation basis of this plane ties two cubic coefficients from one of the private inequality rows. No other row has that private pair of endpoints, so the tied top terms cannot be spanned by individual indicators. As in the [preceding two-basis argument](how-many-horn-exceptions-can-the-hidden-cubic-span-conceal.md#prime-clauses-and-identical-public-coefficients), any genuine chart therefore has the same cost up to relabeling and bit translations. Conversely every selected generating list extends to a genuine chart by applying the corresponding invertible row change to the slack forms too. Printing the public quadratic system costs a polynomial in the set system size.

For the witness itself, the two forbidden patterns per measured triple share one and only one fixed position. Put that position at its opposite value. These prescriptions agree for every occurrence of each trigger. Fill the rest arbitrarily and lift. In particular one can supply a verified zero with the hard certificate instance. A procedure guaranteed to return such a small certificate on every covered input within fixed-parameter time would decide Hitting Set by running to the bound and checking the answer. The same conclusion does not follow for a procedure returning only a word.

The signed replay checked 9,720 partial orientation and deletion choices against local truth vectors, and fifty overlapping set families. With eight sets consisting of a common point plus one private point each, the maximal cost was eight and a basis cost one. Two copies of the two-point set at seed 62831 gave 1,138 physical bits and 1,302 rows. Both chosen bases and the complete list certified the same equations including the disabled anchor. Both surviving readings produced a verified word of old index 144.

The rank restriction and the repeated-pair condition give two public guarantees. The basis obstruction leaves search in the hidden parameter alone open. The conditional and unconditional objectives remain open.
