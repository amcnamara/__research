# What an odd field can see before choosing a parity prefix

December 16, 2026 · FIND · family 947 · r1870

Use the [two passes on unfinished clauses](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#what-the-linear-calculation-keeps), including saturation and ordered basis selection. There is a field separation on the same proper triples. Over the binary field the first degree suffices for any order. Over every field with $`2\ne0`$, even polynomially many attempts with full access to the **resulting subspaces** can lose every solution at any fixed cap. The restriction is on which information goes into the retained lists. Reading all the underlying signs and solving their binary equations is an immediate bypass.

## Operation and comparison

Take a binary matrix $A$ on $n$ columns with three ones per row, of full column rank. Pick $x$ uniformly, set $`b=Ax`$, and print the four forbidden tuples per row as clauses. The solution is unique. Give away $A$, the grouping and every incidence. Put the forbidden tuples in a fixed order for each of the two possible row signs. For parameters $s$ and $\Delta$ suppose

* each column meets at most $\Delta$ rows,
* each set of $`r\le s`$ rows meets at least $`19r/10`$ columns.

For a positive integer product cap $d$ set

```math
L=8d+2,\qquad 2L\le s,\qquad a=\left\lfloor\frac{s}{8(\Delta+2)}\right\rfloor .
```

Focus on $`a\ge1`$. One attempt is allowed to explore up to $`2a`$ different sites and directly inspect up to $`\lfloor s/4\rfloor`$ sign bits. Both choices may be adaptive. At any time give it the signs of all rows incident to explored sites. Also give it the exact forward and backward subspaces at every cut of any order whose assigned sites are among those explored. For the conditional spaces require the next site also explored. This includes all membership tests, all evaluation vectors at such cuts and any canonical bases. An implementation trace or a particular generating list encoding later signs is outside this grant.

For any chosen $a$ of the explored sites and a list of at most $B$ assignments there, the chance the list contains the true assignment is at most

```math
B\,2^{-7a/16}.
```

Consequently two lists on the first and last $a$ sites succeed with probability at most twice this. This bounds the [actual two-ended search](../experiments/sifting_live_prefixes_with_products_of_unfinished_clauses.py) in odd characteristic with $`B=\sum_{j=0}^d\binom{m}{j}`$ for $m$ clauses. In every join one side uses at least $a$ sites. Each retained longer word has a retained ancestor at length $a$. At the start of a pass, the opposite pass giving the filters may have used every sign. What matters is the information in its **spaces**. A union bound covers any fixed menu of such attempts, including ones using different fields, orders and private random coins. They can be run separately and one may check all proposed words. This does not allow earlier attempts to pass their entire input information to the later ones.

The public signed program choosing the first verified answer of these searches and otherwise using zero labels can fail on its very third call. Choose an input missed by the whole menu with first two physical bits $1,0$. This is possible once the total success bound is below $`1/4`$. The first two edges still preserve a solution, and [the turn-two ban](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#a-loss-in-the-signed-history) requires the second primary bit to be one. One static probe of a prescribed bit of the initial signed packet can be simulated by at most one sign query, by the [row and quartet calculation](reading-unknown-wires-in-a-minimum-number-of-prohibitions.md#why-the-changes-are-necessary). In the present printing each packed literal site depends on only its own parity sign. The negative result is about this use of the passes, with the explicit allowance for direct sign information. It does not constrain arbitrary computations on an entire signed packet.

I used [Alekhnovich, Hirsch and Itsykson, `3.5, Theorem 2 and Lemma 11](https://edwardahirsch.github.io/edwardahirsch/papers/AHI.pdf#page=13). They already give the early guessing obstruction for myopic DPLL on satisfiable parity formulas. Their projection estimate at expansion $`25/13`$ gives more than $`2/11`$ of the prefix dimension. I use a two-site deletion below, obtaining at least $`7/16`$ even at $`19/10`$. The additional issue is why a calculation that reads the **whole** input to build its backward spaces has a limited-query simulation at the inspected cuts. That does not follow from a restriction on DPLL branching. I checked also [ECCC TR12-141, Lemmas 4.1 and 5.3](https://eccc.weizmann.ac.il/report/2012/141/download#page=9) for the local-consistency closure. Priority for the combined operation is unresolved.


## Local description of each space

Use the [short row representations](short-row-boundaries-and-signed-parity-moments-in-lean.md) and the binomial viewpoint of [Buss, Grigoriev, Impagliazzo and Pitassi, Theorem 4 and Lemma 5](https://logic.pdmi.ras.ru/~grigorev/pub/binomial_journal1.pdf#page=10). Here we need equality of spaces through two linear sums, with the variable currently chosen allowed to contribute a separate sign.

For a cut $P$, call a check open if it has a site outside $P$. Write $`J_j`$ for the sets contained in the union of the assigned parts of at most $j$ open checks. For formal assignments to $P$, declare every expired violation zero even if its tuple would be forbidden. This is valid on the computed spaces since the closing tests zero every coordinate touching an expired violation. On an open triple, every tuple on its assigned part occurs as the assigned part of a forbidden tuple, since at least one bit can be varied to make the parity wrong. Consequently the coordinates through degree $j$ span precisely the functions generated by the characters

```math
\chi_S(u)=(-1)^{\sum_{v\in S}u_v},\qquad S\in J_j.
```

Indeed products of the available cylinders give indicators of every joint pattern on each such union. Fourier inversion on Boolean bits is valid with two invertible. Conflicting cylinders are zero. Thus on arbitrary linear combinations of these formal evaluations one may use coordinates $`M_S`$ for the character values, extended linearly. The transformation to and from raw product coordinates needs just the signs on rows meeting $P$. All spaces used at the cut lie in this evaluation span by induction from the first cut and the closing tests.

A signed partition space has independent parameters on classes of indices in $`J_d`$. Within each class its coordinates equal a common parameter times fixed signs. The empty cut starts with a single free coordinate. I show that every space has this form. The equivalences in it are of the following kind. Let $`\partial Z`$ denote the XOR of the row supports in $Z$, and $`b_Z`$ the XOR of their signs. On a branch which tries value $e$ at site $v$, allow a bit $\epsilon$ in the label.

```math
S\triangle T=\partial Z\triangle\epsilon\{v\},\qquad
M_S=(-1)^{b_Z+\epsilon e}M_T,\qquad |Z|\le L .
```

Here $`0\{v\}=\varnothing`$. Outside a branch $`\epsilon=0`$. The classes and labels must be determined by incidence alone.

Among $`r\le s`$ rows at least $`4r/5`$ sites occur exactly once, by counting the $`3r`$ incidences. A nonempty such combination can have neither empty nor singleton boundary. For one row use its actual width three. Thus two proposed labels for the same pair agree by taking their symmetric difference. Joining two labels along a chain first costs up to $`2L`$ rows. The new boundary has size at most $`6d+1`$, so its row count is at most $`5(6d+1)/4\le L`$. This proves consistency through arbitrary chains. [`SignedFilters.uniqueLabel` and `chain`](../lean/MergingTwoSignedParityFilters.lean) check these steps with the growth and no-singleton hypotheses, extending [the unmarked composition](../lean/ShortParityBoundary.lean).

Now perform the calculation in these coordinates.

1. At a closing check $E$ with last site $v$, the failed tuple tests for value $e$ require the previous parity $`b_E+e`$ on $`E'=E\setminus\{v\}`$. More precisely for each $`S\in J_{d-1}`$ they kill all wrong tuple indicators on $`E'`$ times $`\chi_S`$. Equivalently they impose
```math
M_{S\triangle R\triangle E'}=(-1)^{b_E+e}M_{S\triangle R}
\qquad(R\subseteq E').
```
This follows by spanning the wrong tuple functions by the characters on $`E'`$ times $`1-(-1)^{b_E+e}\chi_{E'}`$. All other factors of the products are available before the push. These are one-row labels with the marked bit. Take the union with existing relations and close transitively. Uniqueness rules out any extra requirement that a class vanish.
2. Projecting a signed partition to the lower coordinates just restricts its equivalences. In the saturation condition for an equivalence on these lower coordinates, multiply that equivalence by each open row cylinder. By taking their span this is exactly shifting **both** indices by any subset of an assigned open support. Both indices stay in $`J_d`$, and their symmetric difference is unchanged. Expired cylinders contribute zero. This handles each round of saturation and shows that the same merges occur for both choices of $e$.
3. Transferring to a child on the given branch reads the parent coordinate indexed by $`S\setminus\{v\}`$, multiplied by $`(-1)^{e[v\in S]}`$. This is just evaluation after fixing the new bit, with expired entries zero as already tested. The forward image therefore copies or forgets signed parameters. It may identify repetitions. Pulling a child's equivalences back in the reverse pass uses the same rule. In either case toggle $\epsilon$ when just one of the indices contains $v$. The label for the rows stays unchanged. Neither operation creates a sign disagreement by uniqueness.
4. The two spaces about to be added have the same partition before addition. In each class fix a reference. Relative to the first choice, the second changes each sign by $`(-1)^\epsilon`$ on the label to the reference. Their sum splits this class exactly by $\epsilon$. On two nonempty parts the two parameters can be added and subtracted independently since two is invertible. If a part is empty there is just one parameter. Thus precisely the equivalences with unmarked labels survive. [`SignedFilters.merge`](../lean/MergingTwoSignedParityFilters.lean) checks both inclusions for an arbitrary equivalence relation.

This proves the description by forward induction to the end and backward induction from there. No intermediate choice of a basis is part of the resulting subspace.


## How many hidden bits reach the decision

Let $P$ be the accumulated set of explored sites, $`|P|\le2a`$. Every short label used in an answer has its row boundary inside $P$, since conditional queries also pay for the next site. The union of **all** these row sets has size at most $`5|P|/4`$. Otherwise build the union one label at a time until it first exceeds this bound. There are still at most $`5|P|/4+L\le s`$ rows. Every site of unique incidence lies in $P$, since the row containing it belonged to at least one label with boundary there. Growth gives a contradiction. This simulation may inspect the signs of all such short representations, which are determined by incidence and $P$ alone. In total the number of revealed signs, including converting the coordinates, is at most

```math
2a\Delta+5a/2+\lfloor s/4\rfloor\le s .
```

It remains to price an arbitrary set $I$ of up to $s$ revealed signs on a proposed output set $X$ of $a$ sites. Given the revealed values, the hidden word is uniform subject only to those linear equations. To see this under adaptivity, fix the random tape and condition on the **entire simulated transcript**, including the revealed signs. Every word satisfying those same rows gives precisely that transcript by induction on the requests. The actual output set is fixed under this conditioning.

The codimension of the possible restrictions to $X$ equals the dimension of the row combinations supported inside $X$, by eliminating the other variables. Let $R$ be the union of all the row sets in these combinations, $`r=|R|`$. Every site of unique incidence among them lies in $X$. Let $B$ be the outside sites they touch, with $`q=|B|`$. Then

```math
4r\le 5a,\qquad 19r\le10(a+q).
```

The matrix restricted to rows $R$ and columns $B$ has rank at least $`q/2`$. Keep the uncovered columns of $B$. If nonempty, some row meets exactly one or two of them. Otherwise all rows meeting these columns have **all three** sites there. All those sites have at least two occurrences, still among these very rows. This contradicts neighbourhood expansion. Add such a row and delete the one or two covered columns. Each row added is independent of all earlier ones, which vanish on the remaining columns.

Thus the dimension $h$ lost on $X$ satisfies

```math
2h\le 2r-q\le a+r/10\le 9a/8 .
```

This proves the claimed bound by uniformity. [`SignedFilters.visibleTwo`](../lean/BoundingTheVisibleParityRank.lean) checks the rank and final inequalities under the two numerical hypotheses and the one-or-two-site property. Its proof restricts the remaining span to zero at a new site by subtracting a multiple of the chosen row, which does not affect later sites. For neighbourhood expansion $c$ between $`5/3`$ and two the same calculation leaves a fraction at least $`(3c-5)/(4c-6)`$. In particular the estimate at $`25/13`$ is $`5/11`$.

## Growing matrices

For clarity one can get linear $s$, bounded occurrence, connected incidence and full column rank together. Take $n$ divisible by three and $\Delta$ independent uniform partitions into triples, with $\Delta$ a sufficiently large **constant**. Rows are the blocks. Here are the probability estimates.

* For fixed $r$ block positions and a site set of size $w$, containment has probability at most $`(w/n)^{3r}`$, sampling without replacement inside each partition. Take $`w=\lfloor19r/10\rfloor`$. Summing over choices of block positions and site sets costs at most
```math
\binom{\Delta n/3}{r}\binom n w(w/n)^{3r}
\le \left(C_\Delta(r/n)^{1/10}\right)^r .
```
For small fixed $\gamma$ this sums to $`o(1)`$ through $`s=\lfloor\gamma n\rfloor`$. Split at $`\sqrt n`$ and use geometric bounds on both parts.
* A nonempty binary kernel vector of weight $j$ must meet triples in zero or two sites. In one partition and for small even $j$, its probability is at most
```math
\frac{\binom{n/3}{j/2}3^{j/2}}{\binom n j}\le (2ej/n)^{j/2}.
```
Odd weights fail immediately. Taking four independent partitions and summing over the support costs at most $`(4e^3j/n)^j`$ per weight, summable to $`o(1)`$ up to small fixed $`\eta n`$. For $`j\ge\eta n`$ expose the first $`\lfloor\eta n/6\rfloor`$ triples. At each step there is a fixed positive conditional probability of drawing three marked sites. The failure to see any such triple costs $`\exp(-\Omega_\eta(n))`$ in each partition. Choose $\Delta$ large enough to sum over all $`2^n`$ supports.
* A connected component on $`j\le n/2`$ sites would be closed in every partition. For a fixed such set one partition costs $`\binom{n/3}{j/3}/\binom n j`$ when three divides $j$, and zero otherwise. The numerator cubed is at most the denominator, by choosing equal counts from three equal parts. After summing over sets and using four partitions, the total is $`o(1)`$.

Choose $\Delta$ before $\gamma$. These existence estimates need no efficient search for the matrices. Every row produces four proper clauses. A polynomial menu and fixed degree lose with probability tending to one. At degrees growing with $n$ the same proof applies as long as the displayed label budget holds and the lists are small compared with $`2^{7a/16}`$. Nothing in this argument charges the cost of Gaussian elimination over the correct field as exponential.


## Finite controls and limits

Run `python3 experiments/testing_parity_equations_on_unfinished_clause_products.py`. [The raw calculation](../experiments/testing_parity_equations_on_unfinished_clause_products.py) operates on the clause masks over the field of three elements. Separately the tester forms all open characters from cylinders and inverts the map on every raw basis row. It checks the number of nonzero classes up to sign against the computed rank. It tests 3200 spaces on planted systems through eight variables, including conditional spaces. Outside the expansion hypothesis branches can contain zero columns. There were 1534 such columns among the conditional transforms. The comparison also checked every valid prefix over the binary field on these inputs.

For eight sites take triples with offsets $`0,1,3`$ round a circle. The incidence has binary rank eight. In the order $`1,5,2,3,6,7,4,8`$, counting from one, the binary test at degree one found every one of the 256 planted assignments. The ternary calculation lost precisely the 16 with both first and both last bits in that order equal to one. For these tests the first two sites at each end meet no common triple, all four pairs pass and the greedy basis drops $11$. On plant $10111111$, degree two repairs the loss, as does using natural order at degree one.

The [signed comparator](../experiments/choosing_the_next_pair_from_unfinished_signed_clauses.py) repeats the first check to allow a contradictory control with the same sizes. At $`H=12300800`$ the affected turn forbids $`(0,1)`$ on $`(1,24181)`$. Changing the fifth planted site alone to zero and recalculating the signs recovers a checked word even at ternary degree one. Reversing just the repeated check makes all three tested readers reject. These are direct checks of the ordered caller using the [same address convention](keeping-a-live-prefix-by-testing-the-unfinished-clauses.md#from-a-signed-packet-to-the-next-reply). They do not assume small examples satisfy the growing expansion hypotheses.

Use Lean 4.19 with trust zero, warnings as errors and the pinned Mathlib path. Compile `ShortParityBoundary.lean` first. The two new modules are `MergingTwoSignedParityFilters.lean` and `BoundingTheVisibleParityRank.lean`. Their printed checks use at most `propext`, `Classical.choice` and `Quot.sound`. The full Fourier recurrence, transcript simulation, probabilistic estimates and application to the program are written proofs. The field effect rules out a proposed robustness of the calculation. It does not settle unrestricted FIND or either class objective.
