# What crossing two reversed ternary links costs in proof degree

December 15, 2026. Family 947.

**Result.** Rejoin two reversed links and ask for the sum of three readings on the positive drawing. The scalar polynomial-calculus degrees agree. For exact-one indicators the choice of translation matters. Fixing the sum of the two rejoined readings to zero preserves degree above a floor of two. Removing that normalization or fixing one of the two readings to zero changes refutation degree by at most one. Yet even on honest solutions to a single public request, a simultaneous affine representation of every translated option can require linearly many extra names.

On the [step-two cycle](../experiments/reading_a_ternary_sum_along_a_cycle_of_short_and_long_links.py) **every false single request** of this form takes degree three on projected readings, slopes and native indicators, and four on the signed clauses. The lower bound for native indicators uses a rank test on five consecutive blocks of variables. The [decision and witness procedure](when-two-ternary-reversals-must-both-move.md) for these cycles is already available without proof search.

[Actual option tests](../experiments/transporting_every_ternary_option_after_crossing_two_links.py) · [Local rank certificate](../experiments/quadratic_survival_by_five_blocks_of_ternary_moments.py) · [Formal selector and propagation lemmas](../lean/SelectingAnAffineProofTranslation.lean).

## The coordinate change

Use the [two-reversal construction](../experiments/reading_a_ternary_arc_when_two_negative_links_cancel.py). In the positive graph every exterior link takes the centred reading of its sender to its receiver unchanged. On the second graph swap the destinations of two distinct links $`g,h`$ and negate both transfers. The two derivations below use the correspondence, after the public reconstruction. They do not need a solution.

Use [the square equations](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name) over $`\mathbb F_3`$. Each square has centred readings $`(X,Y,Z,T)`$ satisfying conservation and $`(X-Y)(Z-T)=0`$. The slope presentation also retains all internal readings via affine offsets and slopes of colour permutations. The native presentation uses three Boolean option indicators per edge, the exact-one rows and the pair conflicts. Use formal polynomial calculus including field equations at their actual degrees, charging each multiplication before addition. All statements about degrees concern the root, unless a split is specified.

Write $x$ for the positive readings and $y$ for those on the crossed graph. A prescribed reading $`y_e=c`$ becomes a single equation on the positive graph. Repetitions in the sum count.

```math
M_e(x)=x_e+x_g+x_h=c,\qquad
\lambda=x_g+x_h,\qquad y_j=x_j+\lambda.
```

The shift also applies to every internal colour. In characteristic three, $`y_g+y_h=0`$, and the incoming value $`-y_g`$ is exactly $`y_h`$ as required at the old destination of $h$. The other incoming value agrees in the same way. Conversely summing the crossed conservation rows gives $`2(y_g+y_h)=0`$. Thus the crossed readings themselves work in the positive graph with $`x_g+x_h=0`$. Subtracting $`y_g`$ everywhere gives the representative with $`x_g=0`$. The sum $`M_e`$ is unchanged by any common translation.

Let $P$ denote the positive system with the sum request, $`P_g`$ the same system with $`x_g=0`$, $`P_*`$ the one with $`x_g+x_h=0`$, and $N$ the crossed system with the direct request. All four scalar systems simulate each other by affine substitution. In particular differences within a cell and the slopes are unchanged by translation. In slope coordinates one adds the translation to each offset. Port equations agree by the crossed sum just derived. In the projection the pair products pull back unchanged modulo linear rows, with each correction costing at most two. Field equations of affine forms follow by Frobenius, used only at caps at least three. The linear subsystem transforms in both directions at degree one. This proves equality of the scalar degrees separately in each presentation.

## Native proof transfer

Write $`D(F)=\max(2,\deg_{\rm PC}(F))`$ for the false trials. Then

```math
D(N)=D(P_*),\qquad
D(F)\le D(P)\le D(F)+1\quad (F\in\{P_*,P_g\}).
```

Correction on December 15. The original display at `2a2bd5c23` reversed the roles of the two degrees. Adding the normalization to $P$ can lower the refutation degree by one. This direction follows from the proof below. The exact degrees on the step-two family are unchanged.

First, a reading $u$ is the linear weighted sum of its three option bits. Its option at $a$ equals $`1-(u-a)^2`$ by [the degree-two indicator calculation](one-link-option-or-two-interior-colours-on-a-ternary-tour.md#what-counts-as-one-name). Affine pinning of the reading and pinning its option are interchangeable at a floor of two. In particular under $`u+v=0`$ the option at $a$ is equal to that at $`-a`$ on the other wire. Subtract their squares and factor out $`u+v`$. This is a degree-two derivation of a **linear** equality. Multiplication of the resulting line by one bit still costs two. Vertex-colour totals and every pair product at a changed destination therefore transfer at two, even for a pair of changed incidences. Conservation is a linear combination of the original totals. This proves the first equality, including a coincident destination cell. The unpinned systems have the same correspondence without the requests.

For the other comparisons the lower inequality follows by adding a normalization. For the upper inequality simulate a normalized proof in $P$. Use three fixed translations and carry each line multiplied by its selector.

- For $`P_g`$ select the option $`x_g=i`$ and translate all readings by $`-i`$.
- For $`P_*`$ select $`x_e=i`$ and translate by $`c-i`$. The translated normalization becomes $`x_g+x_h+2(c-i)=0`$. Multiply by the selector and use the sum request and its selected value of $`x_e`$.

An option $E$ at $i$ satisfies $`E(u-i)=0`$ by the pair rows. Both selected normalizations thus cost two. A fixed translation merely permutes option labels, including all internal edges. The remaining translated axioms times $E$ cost at most three. Every subsequent multiplication distributes over the affine image of the multiplying variable. For an actual source product at degree $d$ the parent, unless zero, has degree at most $`d-1`$. Including $E$ costs at most $d$ on the parent and $`d+1`$ on the product, even after arbitrary earlier cancellations. Sum the three selected conclusions and subtract the total row. This is one proof on the original root. Separate branch checks alone would not imply the bound. The construction uses three copies and no new selector variables. At fixed degree it has polynomial cost. The translation of a permutation uses one term per old bit.

[Atserias and Ochremiak, version two, Lemma 7](https://arxiv.org/pdf/1711.07320v2#page=21) requires Boolean evaluations and bounded unit-coefficient substitutions. Its general linear degree bound does not give this additive accounting. The proof above uses the [formal affine degree lemma](../lean/AffineSubstitutionInPolynomialCalculus.lean), with `weighted` and `allThree` checking the selected step and conclusion.

For the compact signed clauses, each square contributes four cubic vertices and six edge groups. There are 18 option bits and 36 private majority bits per cell, with 90 ternaries. Use the [degree-four entrance](what-it-costs-to-read-a-ternary-slope-on-a-signed-cover.md#the-fourth-degree-suffices-on-every-table) before using the native simulation. A direct signed unit can instead use two fresh names and four clauses. Their violation sum gives the unit. This is an upper transfer from native proofs to the print. The native degree estimate by itself gives no converse for arbitrary raw proofs.

## What happens to the actual names

On anchored positive words let $U$ be the span of the constant and all option bits, including all interiors. Let $V$ be the corresponding crossed span on the same words after the moving translation. For each edge the constant, its reading and its square span the same functions as the indicators with the constant. The next table gives the ranks of $`U,V,U+V`$ in order. The request is for one in centred coordinates, with exactly one specified link and no prior requests.

| Clauses | Reversed links | Requested link | Before request | After request | Hits by value of the first negative tail |
|---|---|---:|---|---|---|
| 720 | 3, 4 | 11 | 21, 28, 29 | 13, 13, 13 | 0, 18, 0 |
| 1,170 | 22, 5 | 23 | 47, 51, 67 | 45, 45, 60 | 32, 121, 23 |
| 1,170 | 22, 23 | 23 | 47, 49, 67 | 33, 33, 33 | 0, 0, 92 |
| 1,170 | 22, 23 | 0 | 47, 49, 67 | 43, 43, 57 | 149, 13, 22 |

The positive lists are `MISS` and `FIRST` in the [test](../experiments/transporting_every_ternary_option_after_crossing_two_links.py). They have 47 and 555 anchored covers before the request. Each was lifted through all original rows with majority bits equal to the complements of their associated rare bits. Both shuffles 37 and 38 passed in both presentations. A proposed affine lift allowed to read those majority names must still work on these canonical words. In the second row at least fifteen more independent scalar names are needed in **each** direction after the request. By comparison one quadratic definition per target option suffices by squaring its translated reading.

Changing the two reversed positions of `MISS` to 3 and 11 gives no hits on link 11. The original signed requests $`-31,-204`$ then have projected cubic quotient dimensions 37 and 26 through degrees three and two. Quartic projection and cubic slopes and native equations refute. Native quadratic closure survives. The 188 alternating cubes for each sign give the raw degree-four lower bound. This is a different pair of reversals from the 18 hits.

## Linear growth even on a single live request

Take $k$ copies of `FIRST`. At receiving sheet $s$ the arrivals of links $`0,2,6`$ come from the next sheet cyclically. Cross and negate only 22 and 5 in sheet zero, asking for 23 there. The two thirteen-cell blocks before and after crossing are simple with only singleton four-edge cuts. The three moved edges form a matching. The positive alternating tour has net displacement a unit per lap. Indeed the forward half contains 0 and 2 and the reverse half contains 6.

Both larger graphs still have only trivial cuts of size at most four. Each sheet with the matching deleted has edge connectivity at least three. A small cut splits at most one sheet. Whole sheets on either side of that sheet must agree, since a change costs another three. If no sheet is split, a proper cyclic change costs at least six. Otherwise take the side lying inside the split sheet. Crossing to the other sheets costs one for each removed matching endpoint in that side, so the cut costs at least the original boundary. The original complement of a singleton contains both ends of a removed edge and hence pays strictly more than four. This leaves only singletons. No switching can reduce the two reversals to one or zero, since that would give a cut of size at most three.

For the forward lower bound choose two positive anchored base words satisfying the sum request, agreeing at $`(0,2,6)`$ with values $`(0,1,0)`$ and taking the two values 1 and 2 at link 5. For the reverse bound take two crossed words with moved values $`(0,0,0)`$ and again 1 and 2 at link 5. The finite check finds both pairs. The crossed words are also legal on the positive chart, since the two marked values sum to zero. In each experiment choose either word independently in every sheet. All moved values agree, so every such combination works. The translation to the other chart is determined by the choice on sheet zero.

Every source name on the canonical lift depends on just one choice. Take mixed differences between the choice at zero and the choice at each other sheet. They kill the entire source span. For the target squares of link 5 on the other sheets the resulting matrix is twice the identity. Indeed each target reading there adds the value of link 5 in sheet zero to its own value. Thus $`k-1`$ further scalar names are necessary in each direction for **this simultaneous map**, even allowing arbitrary functions as the extra names. This says nothing about a different procedure returning one word. The two directions were verified on signed files through 12,870 clauses, using just the rows needed for the mixed differences.

## Every false request on the step-two cycle

Here the positive graph has $`n\ge5`$ cells. Links $`a_i,b_i`$ advance one and two steps respectively, cyclically. Use the same sum query including the two reversed links. The [cycle test](../experiments/reading_a_ternary_sum_along_a_cycle_of_short_and_long_links.py) supplies the decision. To see its scope, conservation gives a common value

```math
T=a_i+b_i+b_{i-1}.
```

Write $`d_i=b_i-b_{i-1}`$. The cell at $i$ requires $`(d_{i-1}-T)(d_i+T)=0`$. At $`T=0`$ the indicators of two or three consecutive positions of $b$ always work. Differences of those vectors span the full $b$ space. Hence a linear query missing a nonzero value must kill all the $b$ coefficients after eliminating $a$. Otherwise one of these words gives a nonzero value and can be scaled. The query in question counts three links with multiplicity, including at least two distinct ones. If the short and long multiplicities are $`s_i,l_i`$, cancellation requires $`l_i=s_i+s_{i+1}`$ modulo three. A single short occurrence gives exactly its two adjoining long occurrences. With two shorts the right sides sum to four as integers and no residue wraps. With three shorts and no longs one would need alternating nonzero entries all around the cycle, impossible with three occurrences. With no shorts there would have to be three copies of one long link. Thus the only candidates are the terms of $T$ in some order.

For $`T=c\ne0`$ put $`r_i=d_i/c`$. At each position the equations give the next instance of

```math
F(i,j)=(r_i-1)(r_j+1)=0.
```

The formal lemma `through` combines two rows in degree three.

```math
(r_i-1)F(j,k)-F(i,j)(r_k+1)=-2F(i,k)=F(i,k).
```

Go forward and backward from one reference index to get both orders with that index in linearly many steps. Subtraction gives equal increments and the diagonal gives their square equal to one. The sum of the increments vanishes. This refutes when $`3\nmid n`$. Otherwise $`b_i=ic`$ works, and a common translation supplies the requested normalization. At the projected quadratic cap the leading terms $`d_i d_{i+1}`$ are independent modulo the sum of the increments. A homogeneous linear multiple of the sum with no square terms has all its coefficients zero. After enforcing either normalization the increments still range over that hyperplane before the products are imposed. So the projected degree is exactly three.

In slopes, each cell gives its product at cap three by the [four internal squares](one-ternary-product-or-a-split-at-six-crossing-links.md#the-interior-square-and-its-replacement). After deriving the product, the propagation can reuse it at degree two. Native indicators supply the slope equations at cap three. The following lower bound handles all the extra indicator names.

### A local invariant for quadratic proofs

Use the [rank certificate](../experiments/quadratic_survival_by_five_blocks_of_ternary_moments.py). Work first with positive links. It suffices to exhibit an affine substitution such that all linear rows hold, and the span of all substituted Boolean equations contains no nonzero line of degree at most one. In a sum-one triple every pair product follows by a linear combination of the three Boolean equations after linear elimination. This uses invertibility of two. Thus that span contains all axiom images usable at cap two. A multiplication can only use an affine parent, whose image in the span must be zero. Induction handles all reuse. Additional restrictions chosen in the substitution need no derivations.

For an edge encode the three option bits by affine forms with first and second moments $`x,s`$ in the raw label order.

```math
(1-s,-s-x,x-s).
```

These sum to one. At a cubic vertex the three pure totals are equivalent to the sum of first moments being zero and the sum of second moments being two. Translation by $t$ changes a second moment to $`s+2tx+t^2`$. No assumption $`s=x^2`$ is made on the free variables.

Use the four variables $`(b_i,A_i,B_i,W_i)`$ at each cell. Take $`a_i=c-b_i-b_{i-1}`$. The transmitted raw readings of the two links are $`a_i,b_i+2`$ with second moments $`A_i,B_i`$. At the receiving end the long link is shifted by minus one, so its second moment is $`B_i+b_i`$. The top left interior transmits $w$ with moment $`W_i`$ and receives the shift by one. Set

```math
w=-(A_i+B_i-A_{i-1}-B_{i-2}-b_{i-2}-1),
\qquad Q=1-A_{i-1}-W_i-2w .
```

The four transmitting interior readings and their second moments in row order are

```math
\begin{array}{c|c}
w&W_i\\[0pt]
-a_i-w&2-A_i-W_i\\[0pt]
-a_{i-1}-w-1&Q\\[0pt]
-b_i-2+a_{i-1}+w+1&2-B_i-Q
\end{array}
```

Substitution checks both moments at each vertex, including the shifted top left edge. This gives eighteen Boolean rows per cell with variables from indices $`i-2,i-1,i`$.

Without a normalization use these variables directly. Either normalization fixes a single short or long reading, since the sum query is fixed. By cyclic permutation and a constant translation it suffices to test $`a_0=0`$ or $`b_{-1}=1`$. Both set the relevant raw value to zero. Use the following extra affine restrictions to make the Boolean span stable. Entries in each list are set to zero. Write $`p=1`$ if $`c=1`$ and $`p=0`$ if $`c=-1`$. These are exactly `stub` in the certificate.

```math
\begin{aligned}
a_0=0:\quad &a_0,\quad A_0,\quad -B_0+B_{-1}-p(b_{-1}+1),\\[0pt]
&-A_0+W_0-1,\quad A_0+A_1+B_1+W_1-b_{-1}-B_{-1}-1.\\[0pt]
b_{-1}=1:\quad &b_{-1}-1,\quad -A_0+B_0-p(b_0+1),\\[0pt]
&-B_{-2}+A_{-1}+p(b_{-2}+1),\quad B_{-1},\\[0pt]
&-b_0+A_0-b_1+A_1-B_1-W_1-p,\\[0pt]
&b_{-3}+B_{-3}-A_{-1}+B_{-1}-W_{-1}+1.
\end{aligned}
```

For both choices of $c$ and lengths 5 through 11 the rank of the quadratic parts equals that of the full Boolean equations. In order of no restriction, short and long, the ranks are $`18n,18n-20,18n-26`$. At eleven they are 198, 178 and 172. These are finite elimination checks. `tier` divides mixed columns by two in both matrices, an invertible column scaling.

Here is why eleven suffices. The extra linear restrictions involve only variable blocks $`[-3,1]`$. Suppose a combination of the Boolean rows loses all quadratic terms. For a cell $j$ whose window $`[j-2,j+2]`$ misses those blocks, keep only quadratic monomials entirely on its five free blocks. Only rows from the seven cells $`[j-2,j+4]`$ can contribute. Their restricted leading rank is 82. Dropping the eighteen rows at $j$ leaves rank 64. This is the fixed check `isolate` with $`j=4`$ on eleven blocks. The leading terms are independent of $c$. Consequently all coefficients at such $j$ vanish. Only cells $`[-5,3]`$ remain and their variables lie in $`[-7,3]`$. Those eleven indices are distinct at every larger size and have exactly the same remaining rows and restrictions. The equality of ranks at eleven shows that the entire combination vanishes. This proves stability for every length.

Hence the native degree is three in the free and normalized positive systems, and also on the crossed graph by the degree-two identification. A slope proof of degree two would transfer to native indicators at two. The raw signed clauses have degree four by the entrance and the [alternating-cube obstruction](before-counting-a-signed-colour-once.md#what-cap-three-misses-on-the-existing-signs) with the one directly requested option.

### Verification and limits

The two scripts test different operations. The first measures both signed images of the actual words. The second checks the five-block ranks, the three normalizations and crossed closure directly through length eleven, with direct cubic native checks at five and seven. Both nonzero requests, three assignments of the requested link within the exceptional triple, and both shuffles give 84 signed tests through length eleven. The public reader was also replayed at 31, 33 and 127, through 11,430 clauses. Its criterion and the two-reversal recognition are credited to their respective linked implementations. No large native Macaulay matrix is needed for the general lower bound.

Both scripts passed from a clean signed archive. Lean 4.19 at trust zero checked the three [formal lemmas](../lean/SelectingAnAffineProofTranslation.lean) using `propext`, `Classical.choice` and `Quot.sound` with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The affine substitutions, extension of the finite ranks and growth of the necessary name count are mathematical arguments. The result prices the specific change of coordinates and these formal proof systems. It gives no unrestricted search lower bound.
