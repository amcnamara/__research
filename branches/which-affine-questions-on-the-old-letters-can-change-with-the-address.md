# Which affine questions on the old letters can change with the address?

December 17, 2026. BIAS, family 947, r1876. Working proof.

A trial can depend on the measurement rows. It can even ask again for the proposed address. Its possible answers may then have to change. Here is a limit on **how** they can change for the closed consistency test.

On a family of proper old inputs with a unique planted word, choose any list of at most $`N^{1/10}`$ affine questions about the old bits after seeing the clauses and rows. Use the same questions to compare proposed addresses. Count a response as surviving when adding it to the clauses with the proposal gives no contradiction by the rules below. Except on exponentially few measurement draws, the whole surviving response table at any address is a **translate of one fixed set by a linear function of that address**. The shift comes from a span of single-letter variations. In particular the number of surviving responses cannot distinguish the real pair. Every address survives the trial with no extra questions.

There is no prescribed order for inspecting or accumulating the old bits. We allow even a subexponential vocabulary of intermediate parity names chosen after the rows and clauses, different at different proposals. This removes the [fixed order menu](what-another-order-of-the-actual-old-bits-can-change.md). It preserves arbitrary local exchange across fields, real square deletion and the common Boolean meaning of old quadratic equations. It also allows the latter rule on **every** binary quadratic in the extended alphabet.

We use the [character classes in the parity-table argument](pruning-a-parity-table-on-the-two-actual-words-in-several-fields.md#odd-characteristic-and-characteristic-zero). There the private variation comes from a lifted formula. Here we need private changes **inside the original unique planted letters**, without a switch releasing other bits. Conditional on a legal pattern in a small part of the old clauses, we create these changes in two steps. The first contracts the boundary of that part. The second reserves a sparse collection of vertices whose incident rows can still be satisfied for either of two neighboring letters. These choices occur only in a proof of survival. No variations of the true satisfying word are asserted.

## Source and rules

Take the [genuine comparison](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with $c=1$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ old bits and $`R=26k(s+2)`$ raw rows of independent fair coefficients. Set
```math
  N=\lfloor(n-3)/55\rfloor,\qquad
  a=\lfloor N^{1/10}\rfloor,\qquad d=\lfloor N^{1/2}\rfloor .
```
Use the [55-bit letter encoding and unique planting](what-survives-every-address-on-unique-planted-letters.md#isolating-the-actual-old-letters) directly on these $N$ individual letters, remaining bits fixed pads. Values are residues modulo 29. On each triple require
```math
                  x_i+x_j+x_l-c_e\in\{0,\ldots,7\}.
```
Use every signed old clause. Set the outer guard to zero, or delete its private contradiction and keep its markers zero. At any proposed aggregate $z$ supply the consistent later values for a chosen endpoint. One may use both endpoint displays sharing the same old bits. The measured powers, suffix, later chains and all subsequent deterministic helpers take their actual corresponding values. Later rows have zero coefficients on the old bits and their private measurement chains. Every unfixed chain, copy and raw or partial sum computes an affine function of the old bits. This statement includes complemented names in any signed order.

Use the [dynamic rules](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#rules-on-the-actual-letters) with degree and local width $d$, including the binary field. Thus one can add equations by linear combination, Boolean reduction, multiplication by a variable with room for it, any joint semantic inference on at most $d$ names, and dropping real squares of degree within budget before simplification. The unrestricted joint semantic rule may take as premises all derived quadratic equations on the old bits over any fields, and all derived quadratics on **any** names over fields of characteristic two. It can output any consequence of degree at most $d$. The rules can alternate arbitrarily.

Give each of the at most $a$ questions a name with its complete affine equation, implemented if desired by a circuit of XOR and copy gates. Allow additional intermediate names defined by arbitrary affine functions of existing names, including their implementing gates. Use at most $`2^a`$ total names including the print, which fits for large $k$. Here an added definition is an affine computation. It does not add a product name. The test asks about exhaustive derivability in these rules. This convention does not charge polynomial time for an exhaustive search.

## The planted incidence structure

For any fixed planted vector use $`M=\lceil C N\log N\rceil`$ independent triples on distinct letters, with translates as in the planting argument. Keep its guarantee that with high probability each change in $b$ letters violates more than $b$ rows. By the same binomial tail estimate the maximum site degree is $`O(\log N)`$ with high probability. Strengthen the expansion to
```math
                  20|V(J)|\gt39|J|,\qquad 1\le |J|\le h ,
```
where $`h=\lfloor N/(C_1\log N)^{20}\rfloor`$ for a sufficiently large constant $`C_1`$. In the earlier union bound use $`v=\lfloor39j/20\rfloor`$ for $j$ rows. The summand is at most $`[C_2(M/N)(j/N)^{1/20}]^j`$ and the sum is $o(1)$.

Delete one row per simple cycle using at most 16 row nodes in the bipartite incidence graph. With high probability the sets of letters of any two such cycles, including all third letters of the rows on the cycles, are disjoint. Otherwise there is a connected pattern of $`t\le32`$ rows with at least two independent cycles, using $`v\le2t-1`$ letters by counting the $3t$ incidences. For each of the finitely many shapes the expected count is $`O(M^tN^{v-3t})=o(1)`$. Thus each letter loses at most one row. This preserves uniqueness and expansion, and includes deletion for any repeated pair. Fix such a source before the measurements. No property of the planted digits other than their prescribed placement was used.


## A small test before the private changes

Collect the $R$ individual raw outputs and the chosen questions as the vector $Y$ of at most $`R+a`$ bits. Write its formula on the old alphabet as
```math
                Y=b+\sum_i f_i(x_i)
```
with $`f_i(0)=0`$, moving constants and pad contributions into $b$. For a binary coefficient vector $w$, its support is the set of letters where $`w^T f_i`$ is not identically zero. This uses the whole letter function, including the split wires. It removes local identities such as the XOR of all one-hot indicators.

Put $`T_0=\lfloor N^{1/5}\rfloor`$. Starting with no held vertices or rows, do the following until no change is possible.

* When a combination of the rows of $Y$ has between one and $`T_0`$ support positions outside the held set, hold those positions.
* For a nonempty family $J$ of remaining rows which, together with already held rows, fits the bound $h$, hold its rows and vertices if it adds at most $`15|J|/8`$ vertices.

This second operation takes precedence until no longer applicable. Make all choices independent of the answers and proposal. Compare the span closure for lifted linear forms in [ECCC TR26-018, Section 2.8](https://eccc.weizmann.ac.il/report/2026/018/download/#page=12). Here the extra requirements are a minimum support off the held part and expansion at its boundary.

The first operation strictly decreases the dimension of the span of functions restricted to the unheld letters. It adds at most $`A=(R+a)T_0`$ letters in total. With $t$ held rows on $v$ vertices we have $`8v\le15t+8A`$. Thus $`t\le14A`$ and the held set $U$ has size at most $`28A`$, by expansion. This applies throughout, so we never fill the row budget. Every remaining set of $j$ rows through $`\lfloor h/2\rfloor`$ meets **more** than $`15j/8`$ letters outside $U$.

Let $H$ be the binary column space generated by
```math
                       f_i(x),\qquad i\notin U,\quad x\in\mathbb Z/29 .
```
Our test for a response at $z$ is the following. Use a legal assignment on $U$, satisfying all contained rows. Check whether
```math
                Y\in b+\sum_{i\in U} f_i(x_i)+H                    \qquad (1)
```
is compatible with the response and the prescribed aggregate sums of the raw outputs. Both the raw outputs and the legal assignment are existential. This test uses precisely the same $U$ and $H$ for all proposals.

If this test fails the proof system refutes. Inside each 55-bit letter every true local affine identity is available by local inference from its encoding with the pads. Full XOR and copy clauses give their affine equations. For each $`w\in H^\perp`$ eliminate all outside letters from $`w^T Y`$ by these identities and linear combinations in characteristic two. This gives (1) on the held set. Impose the aggregate sums in the same way, keeping just their results, the raw outputs, questions, pads and held letters. Together with the held rows these now contradict on $`55|U|+R+a+O(k^2) \lt d`$ positions. A local inference suffices. Conversely we will prove survival whenever (1) succeeds.

## Making many private changes at once

Fix a successful assignment to the held letters and a target value for $Y$. A boundary row touching $U$ has two outside letters, and all such pairs are disjoint by the remaining expansion on one and two rows. For a held value $u$ contract its outside pair to a formal vertex with value $x$. Use bases $x$ and $`c_e-u-x`$ on the two physical letters. Unpaired outside letters use their own base. One can add an independent zero or one to each physical base without invalidating a boundary row.

For any $t$ wholly outside rows take their $v$ vertices before contraction. Add every boundary row with both outside vertices present, say $r$ such rows. Since $`2r\le3t`$, for $`t\le h/8`$ the expansion applies to this union. Hence
```math
                           8(v-r)\gt15t+7r .
```
Contracting does not identify two vertices of a remaining row. Indeed that would already be a short cycle. There is no incidence cycle of at most eight rows in the contracted structure. Expand each contracted vertex along its boundary row where needed on such a cycle. The new boundary rows are distinct and not on the original outside cycle, producing a cycle with at most 16 rows before contraction.

Use ordinary graph distance on the new vertices, joining vertices in a common remaining row. Choose a set $C$ of centers at mutual distance at least 200. At each center choose a base letter uniformly, with the indicated opposite partner if present. Each of its physical letters can now add a separate private bit. Every other physical letter uses its base without increment.

A row touching a center has two unchosen vertices. These pairs are again disjoint by the distance and short cycle conditions. Contract them as well. Use one free formal value on the pair and set the other so that the translated sum of **bases** at the row is zero. This is possible by an affine map with slope $1$ or $-1$ since those are the slopes at the occurrences. The center contributes at most one increment. The first boundary rows continue to hold, even for two increments.

Here is the expansion check for this second contraction. For a connected family of $t$ rows on $v$ vertices, let $c$ count its centers. If $`c\ge2`$, traverse a tree spanning the rows in their incidence graph, returning to the start. Equivalently, inside each triple join one of its vertices to the other two, take a spanning tree and traverse it twice. The walk has at most $4t$ graph steps. Between successive first visits to different centers, including the return to the first center, at least 200 steps are needed. Thus $`50c\le t`$. If $`c\le1`$ and $`t\ge8`$, use $`8v\gt15t`$. If $`t\lt8`$, the incidence graph is a tree and $`v=2t+1`$. All cases give
```math
                          4(v-c)\gt7t .
```
Sum over connected components. Contracting disjoint pairs as before preserves this bound for the final outside rows through $`\lfloor h/32\rfloor`$ rows, and preserves distinct pairs by the short cycle condition. On these rows require the translated base sum to lie in $`\{0,\ldots,4\}`$. Every such local assignment meets the printed constraints. We may therefore use the [component calculation on 29 letters](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#what-a-low-degree-zero-means) with budget $`D=\lfloor h/256\rfloor`$. Write $X$ for these final formal letters.


## Which long parities retain a private bit?

The following choice is made after fixing the print, the questions, the response, and the entire vocabulary used by a proposed proof. Each physical name, including every raw prefix or newly defined parity, has an affine description on old bits with constants. Substitute one-hot and split functions, always counting support on **physical letters outside** $U$ before contractions. For a parity $p$ write $`J_0(p)`$ for its binary mask on the private bits. Every name now reads
```math
                    f_p(X)+J_0(p)\cdot r\pmod2 ,
```
where $r$ consists of the private bits and $`f_p`$ is a constant plus an XOR of single-group functions. This formula is additive in $p$.

To choose centers independently mark each vertex with probability $`1/(2B)`$, where $B$ bounds the sizes of balls of radius 400 by a fixed power of $`\log N`$. Such a bound holds by the original maximum degree and the first contraction of disjoint pairs. Retain marks with no other mark within distance 199. Use independent uniform base letters as above.

A parity with support size $l$ meets at least $`l/2`$ different vertices before choosing centers. Greedily take at least $`l/(2B)`$ such vertices at mutual distances greater than 400. Each is selected independently with probability at least $`1/(4B)`$, since the deciding balls are disjoint. For one supported physical letter there, some neighboring pair changes the reading. Each base at that occurrence is equally likely, even if it is an opposite partner. Thus with independent probability at least $`1/(116B)`$ this vertex supplies a private bit read with coefficient one. There is no cancellation against its partner's different bit. By a binomial tail estimate the chance of at most four such bits is at most $`\exp(-\Omega(l/B^2))`$ when $`l/B^2`$ is sufficiently large.

Take $`T=\lfloor N^{7/10}\rfloor`$. Two union bounds give a choice with both properties below.

1. Every combination of $Y$ which is nonconstant outside $U$ sees at least **five** private bits. Indeed all such supports exceed $`T_0`$, and there are at most $`2^{R+a}`$ combinations.
2. For every sum of up to $`10d`$ named bits, adjusted by any combination of $Y$, if its private mask is zero then it has support at most $T$ outside $U$. There are at most $`(1+2^a)^{10d} 2^{R+a}`$ tests. The exponent $`7/10`$ leaves room for every fixed power of $`\log N`$.

By the first property the image of private changes in $Y$ is exactly $H$. Its annihilator is $`H^\perp`$. For every $X$ one can therefore solve for private bits to obtain the prescribed $Y$, by (1). Use a fixed linear right inverse on $H$ and write $u$ for uniform independent binary coordinates of the remaining kernel. Each parity now reads
```math
                         g_p(X)+J(p)\cdot u .                       \qquad (2)
```
Again $`g_p`$ is affine in the group indicators and additive in $p$. Whenever $`J(p)=0`$, the private mask before solving is that of a combination of $Y$. Subtract it to eliminate the private mask and add back its fixed answer. This shows that among the listed sums, those with $`J(p)=0`$ use at most $T$ groups each.

We need two refinements.

* In the span of any $d$ names take the subspace with $`J(p)=0`$. Choose the adjustment by $Y$ linearly, using a section on the old private masks. The union of the physical supports of these adjusted sums has size at most $`2T`$. A uniform subspace element uses each site in the union with probability at least one half by additivity modulo constant functions. Thus all these $`g_p`$ together need at most $`2T`$ groups.
* For two parities each on at most two **old bits**, equal residual masks imply equal initial private masks. Otherwise the difference would read between one and four private bits in a combination of $Y$. This is where the first bound needs more than mere surjectivity.

Neither probabilistic choice changes the print or requires guessing any feature of the planted word.

## The joint proof invariant

Write $`\mathcal R`$ for the [vector map on functions of the final groups](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#what-a-low-degree-zero-means). We recall the facts used here. A sum of terms supported on at most $D$ groups per term has a vector, linear in the function. A zero function on the unrestricted product has zero vector by expansion in a product basis. For a function on a small common set the vector is zero precisely when the function vanishes at every legal assignment on the closure of that set. A zero vector remains zero after multiplication by a single-group function provided every term has room. Successive multiplications therefore allow an additional function on $r$ groups if there is room for $r$. In the real positive representation the empty component of a square is the sum of the squared component norms of its parent whenever the paired terms fit. Finally if each term uses at most two groups, zero vector implies vanishing **everywhere**, including illegal assignments, by [varying the singleton weights](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#specializing-the-singleton-weights). We use $`10T+10d\lt D`$ throughout.

In characteristic two substitute (2) with **any affine section** of the free bits $u$ as functions of group indicators. For example one can use arbitrary XORs of single-group functions with constants. Require the substituted line to have vector zero for every such choice. A line of degree $j$ uses at most $j$ groups per term. A multiplier costs one group. Zero is preserved under linear operations and Boolean reduction.

In every other characteristic write a line in characters on the Boolean cube of names, with coefficients $`b_p`$ at parities of length at most $d$. Write $`s_p=(-1)^{g_p(X)}`$. For each residual mask $j$ occurring among these parities choose a representative $`r_j`$ of length at most $d$, with zero for the zero mask. Take these representatives across all lines. Require the following functions to have zero vector:
```math
              P_j=\sum_{p:J(p)=j} b_p\, s_{p+r_j}.                 \qquad (3)
```
Each term uses at most $T$ groups. These are the coefficients of the characters of $u$ divided by the common sign $`s_{r_j}`$. Changing representative multiplies by a function on at most $T$ groups and preserves zero in either direction. Multiplying by the character of one bit $b$ of the vocabulary sends class $j$ to $`l=j+J(b)`$ and introduces the factor $`s_{r_j+b+r_l}`$ in (3), again on at most $T$ groups. This proves the multiplication rule, as a bit is half of one minus its character. Charge each resulting line afresh using its actual degree. No high-degree polynomial expansion of a long parity in the old bits is required.

Over the reals the constant character of a sum of squares after substitution (2) has coefficient
```math
                              \sum_i\sum_j (P_{ij})^2 ,
```
where (3) is applied to each parent. The factors $`s_{r_j}`$ disappear by squaring. If the sum of squares is a line, its zero class has zero vector, so taking the empty component gives a sum of nonnegative squared norms equal to zero. Every parent therefore meets the invariant, including the nonzero classes.


### Local truth across the fields

Fix at most $d$ names. Take parities of them whose residual masks form a basis of their residual span. Denote their answer bits by $v$. For each formal $X$, all values of $v$ are possible by varying $u$. Every original name in the set reads a linear combination of $v$ plus a function on the same at most $`2T`$ groups, by the first refinement. Use the closure of these groups, adjoining up to three further sites if needed to check an original clause. Then the invariant on a line in these names is equivalent to vanishing at every legal assignment there and every $v$.

In characteristic two each fixed value of $v$ can be enforced by an affine section for $u$. Indeed the right sides of the independent binary equations are affine in group indicators, so a fixed linear section works. This proves necessity by local truth. Conversely expand the line as a multilinear function of $v$ with coefficients on those groups. Vanishing at every $v$ gives zero vector for every coefficient. Substituting arbitrary affine sections for $u$ makes each coordinate of $v$ affine in the indicators. The extra multiplications cost at most $d$ groups per term. This proves sufficiency.

In other characteristics choose a representative within the span of the local names for each class present. The coefficient normalized by this representative uses only the common set of groups. The characters of $u$ are linearly independent and the normalizing signs are nonzero, so the same equivalence follows. Reverting to the fixed representatives preserves zero.

This equivalence proves the joint local inference rule. It also checks the initial equations. The old rows hold on the legal closures by the contractions, the encodings have their ordinary values and the affine circuits hold by construction. The raw answers have the desired aggregate and all later deterministic values are the specified ones. Each fixed response therefore satisfies its pin. Padding clauses have the same property.

### Unlimited quadratic premises

In characteristic two a quadratic in any names under a constant choice of $u$ has terms on at most two groups. It therefore vanishes on every formal $X$ for every $u$. In all other characteristics apply (3) to an old quadratic, choosing a representative from its own support in each class. All terms in that class had the **same** original private mask before solving for $Y$, by the second refinement. Factor out that common private sign before solving. What remains is a sum of functions on at most two groups per term, since the original monomials use at most two old bits, each either on one group, on a private bit or fixed. This sum has zero vector. Indeed (3) with the chosen representative differs from it only by the representative's own factor on at most two groups. Multiply by that factor again. Specializing singleton weights now gives zero for the sum on every formal assignment. This holds in each class, hence for the original quadratic everywhere under (2).

Thus all allowed premises of the unrestricted rule hold simultaneously for all $X,u$. Any semantic consequence vanishes there as well. In characteristic two this gives zero functions for all sections. In other characteristics character independence gives zero functions in (3). The invariant has survived every rule, whereas the constant one has nonzero vector. This proves the exact test.

[ChoosingPrivateChangesOnTheOldLetters.lean](../lean/ChoosingPrivateChangesOnTheOldLetters.lean) at `168a68ab2` checks the size and spacing estimates, contraction count, neighboring change, joint support bound for an additive group and normalization identity. Lean 4.19, trust level zero, standard axioms. The construction of the formal laws, existence arguments, proof simulation and application to the signed input are mathematical arguments here.


## The difference on the two displays

Except with probability $`2^{-\Omega(N)}`$, each nonzero combination of raw outputs has physical support at least $`N/4`$ in the old alphabet. Just compare the 55-bit words for letters zero and one. On each letter their change has independent fair dot product with the combination. Use a binomial tail estimate and sum over fewer than $`2^R`$ choices. This is a statement about the actual measurements. The independent selection of centers above was an existence argument and adds no failure probability.

Consequently, whatever $U$ was used, $H$ projects onto the full raw output space and hence onto all aggregate coordinates. Choose a linear right inverse $L$ in $H$ for the aggregate map. Denote by $`\pi`$ the projection to the question coordinates. If $`A_z`$ is the set of surviving responses at $z$, (1) gives
```math
                 A_{z'}=A_z+\pi L(z'+z).
```
This holds simultaneously for all choices of the questions and all allowed intermediate vocabularies. The sets are nonempty since there is an actual old word at the real address. For a bounded score in $`[-1,1]`$ using the proposal only through translation-invariant statistics of such answer sets, the [matched difference](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) satisfies $`|\Delta|\le2^{-\Omega(N)}`$. This includes adaptive selection using those same statistics. In particular it is below the signed scale at $c=1$.

If a menu of at most $`2^a`$ lists of questions is chosen independently of the measurement coefficients, even after seeing the old source, **the responses themselves agree** except on an event of the same order. Include any combination of the fixed questions in the distance test for a nontrivial raw combination. Its comparison between zero and one at each letter is still an independent fair bit. The extra union bound costs at most $`2^{2a}`$. Thus no relation in $`H^\perp`$ has nonzero raw coefficients and $L$ can be chosen with zero question coordinates. This statement also covers fixed pins at old positions.

A question chosen from the raw rows can instead make $`\pi L`$ nonzero. For example asking the XOR making the first aggregate, with its prescribed constant, gives just that bit of the proposed address. Counting absolute responses at a chosen label or reading the labels themselves is different from counting the whole surviving set. In these situations (1) is a description, without a small-gap guarantee. The argument gives no lower bound on arbitrary readers of the signed input. It does not resolve the constant-gap objective or either complexity class comparison.
