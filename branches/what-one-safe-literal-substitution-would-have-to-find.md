# What one safe literal substitution would have to find

There is a sharp distinction between copying one bit and reading two bits to justify a [safe prohibition](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md). All updates in this note are simultaneous functions on the **Boolean target vector**. The procedure choosing the ban may see the original signed program, the supplied table, all clauses, history, relaxed views and paid earlier examples. It may choose any eligible pair and any of the four patterns.

A repair sends **every** satisfying vector with the chosen pattern to a satisfying vector avoiding it. Call a repair literal if each output is a constant, an input bit, or the negation of an input bit. There is **no** restriction on which inputs are read or how often. No proof or success test for the repair is required. This is one fixed substitution, independent of the threatened vector.

Here is a family of calls with the following properties.

1. The live promise is satisfiability of an arbitrary source formula. On every live call, all four patterns of **every** full pair also occur in actual solutions. No two active positions are equal or complementary across the solutions.
2. A deterministic polynomial procedure from the given rows supplies a prohibition and one repair. Each output is affine in at most **two** old bits.
3. A deterministic polynomial procedure supplying a prohibition and **one literal repair** on every live member would suffice for deterministic polynomial SAT search. In fact no verification of the supplied map on dead inputs is needed.

This addresses direct choices by substitution redundancy. It is no obstruction to the bare safe choice, which is easy on these very calls. It does not price a sequence of inferences, maps on additional private sites, or the use of different substitutions for different solutions.

## Why this test

The earlier [overwrite](when-every-pair-repair-has-to-give-a-whole-sat-witness.md) and [unary change](how-many-bits-must-read-a-different-site-to-repair-a-lost-solution.md) arguments left copying other inputs open. The [permutation obstruction](when-permuting-every-site-cannot-repair-one-pair.md) left a simple repair after merging repeated names. This test grants both operations. The steering question was whether a solver could always find *one* direct substitution without effectively solving SAT. A positive answer on the present family would itself supply the search algorithm.

The relevant form of [substitution redundancy, Definition 2 in Simplify, Order, Break, Repeat, SAT 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol377-sat2026/html/LIPIcs.SAT.2026.4/LIPIcs.SAT.2026.4.html) uses a map of variables to literals or constants and a propagation check. The semantic implication of the check is enough here. A solver using other variables for its update needs a separate transfer to this domain. The analogous bitwise tampering and permutation guarantees in [Agrawal et al., ePrint 2014/841, Theorem 1](https://eprint.iacr.org/2014/841.pdf#page=7) address a decoded message. Our test charges even a change that leaves that message intact and allows the same input to feed arbitrarily many outputs. Searches under propagation redundancy, finding redundancy witnesses, bitwise tampering with copies, non-malleable codes and permutations suggested these controls. No priority claim is made.

## The small source inside the call

All arithmetic on bits is over the field of order two. Start with proper 3-SAT of bounded occurrences. This suffices by replacing each occurrence of a variable by a new variable and adding a cycle of implications to identify the copies. For at least two copies, impose each implication as two proper clauses with opposite signs of a fresh padding variable. Use no implication for a singleton. The usual conversion to proper 3-SAT precedes this step.

Use the [three shares and six private chain sites per falsifier](how-many-bits-must-read-a-different-site-to-repair-a-lost-solution.md#primary-variables-that-can-realize-any-pair) **only**, without the later masking layer in that note. Denote the resulting primary sites by $`p_t`$, including two additional independent keys whose joint value `11` will be forbidden by the history. Write $m$ for their total number. They determine an assignment of the original formula by reading the parities of the three shares. We use two facts.

* Above any fixed satisfying source assignment, every pair of primary bits other than the key pair admits all settings. Each key value is possible.
* There is a product of independent finite choices generating genuine primary words over that fixed assignment. For each source variable choose two shares freely and complete the third by parity. For each length-nine falsifier clause independently select a valid completion of its private chain conditional on the shares. For example use an independent index from 1 to 64 taken cyclically through the list of legal completions in sorted order. The pair of keys uses one choice among its three legal values. Every primary bit is nonconstant, depends on a bounded number of choices, and each choice occurs in a bounded number of such dependency lists. These bounds are absolute by the occurrence restriction. The graph on primary sites joining overlapping dependency lists consequently has bounded degree. The choices will be used only in a proof over an unknown satisfying assignment.

## Mask positions and pair sums

Take $n$ free mask bits $`x_i`$ indexed from zero to $`n-1`$ with index arithmetic modulo $n$. We specify the required padding below. Associate two separate indices $`l_t,r_t`$ with each primary bit. All these indices are different. Form

```math
              b_t=x_{l_t}+p_t,\qquad c_t=x_{r_t}+p_t.
```

Use the list $W$ of all $`x_i,b_t,c_t`$, and include every sum of two distinct members. Reuse the position for each identical **formal linear form**. In particular $`x_{l_t}+b_t`$ is the original $`p_t`$. No sum of two different primary bits alone is introduced, since there is at most one companion per mask index. Two different positions having the same mask coefficients have offsets differing by one or two primary bits.

Let $M$ denote majority of three bits. On every triple of indices $`a,b,c`$ and every fourth index $d$ distinct from them we ordinarily provide

```math
               M(x_a,x_b,x_c)+x_d .
```

For signs we can add one to any of the first three arguments. Additions to all three at once just complement the output. We will sometimes also include specified single flips. Every such position costs six proper clauses and **no** further private site. Use

```math
    M(u,v,w)+z=M(u+z,v+z,w+z),\qquad M(u,v,w)=uv+uw+vw .
```

The three arguments on the right use the available pair sums. Each needed affine equation defining a pair sum or a companion takes the four proper clauses of an XOR. The only other orientations of the ordinary gate will be listed explicitly.

## Placement of the extra tests

The following deliberately loose constants make the argument uniform. Use

```math
  D_0=32,\qquad B=65,\qquad K=64 B=4160 .
```

Each index $d$ has two successors $`d+1,d+B`$. All indices carry their ordinary linear order as well. Set aside an initial interval $L$ of landmarks. It has one block of $`4K+20`$ consecutive indices for each bit of the binary index and one more such block for its complement. Thus the block values at $d$ encode $d$ in a binary vector of constant weight. Use the bit length of $n$ with leading zeros.

Choose a sufficiently large even $n$ polynomial in $m$. Use less than one tenth of the indices for the landmarks, the paired indices and all the additional reserved groups below, collectively. Require $`r_t`$ to be neither successor of $`l_t`$ nor vice versa. For instance take consecutive pairs with the two members spaced two apart in groups of four, leaving extra unused positions if needed. All reserved sets are disjoint. These size requirements and any absolute lower bounds below are met for all sufficiently large $`n=C(m+1)`$ with a fixed even $C$.

The next two replacements have priority over all sign additions. They introduce **only** the displayed gate at each replaced tuple.

* For distinct $`s,t,u`$, at triple $`l_s,l_t,l_u`$ with fourth index $`r_s`$, replace the ordinary gate by $`M(b_s,b_t,b_u)+c_s`$. Use pair sums of $W$ as above.
* For each primary bit reserve $`K+100`$ disjoint quadruples, also disjoint across the primary bits. At such a quadruple $`a,b,c;d`$ replace the ordinary gate by $`M(x_a+p_t,x_b,x_c)+x_d`$. Include the needed extra argument $`x_a+x_d+p_t`$ by one XOR with $`p_t`$. This associates index $a$ with this one primary bit. The pair of mask indices $a,d$ is unique to the quadruple.

At every other tuple keep the ordinary gate and apply the following rules for adding outputs.

1. If exactly one of the three indices is a successor of $d$, add the gate flipping the **smaller of the other two**. In this case there is no other addition.
2. When none is a successor, if precisely one triple member is a landmark, add the gate flipping that member if its block has value one at $d$.
3. Also when none is a successor, if the triple consists of $`j,j+1,i`$ with $j$ even and $`i=d+j`$ modulo $n$, add the gate flipping $j$. There is at most one such matched pair in the triple.

Reuse identical gates. Finally on 100 disjoint additional quadruples include the special output

```math
                          M(x_a,x_b,x_c+x_d).
```

This uses the same majority clauses. Its quadratic part has five monomials. Its purpose is to detect a common translation, which the ordinary fourth-index gates ignore.

The construction has $`O(n^4)`$ sites and rows. Every site is determined by the primaries and the masks. Choose the least twice-square target count covering the sites and rows, adding unused sites as dummies. In the binary history let each dummy imply both keys, then forbid `11` on the keys. The [earlier history argument](when-every-pair-repair-has-to-give-a-whole-sat-witness.md) applies. The dummies must end at zero. Every active pair except the two keys is full, all these pairs survive logarithmic peeling at sufficiently large sizes, and the earlier banks have exponential slack even at the intermediate bans.

## Genuineness including all introduced arguments

Fix the underlying SAT assignment. At each permissible primary word all positions other than the primary bits and dummies are balanced functions of the independent mask bits. This follows from the independent fourth bit at an ordinary gate, from the independent arguments at a special gate and from nonempty mask support in a linear position. Two balanced binary observations give all four patterns whenever their XOR takes both values. Even across different primary words, the two equal patterns have the same count at each word, and likewise for the two unequal ones.

For linear positions the assertion follows from the distinct mask supports or from the nonconstant difference of one or two primary bits at the same support, including the extra argument of a reserved gate. For nonlinear positions use the unique multilinear representation of Boolean functions over the binary field. Different quadratic parts distinguish the functions up to complement. Ordinary gates have a triangle of quadratic terms. Equal triangles with different fourth indices have different linear parts. At a fixed tuple, flipping just one of the three majority arguments adds the XOR of the other two, and distinct single flips also differ nonconstantly. The two kinds of replacements have no companions at their tuple. The special gates have distinct five-edge quadratic parts. This verifies every new pair. A primary bit and a nonprimary active bit use conditional balance. The primary pairs themselves were dealt with above.

## Analyse one proposed literal repair

Fix the pattern and a threatened genuine word. On the old inputs fix all mask indices used by its two observations, at most eight. If any such index is in a special four-index group fix the whole group. Write $D$ for this set of at most $`D_0`$ indices, fixed to their values in the word. Temporarily fix the primary word as well. All remaining masks vary independently, and **all these settings are threatened**.

Write $Y_v$ for the proposed new value of a site $v$. By hypothesis these functions satisfy the defining identities of the whole construction for every setting of the remaining masks. They are also signed old sites or constants. We will make use of both descriptions. We may further fix masks for some tests, always closing the fixed set under the special four-index groups.

Here are elementary restrictions on any old literal after the fixings.

* Its quadratic part has either zero, one, three or five monomials. A surviving triangle of three terms comes only from the first three indices of an ordinary gate, including the replacements. With signs fixed its function on the masks is balanced. The fourth bit is distinct and can be fixed or free. A single quadratic term comes from exactly two free indices among the three and may have the fourth as an additional free input.
* If affine it uses at most two free masks. Indeed a majority with at most one free argument has this property even after including its fourth bit. A special gate was either entirely fixed or left untouched.
* Each site has a known syntactic support of at most four mask indices. In particular identities of functions on these free inputs may be compared by setting all other inputs arbitrarily.

### A set with all pair sums available

Here is the preliminary size dichotomy. For a collection of old signed sites or constants whose pairwise XORs also have this form as functions on the remaining cube, there are at most two different quadratic parts. Two distinct nonzero ones would have a nonzero sum of even weight.

Within a class with the same quadratic part, subtract one member. The remaining affine supports have size at most two and pairwise symmetric differences of size at most two. The two-element supports meet pairwise. If there are none there are just singletons and the empty set. If they have a common point, every singleton must belong to every two-element support. With only one two-element support the union has size at most two. With at least two and a common point, subtracting that point leaves only singleton and empty supports. If there is no common point the two-element sets are contained in a triangle and no singleton is possible.

Thus either the class involves at most seven free masks in total, or each member is

```math
                   R+\epsilon_v+x_{\pi(v)} ,
```

allowing the last term to be absent. The common function $R$ depends on at most five masks, and $`\epsilon_v`$ is a bit. For the threshold take $`A=20|L|+100000`$. If neither class supplies more than $A$ distinct singleton indices in this description, the union of essential free masks of the collection has size at most $`2(A+7)`$. The argument applies to $`Y_{x_i}`$ for all $i$, as well as to any sublist of $`Y_v`$ for $`v\in W`$, since every sum in question has a site.

### Large case for the masks

Suppose the description supplies more than $A$ different singleton indices among the new masks. First it extends to **all** new masks with the same $R$. Indeed for any $d$ whose quadratic part differs, choose three representatives of distinct singleton indices outside the at most nine masks in $`Y_{x_d}`$ and $R$. Avoid the replaced triples at $d$. This needs only avoiding one specific triple and, if $`d=r_s`$, the representative $`l_s`$. On any ordinary triple with the three representatives, the majority has quadratic part equal to that of $R$ plus the triangle on the three chosen singleton indices. This uses

```math
                         M(a+R,b+R,c+R)=M(a,b,c)+R .
```

The new gate with fourth bit $`Y_{x_d}`$ would have nonzero even quadratic weight. Indeed the difference between the two quadratic parts already has odd weight by the available pair sums, and the new triangle is disjoint from it. This is impossible for an old literal. Thus there is one class. The support of $`Y_{x_d}+R`$ has size at most one, since its difference with each of the many distinct singletons has size at most two.

Call the indices with the singleton term **active in the image**, and denote this subset by $I$. The map $`\pi:I\to [0,n)`$ is injective. Suppose two sites use the same singleton. Take one in a triple with two fresh, different singleton indices and the other as fourth bit. Choose their order to avoid having fourth bit $`r_s`$ and triple member $`l_s`$ as this repeated pair, and avoid the remaining replacement exceptions as before. The output of the ordinary gate would be majority of three independent bits XOR one of those very bits, up to signs. It has a triangle of quadratic terms but its probability of being one is either one quarter or three quarters. Every old triangle is balanced.

### Recognize an almost complete ordered set

In all the following comparisons, at four distinct active indices the common $R$ cancels. At a new ordinary tuple the resulting triangle on the three images can come only from that old triangle, with the prescribed fourth image, since that fourth bit occurs separately. The three input signs of the majority are determined **up to simultaneous flip** by its three linear coefficients on the triangle. This follows from the pair sums of the signs, or by expanding $M$. Adding the output sign of a literal affects none of those coefficients.

Here are the comparisons in detail. The margins in $A$ permit discarding landmarks and every bounded list of forbidden choices below.

1. All active indices with nonlandmark images have the same sign. Take any two, extend them to a triple with another such image and choose an active fourth index. Avoid replacements on both sides and all extra gates on the old tuple. This is possible because, for a fixed triple, at most six fourth indices give a successor, at most one gives the matched-pair addition, at most three give the paired replacement, and at most one gives a reserved replacement. These bounds hold on each side by injectivity. The old triple has no landmark. Comparison forces the two signs equal.

2. Suppose $d$ is active and $i$ is one of its two successors. Take two further active indices $j,k$ whose images are nonlandmarks. Choose them to avoid the other new successor and the old successors of $`\pi(d)`$, except for the possible image of $i$. The new gate flipping the smaller of $j,k$ forces **opposite relative signs** at their images. The paired replacement here is excluded because the successor $i$ cannot be the partner of $d$ and we avoid any other such partner. Skip any index occupying one of the at most three places of a reserved replacement at $d$.

   If $i$ is active then $`\pi(i)`$ must be a successor of $`\pi(d)`$. Otherwise the required opposite signs could not occur. To check this assertion, avoid a matched pair among the three old indices, by avoiding the partner of $`\pi(i)`$ and then the partner of the chosen first image. A landmark addition could flip only the image of $i$. Exclude also the up to three indices at the old reserved replacement. If an old paired replacement might occur, take the two chosen images from the same one of these three classes, non-left indices, left indices with primary value zero, or left indices with primary value one. The two old signs there would be equal.

   If $i$ is inactive then $`Y_{x_i}=R+\epsilon_i`$. Now there is one quadratic term on $`\pi(j),\pi(k)`$ and a separate free linear term at $`\pi(d)`$. By the old-site inventory the other old majority input is a fixed mask in $D$. Its sign and value can change both linear coefficients on the quadratic pair together, never their difference. Repeat the exclusions of the previous paragraph for all at most 32 potential fixed masks, including avoiding their matched partners. This time a successor of $`\pi(d)`$ in $D$ is necessary. In both tests, after the bounded exclusions and removing landmark images, the largest of the three classes has more than enough elements to choose two that are not matched. No choice of literal output sign changes this test.

3. There are consequently at most 64 active $d$ with any inactive successor, by injectivity and the two predecessors per fixed index. Unless $I$ is the whole set there are at most 64 cyclic runs of active indices and as many inactive runs, by the successor of step one. If both sets had more than $K$ elements, there would be a run of length at least 65 in each. Start 65 paths of step 65 at consecutive points of the active run, and follow each until the inactive run in an unwrapped turn. Each hits that run. Their first exits from $I$ have distinct tails, by the 65 different residues in that interval of length at most $n$. This contradicts 64. Since $`|I|>A`$, at most $K$ indices are inactive. At most $K$ are missed by $`\pi`$.

4. The common sign from step 1 now holds for every active index. For an image in the landmark set, use a second different landmark image and a nonlandmark image in its triple. There are many more than $K$ landmarks. The landmark addition never applies with two landmarks. Choose the fourth index by the same exclusions as in step 1. Denote the resulting common translation $`R+\epsilon`$ by $U$.

5. For any two distinct active indices $j,k$, choose an active $d$ with active successor $`i=d+1`$ so that neither $j,k$ nor their images are successors of the corresponding fourth index. Skip coincidences with $d,i$ and the exceptional paired and reserved replacements at both tuples. For clarity, at most $`2K`$ choices are lost to inactivity. Each specified index or image rules out at most two fourth positions by the successor test, one by being the fourth position, one by being the paired partner and one by a reserved quadruple. The successor itself cannot be the paired partner on either side by step 2. Many choices remain. Both tuples have exactly one successor and no other sign additions. The extra flip must mark the smaller of the two other indices on both sides. Hence $`\pi`$ preserves linear order. In particular $`|\pi(d)-d|\le K`$ on its domain.

6. To identify an active $d$, test each one of its landmark blocks of value one. Take a surviving index in its interior, more than $K$ from the ends, so its image is in the same block. Avoid $d$ and successors on both sides. This is possible after at most $K$ missing indices and five more exclusions. Take two further active indices outside all landmarks and reserved positions on both sides. Avoid successors and matched partners, including the partner of the chosen landmark. None of the replacements applies, and the only possible extra flip on the old side is at that same landmark image. Thus this block has value one at $`\pi(d)`$ as well. Containment between two sets of the same weight is equality. The landmark code gives $`\pi(d)=d`$.

### Restore the inactive indices too

Take any inactive $i$. Choose a matched pair $`j,j+1`$ with $j$ even and put $`d=i-j`$ modulo $n$. Use active indices for the pair and for $d$. Choose the pair outside the reserved positions, outside the landmarks, and away from matched partners of the fixed masks. Avoid $d$ with any successor in $D$ or with successor $i,j$ or $`j+1`$. These exclusions leave choices. In fact there are $`n/2`$ candidate pairs, fewer than $`n/10`$ lost to the reserved positions and landmarks, at most $`2K`$ to inactive labels, and at most a bounded number to coincidences and successor tests. For the latter the equations involving the candidate $j$ have the form $`j=c`$ or $`2j=c`$ modulo $n$, each losing at most two possibilities.

The matched-pair flip at this tuple again gives opposite relative signs on $`j,j+1`$. Its old representative has a single quadratic term and the free linear term at $d$, so its third majority input is some $`w\in D`$. The paired and reserved replacements are excluded by the pair choice. A landmark flip could affect only $w$. With no successor possible, the only old flip producing the required relative signs is the matched-pair flip itself, which requires $`w=d+j=i`$. The two fresh inputs and the exact orientation therefore determine the constant on the remaining argument. For example the linear coefficient of the flipped input is the sum of the signs on the other two, including the fixed value of the third. This forces $`Y_{x_i}=U+x_i`$. Thus all new masks differ from their old values by the **same** function $U$.

Use now one untouched special gate whose four indices avoid both $D$ and the at most five mask dependencies of $U$. There are 100 disjoint choices. Its new value is

```math
      M(x_a,x_b,x_c+x_d)+(1+x_a+x_b)U .
```

If $U$ is nonconstant the function needs more than four free masks. It depends on each of the four shown by the five original quadratic terms, and the equal choices of $`x_a,x_b`$ expose any further dependence of $U$. No literal has such support. If $U$ is constant one, the only old quadratic part that fits is this unique special gate, and the added function is nonconstant. So $U$ is zero.

Finally take any primary index $t$. Among its reserved quadruples choose one avoiding the fixed masks and the at most four mask inputs used by $`Y_{p_t}`$. The new output is

```math
                    M(x_a+Y_{p_t},x_b,x_c)+x_d .
```

It depends on all four displayed masks. If the new primary bit were nonconstant the choices $`x_b\ne x_c`$ would give a fifth dependency. Thus it is constant on this cube. The only possible old representative, up to complement, has the same triangle and fourth bit and is the unique reserved gate there. Its orientation gives $`Y_{p_t}=p_t`$. This holds for all primaries. Every new site is consequently unchanged, which is impossible for a repair. This rules out the large case for the masks.

### The companions cannot carry a large image instead

The remaining possibility uses at most $`2(A+7)`$ essential free masks across all new mask sites. Fix these masks too, closing under the special groups. Now every new mask is constant. Apply the same preliminary size dichotomy to the new left companions $`Y_{b_t}`$. If the large case held, take three distinct singleton indices in that description, corresponding to $s,t,u$. Since

```math
                 Y_{c_s}=Y_{b_s}+Y_{x_{l_s}}+Y_{x_{r_s}},
```

the output of the paired replacement is majority of three independent bits XOR one of those same bits up to signs. The common function cancels. This again gives an unbalanced triangle. Hence the new left companions also use at most $`2(A+7)`$ essential free masks. Fix these too. We have fixed only logarithmically many masks and made both $`Y_{x_i}`$ and $`Y_{b_t}`$ constant on the remaining mask cube.

### Read a solution without guessing logarithmically many indices

The preceding argument fixed an unknown source word for analysis. Here is a polynomial enumeration that does not require it. The indices of the at most eight mask inputs touched by the threat are public, as are those added by closure under special groups. Each mask index carries at most one associated primary bit, from being a paired slot or the first argument of a reserved quadruple. All occurrences of primary bits **inside nonprimary functions** are shifts of their associated masks. Raw primary sites are handled separately.

1. Guess the original values of the fixed masks and their associated primaries, and any primary bits read directly in the two requested observations. Include the correct guesses among the candidates.
2. On this branch compute the union of essential mask supports of the literal outputs for the new masks by truth tables on at most four variables per site. This computation needs no other primary values. Flipping the unknown polarity on an unfixed input of a given function cannot affect which variables are essential. Within that function each mask index occurs just once, with or without its primary shift. If the union exceeds $`2(A+7)`$ stop this branch. Otherwise fix the union and its closure, guessing the additional mask and associated primary values. Repeat once for the new left companions. A number of bits bounded by $`O(\log n)`$ was guessed, with the **indices computed at each step**.
3. On the correct branch every literal used for a new mask or a new left companion now has a known value unless it is a signed raw primary. Indeed, in a masked site all remaining shifts are on inessential inputs, so setting those inputs arbitrarily gives its exact value. This conclusion applies uniformly to all genuine old primary words with the guessed primary bits fixed. It also applies to any old masked literal known to be constant on that remaining mask cube.
4. There are only logarithmically many **distinct** primary sites read raw by these outputs on the correct branch. The proof follows below. Guess their values and get each new primary site directly by $`Y_{p_t}=Y_{b_t}+Y_{x_{l_t}}`$. Decode the shares and test the original SAT formula.

For step 4 take the fixed satisfying source assignment from the analysis. In its independent generation of primary words, keep fixed the choices touching all previously guessed primary bits. This freezes only $`O(\log n)`$ independent choices. The primary sites touching them form a bounded multiple of this number, by the occurrence bound. Every primary outside this exceptional set remains nonconstant. Two outside sites at graph distance more than two have disjoint lists of choices and no third site touching both lists.

Suppose two such distant sites are read raw. They occur on two distinct output positions from the list of masks and left companions. Their XOR, up to a fixed sign, must itself be an old literal or constant, since the sum of these output positions is present. Vary the still independent choices as well as the unfixed masks. Every old input under consideration remains a genuine threatened solution. A masked literal equal to this XOR would be constant on the remaining masks and hence have a fixed known value throughout these variations, by step 3. A raw primary cannot work either. It would have to depend on both independent lists, since each of the two chosen primary bits can be varied holding the entire other list fixed. This is impossible. Thus outside the exceptional set all the raw primary sites read lie within distance two of any one of them. This is an absolute bound on their number.

For an explicit clock, if $g$ bounds the number of sites touching one independent choice and $r$ bounds the choices per site, the exceptional set has size at most $`gr`$ times the number of previously guessed primary bits, and the ball of radius two has at most $`1+gr+(gr)^2`$ sites. Reject a candidate substitution exceeding the resulting cap. All enumeration costs are polynomial. With the correct guesses, the new primaries are a projection of a genuine output satisfying the source. The interpretation does not need to find the old inputs or decide whether a step-4 branch is correct.

This gives SAT search from any direct procedure for the stated literal repairs. Supply the call and paid earlier data by the signed construction, stop the procedure at its live polynomial bound, reject malformed replies, run the enumeration and accept only a checked source solution. On a live input at least one candidate succeeds. On a dead input none can. Conversely, finding a satisfying target allows a constant substitution after choosing a pattern it avoids. No promise decision oracle is required.

## Find the two-input repair from the actual clauses

There is a reason for the mask exercise beyond the obstruction. The [positive reader](../experiments/choosing_a_safe_prohibition_with_two_inputs_per_output.py) works even without the placement. Its inputs are the decoded source rows, the binary history and the eligible edges or a lookup returning a neighbour when one exists. It accepts any structure satisfying its checks. No gate assignment is supplied.

1. Look for variables outside the history occurring six times on three other arguments and defining a total Boolean function of those three. Use only disjoint output definitions with no other candidate outputs as arguments. The [previous leaf test](../experiments/choosing_a_satisfiable_pattern_to_forbid_by_signed_leaf_permutations.py) groups distinct truth tables on a common argument set up to negation. Remove the defining rows temporarily, holding fixed every other input used in the history.
2. On each remaining scope of at most three positions compute the translations preserving the whole set of allowed tuples. They form a binary subspace. Impose these linear conditions on the bit changes. Separately compute the affine consequences of each allowed table and row-reduce their union. Any sum of input coordinates which is thereby a constant plus one old position can be recognized by comparing reduced rows.
3. For a removed output function $f$ on arguments $v$, try each of the eight translations $d$. Require its derivative $`f(v+d)+f(v)`$ to be affine and represented, under the preceding consequences, by a constant or a constant plus one old position. If all translations work there is no extra condition. Otherwise restrict to keeping the three arguments unchanged or changing all three when that also works. Intersect these conditions over the output groups. These conservative restrictions are linear.
4. Find a basis element changing an input with an eligible neighbour. Prohibit zeros at that pair. Apply the translation and add each represented derivative to the corresponding old output. Thus each new position uses at most two bits. All history values are unchanged, the retained tables still hold, and each total definition has its unique new value. The selected pair changes on every threatened word. If detection or the search for a basis element fails, the reader can decline.

The procedure costs polynomial time on all inputs. There are a linear number of finite tables of bounded size, polynomial binary elimination and a scan of a basis against eligibility. The clause decoder is the [earlier one](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#public-input-and-one-actual-signed-name). The adapter `as_given` can use the supplied measurement names.

To see why the search succeeds throughout the construction, select a mask coordinate outside all the reserved positions. Flip that bit while holding all primaries fixed and updating linear positions. The nonlinear gate outputs are six-occurrence leaves. Their inputs have higher counts or counts divisible by four from XOR rows and majority definitions. A primary site cannot be an argument of a majority row here. Any two outputs on one triple of arguments have distinct truth tables up to complement, as seen in the genuineness check for a live source. This suffices for the guarantee on live calls.

The translation respects every residual scope. For an ordinary majority on three pair sums, flipping one argument changes the majority by the sum of the other two. Flipping all three complements the result. Every derivative is a constant or a constant plus the sum of two arguments. Those sums are themselves present, since the common fourth position cancels and all pair sums on $W$ are supplied. The parity rows prove the representations. This applies also to the paired replacements. The special and reserved groups never have to move in this test. Consequently this translation survives every extra restriction. At least one basis vector changes the chosen mask coordinate, which has eligible neighbours. The reader only needs the recovered vector. It never has to guess this particular placement.

## Finite checks

The [generator](../experiments/masking_every_primary_site_with_distinct_pairs.py) and [tests](../experiments/checking_one_affine_repair_without_repeated_bits.py) at [9f0a971ed](https://github.com/amcnamara/__research/commit/9f0a971ed) use the decoded Boolean input. The test placements keep the actual majority, XOR and paid history clauses. The large margins for the asymptotic proof do not fit in these cases. They use a smaller successor step, one special gate and shortened marker sets. No finite exclusion of arbitrary substitutions is inferred from an unsuccessful heuristic.

```sh
python3 -B experiments/checking_one_affine_repair_without_repeated_bits.py
```

* With no special gate, the preliminary six-mask test admitted a global complement of all masks and the earlier permutation reader succeeded. Including the special gate left that reader without an answer on both signings at six and eight masks. The new reader supplied actual words in every case. At six masks, 384 words realized every one of 55,440 eligible pattern requests, with minimum multiplicity 48. At eight, 1,536 words realized 621,608 requests, with minimum 192. For both seeds all those words passed the full updated clauses and avoidance on the threatened settings.
* The larger runs use a proper source clause on three additional primary bits, with the two keys separate. At 18 masks there were 105,800 targets, 105,751 source clauses and 176,059 chronological bans. On the two signed versions the reader prohibited `00` at positions $`(3,58)`$ and $`(1,274)`$. It changed 9,678 and 5,374 outputs respectively by an expression using two sites. At 16 and 18 all four settings were checked by full witnesses before and after the update. With opposite forced patterns added on the chosen pair, the history was unchanged and the old map violated both new sources on actual words. The reader could decline or take a different checked pair.
* The asymmetric and full placement arguments are separate. In particular the large polynomial Boolean family and the larger physical signed strip were not materialized in full. The independent [supplied-table caller](https://github.com/amcnamara/__research/commit/93ec7570e) and [path-only formulation](https://github.com/amcnamara/__research/commit/e7560242a) are separate coverage. This test uses **every** legal live request, without proving that a particular deterministic policy must reach these histories.

**Scope.** The construction still permits the simple choice of any eligible pattern by its semantic guarantee. The new burden concerns finding one fixed literal substitution that repairs all threats. It gives no class conclusion and no impossibility theorem for the safe pattern itself.
