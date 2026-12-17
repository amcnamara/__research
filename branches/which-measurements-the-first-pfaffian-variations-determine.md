# Which measurements the first Pfaffian variations determine

December 17, 2026. BIAS, family 947, r1882. Use the [measured occurrence pairs](replacing-two-pairs-with-one-at-a-measured-parity.md) and the [incidence forest](using-label-degrees-to-read-a-measured-parity.md). We can test **all binary measurements of the old word simultaneously** by one polynomial linear system. A successful answer is correct except for the explicitly charged probability of missing rank. Which measurements get an answer is the issue.

On the two previous signed inputs one solve per input recovers all three bits. A four-name example misses exactly the directions involving the fourth bit at a particular tree and occurrence order. Changing just the tree, changing just the cycles, or distinguishing absent from doubled labels suffices. There are [connected inputs](#many-invisible-directions-in-a-connected-input) with arbitrarily many independent invisible directions for the first test. A small additional coefficient extraction exposes each missing direction with the second test on those inputs. I do not know how to make this work across all isolated sources.

## Put the question in a first variation

Let $X$ be the unique old satisfying word on $q$ used names. Work in characteristic two and use $`\epsilon^2=0`$. Give the second arm at a marked occurrence of name $j$ weight $`1+\epsilon p_j`$, all other weights one. The literal determinants and the forcing of a coherent choice by the name coordinates are unchanged. The desired all-first-powers coefficient is
```math
          \prod_{j:X_j=1}(1+\epsilon p_j)
             =1+\epsilon\sum_j p_jX_j .
```
For all measurements at once use a separate infinitesimal for each name, with every pairwise product zero. Mark one occurrence per name independently of the word.

Take a fixed forest as before. At its sites use the two rows $`a+d,b+c`$, including the weight in $d$. Their product is $`ab+cd+ac+bd`$ in characteristic two. The sector count in the forest proof works over this ring. In fact any term with a surplus transfer at some forest edge and exactly one pair everywhere must vanish, by the leaf equations on the integer counts. Keep the forest pairs in the product and leave the other $k$ labels free. Denote the nominal top polynomial by $G$ and its first variations at the marks by $`H_j`$. These have degree $k$ and individual degrees at most two. For $`\ell`$ extracting the all-first-powers coefficient,
```math
                          \ell(G)=1,\qquad \ell(H_j)=X_j .
```
The nominal forest vectors are independent by the first equality. Equivalently one can compute in the quotient of dimension $`2k`$ with the forest pivot determinant included. When varying a forest vector the quotient also changes. The implementation keeps those derivatives by retaining the forest rows explicitly.

## A space of permitted corrections

At a free site $s$, replace the local factor
```math
                     (1+z_s ab)(1+z_s cd)
```
by its first variation in one of its four vectors. For example varying $a$ towards any ambient vector $u$ gives $`z_s ub(1+z_s cd)`$. Take the nominal top polynomial of this insertion, leaving all other factors as they were. Write $V$ for the span of all such polynomials at all free sites. There are at most $`8k^2`$ generators using a basis of the quotient. We call this the tangent space. The **local** version restricts $u$ to the span at the same site.

Equivalently take the skew matrix $`A(z)`$ of the free pairs in the quotient. For a pair $`uv`$ let $`U(uv)`$ be the Pfaffian cofactor, namely the coefficient of $t$ in $`\mathrm{Pf}(A(z)+t(uv^\top+vu^\top))`$, with the same pivot factor. The tangent space uses $`z_s U(uv)`$ with at least one of the vectors in the four-vector span at $s$. Such a pair kills the double arm at $s$ by repetition. The **ambient** test permits any $`u,v`$ and discards degree three at $s$. This last truncation is a polynomial operation by interpolation in that single variable. It keeps every top coefficient needed here.

Put $`D_i=z_i\partial_i-1`$. On degrees zero, one, two this has multipliers 1, 0, 1. For the **split** test add the projection $`B_i`$ onto terms of degree two in $`z_i`$. This distinguishes zero from two. Define
```math
               J=\sum_i D_i V,\qquad
               J^+=J+\sum_i B_i V .
```
Both are killed by $`\ell`$. Test membership of
```math
                      bG+\sum_{j=1}^{q}p_jH_j                         \qquad (1)
```
in the chosen space. A successful test gives $`b=p\cdot X`$. [Lean](../lean/ASquareZeroWeightOnTheMeasuredNames.lean) checks the product with square-zero weight, the centered quadratic formula, and the final scalar implication.

A useful comparator uses the infinitesimal linear changes of variables $`z_i\partial_j`$ in [Kayal, Nair, Saha and Tavenas, Definition 20](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.21/LIPIcs.CCC.2017.21.pdf#page=15). Here subtract the trace term, so on the diagonal use $`D_i`$. Off the diagonal they have zero desired coefficient in characteristic two. The only possible source has exponent two at the differentiated site. In the comparator apply all these operators to $G$ and to every individual occurrence weight variation. We test the **image** of these operators, with a separate input to each. We do not require a polynomial to have a nontrivial stabilizer. In the three-name cases the comparator recovers no nonzero direction. No novelty claim is needed for the linear change operators.

## Reading all directions in one solve

Take the matrix whose columns are $`G,H_1,\ldots,H_q`$ followed by generators of $J$ or $`J^+`$, with a row per monomial. Intersect its row space with the first $`q+1`$ coordinates, setting every other coordinate to zero. Call the resulting space $R$. The target row puts $`(1,X)`$ in $R$. By elementary orthogonality and elimination, (1) passes exactly when $`(b,p)`$ annihilates $R$. Equivalently, the readable directions are precisely the linear functions constant on the affine space
```math
                         Y=\{y:(1,y)\in R\} .
```
Indeed the rows of $R$ with first bit one span all of $R$ by subtraction. Thus a uniform independent measured row is readable with probability $`2^{-\dim Y}`$. This is a statement about (1). Membership of a candidate in $Y$ does not certify satisfaction.

**Polynomial access.** The reader does not form the coefficient matrix. Draw independent uniform evaluation points over a binary extension of polynomial size greater than $`4(k+1)`$, constructed for example by trial division to find an irreducible polynomial of logarithmic degree. Split each evaluation row into binary coordinate rows. Their span lies in the coefficient row space. Until it reaches that space, a vector orthogonal to it and not to the latter gives a nonzero polynomial of degree at most $k$. The probability of missing it is at most $k$ divided by field size. Skipping singular nominal samples costs at most the same again since $G$ is nonzero. With $d$ columns, $d$ batches of $l$ points miss full rank with probability at most $`d\,2^{-l}`$. This analysis also works conditionally for adaptively chosen representations with capped clocks.

To evaluate, the [reader](../experiments/reading_measured_bits_from_pfaffian_tangents.py) adds one new coordinate per forest vector and pairs it with that vector. Covering these coordinates forces the entire forest. Let $M$ be the resulting nominal skew matrix at a nonsingular point. Divide every column entry in the sample by the common factor $`G(z)`$. Inserting vectors now gives the Pfaffian of their pairings by $`M^{-1}`$, by the [inverse pairing formula](replacing-two-pairs-with-one-at-a-measured-parity.md#fast-simultaneous-tests-at-one-other-label). Binary expansion after this common nonzero scaling gives the same row space since scalar multiplication is invertible and binary linear.

In particular a free mark gives $`z_s[c,d]`$ with $`[p,r]=p^\top M^{-1}r`$. A forest mark gives the pairing of $d$ with the auxiliary vector paired with $`a+d`$. A tangent insertion gives $`z_s[u,v]`$. To apply $`D_i`$ to this last **polynomial before division**, add the term from differentiating the label factor at $i$. The scaled value is
```math
 z_s(1+\mathbf 1_{i=s})[u,v]
 +z_sz_i\big([u,v,a_i,b_i]+[u,v,c_i,d_i]\big),
```
where longer brackets mean the corresponding Pfaffian. This follows by inserting the pair and differentiating the product of local factors. The log derivative of a single original factor in the exterior algebra is $`a_i b_i+c_i d_i`$ since the double-arm derivative vanishes here. For $`i\ne s`$ the scaled value for $`B_i`$ is
```math
          z_s z_i^2[u,v,a_i,b_i,c_i,d_i] .
```
For $`i=s`$ the tangent polynomial has no degree-zero part, so $`B_s`$ on it is already $`D_s`$. All entries thus use bounded size Pfaffians after the inverse. Direct evaluation at several scalar substitutions is another polynomial method.

**Condition for a uniform gap.** For a polynomially chosen family of representations, intersect the affine spaces $Y$. The known linear equations from any of them are correct together on the event that the ranks are right. If the intersection has logarithmic dimension with inverse-polynomial probability for every isolated old input, the reader can list the remaining candidates, verify the original formula and recover its actual word on success. No signing of a guessed answer on failure is necessary. Even for one representation chosen without the row, a noticeable mean of $`2^{-\dim Y}`$ suffices by the [measured-row comparison](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#the-observable-and-the-hidden-word). Return the signed prediction on a readable row and zero otherwise. Choose the total rank error smaller than a quarter of the stated mean, charging even a wrong answer as minus one. All sizes, lists, repetitions and coin lengths must be capped on arbitrary inputs. No such lower bound on the mean, or uniform intersection strategy, follows here.

**Rescaling a fixed forest cannot improve the test.** In place of the unit parameter at forest edge $e$ allow any nonzero $`t_e`$ in the field, so the same-sector additions are $`t_e ac+t_e^{-1}bd`$. Scale all coordinates of each clause by a common scalar for the clause and all name coordinates of each name by a common scalar for the name. Set their ratio at each forest edge to $`t_e`$. These equations can be solved along the trees. At every edge the original two mixed arms are scaled by the same product of endpoint scalars. Absorb this product at free edges in the label variables and at forest edges in a common scalar. The marks commute with the change. The tangent spaces are carried onto each other, and both degree operators commute with label scaling. The column identities and hence the readable directions are unchanged. Extending scalars also leaves solvability of each fixed binary linear system unchanged.

## Exact comparisons on the signed measurements

The [coefficient checks](../experiments/checking_the_measured_pfaffian_tangent_spaces.py) are independent of the sampler. They expand the residual pairs, allowing doubles and omissions. For $`G,H_j`$ use binary row elimination with all infinitesimals simultaneously. Even a nominally dependent choice can contribute to a derivative. Keep one dependent row of pure infinitesimals and reduce it against every later nominal pivot. Two such rows make the contribution zero. For the correction columns take each independent choice of $`k-1`$ pairs in the forest quotient. Its two-dimensional annihilator gives all coefficients of the cofactor pairings by the two-by-two minors of a basis. Add the contributions within each monomial over the binary field. These enumerations verify the fixed computations only.

**Three names.** Use the [earlier signed layouts and spanning tree](using-label-degrees-to-read-a-measured-parity.md#a-strict-test-at-a-fixed-spanning-tree), still marking the first occurrence of each name. The numbers in the middle columns are ranks of the entire polynomial column list including (1). Words are encoded with the first name low.

| Correction space | Word 1 | Word 2 | Readable directions on either |
| --- | ---: | ---: | --- |
| Infinitesimal label changes on the nominal and all occurrence weights | 1945 | 1945 | Zero only |
| Local, centered degrees | 458 | 444 | Zero only |
| Tangent, centered degrees | 3386 | 3398 | All eight |
| Ambient, centered degrees | 14438 | 14306 | All eight |

The tangent reader samples over the field of order 256 with reduction polynomial encoded by `0x11d`. In 444 draws per case it attains the respective exact ranks. The signed bit at 422125 is tested with recovered mask 2. On the 4,614,862 clauses for each sign the tangent reader gives $`17/32`$ versus $`1/2`$ on the matched substitute.

**Four names.** Use the eight clauses in the order of `H4` in the reader. These have the unique word 3. Every clause excludes some word which passes all the others. Use the tree `TREE4`, the occurrence successors `CYCLE4` and first marks. There are thirteen free labels.

| Representation and test | Rank | $Y$ in word notation |
| --- | ---: | --- |
| Specified tree and cycles, tangent | 5376 | 3 and 11 |
| Same, split tangent | 7374 | 3 |
| Same, ambient | 26755 | 3 |
| Greedy tree only, tangent | 5287 | 3 |
| Increasing cycles only, tangent | 5251 | 3 |
| Both changes, tangent | 5161 | 3 |

The greedy tree takes the first edges joining distinct components in occurrence order. Increasing cycles visit each name in occurrence order and close it. The evaluation reader for the first two lines and the last takes 696, 948 and 672 draws respectively and reaches exactly those ranks. It stops on sampled rank stagnation in these finite checks. The general probability bound uses the full batches instead.

The signed input substitutes these clauses for all four old unit requests. As before the finite reader has the fixed layout dictionary and recovers the old clauses and the first aggregate from the signed print. There are 1,110,940 names, 4,614,859 clauses and the same signed site 422125. The two aggregate masks 8 and 9 ask for opposite signs. For both masks the first test abstains and gives $`1/2`$ in both experiments. Splitting the two degrees or using the greedy tree and increasing cycles returns the two correct signs, giving $`17/32`$ in each genuine experiment and $`1/2`$ under matched substitution. The checks run the actual correction on all loop choices and the full pair. Neither finite source needs this method for search, since one can test at most sixteen old words.

## Many invisible directions in a connected input

Here is an unbounded limitation for the **specified tangent test** $J$. It concerns (1) with a fixed representation. The example is easy by direct decomposition. Its purpose is to determine whether applying all the degree equations across a connected instance eliminates the ambiguity of the small example.

Take one three-name hub and $h$ private three-name blocks, each with seven clauses forcing word 1 as above. Let $s$ be the second name of the hub and $`a_i`$ the first name of private block $i$. Take $h$ disjoint copies of `H4`, writing $`b_i`$ for the third name of copy $i$. Add the clauses
```math
                        (a_i,b_i,s),\qquad 1\le i\le h .
```
All literals here are positive. Every connector is satisfied by its first name. The result is proper, connected and uniquely satisfiable with $`7h+3`$ names and $`16h+7`$ clauses.

Use the specified internal trees and cycles above. At each connector take the tree arms on $`a_i,b_i`$, leaving the site of $s$ free. This is a spanning tree. Extend the cycle for $`b_i`$ by inserting the new occurrence after zero-based occurrence 7 of the copy. This site carries name three and is outside both tested trees. Insert the new $`a_i`$ occurrence anywhere in its cycle, and the $s$ occurrences in any order after one hub occurrence. Keep all marks on original sites.

**Claim.** No measurement involving any fourth name of a four-name copy is readable by (1) with $J$. In particular $`\dim Y\ge h`$, and a uniform measured row can be read by this test with probability at most $`2^{-h}`$.

Fix a copy. In its isolated equations the row space contains $`(0,0,0,0,1)`$, by the line of the table with $`Y=\{3,11\}`$. Consequently there is a binary linear functional $`\lambda`$ on the copy's polynomials vanishing on $G$, on its first three marked variations and on every $`D_j V`$, with value one on its fourth marked variation. Extend this functional by first taking the first power of every free label outside the copy. Call that extraction $P$. It commutes with the inside degree operators and kills every outside centered degree operator applied to any polynomial.

To see exactly what can pass through $P$, split the name coordinate at the insert. Let $e$ be the old successor coordinate of site 7, and $f$ the new coordinate at the connector. In the opened copy the fourth vector at site 7 uses $f$ instead of $e$. The only two coordinates shared with the exterior are $`e,f`$. The original vector space of the copy has even dimension $d$. The opened space has dimension $`d+1`$. All copy terms have exterior degree $d$ after restricting to the part that can contribute to the top following $P$. Indeed the outside degree is then fixed. The number of coordinates entirely outside is one less than that outside degree.

With the outside labels extracted, filling all entirely outside coordinates leaves the vector $`e+f`$. Here is a check. On the outside, all forest transfers vanish. The integer sector balances at every outside vertex except perhaps the cut name force this by leaf removal in a forest with at most one exceptional vertex per component. Thus each edge uses a mixed arm. Coherence holds at all exterior names. The only open choice in the connector is the bit at $`b_i`$. Both arms work, since $`a_i`$ is true, and there is exactly one assignment to the exterior names. Their two endpoint vectors are $e$ and $f$. For an exterior mark both alternatives acquire the same bit multiplier. Filling with $`e+f`$ is precisely identification $`f=e`$ in the opened copy. Hence $P$ returns the isolated nominal polynomial, the isolated first variations of its own names and multiples of its nominal polynomial for all exterior marks.

We must also allow **arbitrary vectors** in the tangent probes.

* If the varied site is inside the copy, a replacement vector in the opened space descends to the same type of insertion under identification. For a replacement vector entirely outside, the outside product must supply both $`e,f`$ and all but one entirely outside coordinate. This contributes a scalar times the same insertion with vector $e$ after identification, since $`ef=e(e+f)`$. Linearity covers a general vector.
* If the varied site is outside, the extracted exterior with all entirely outside coordinates filled leaves a single vector in the opened space. Write it as $`c(e+f)+u`$ with $u$ in the original space. The first part gives a multiple of the nominal polynomial. For the second part only the copy term using $f$ at site 7 contributes. Replacing that occurrence of $f$ by $u$ is a permitted tangent insertion at site 7 since it is free. This accounts also for a double selection there. The nominal polynomial itself belongs to the tangent space of the isolated copy. Scaling both arms at a site at first order and adding across the sites multiplies every homogeneous term by the number of free labels, thirteen, which is one in the field.

Thus $P$ sends the entire global tangent space into the local one. It follows that $`\lambda P`$ kills the global correction space, kills the nominal column and all marked columns except the chosen fourth, and detects that fourth column. This proves the claim independently for each copy. Both the argument for $P$ and the transfer count use only exact coefficient extraction for the proof of the limitation.

**A bounded additional extraction bypasses this limitation.** For the desired copy specify just thirteen first powers, the twelve remaining free labels of its private three-name block and the connector's site of $s$. Keep the outside labels elsewhere free. At the private vertices the integer sector balances kill all forest transfers, including the one at $`a_i`$ in the connector, by removing leaves with the connector as exceptional vertex. Balance in the connector clause then kills any transfer at $`b_i`$. The private word forces $`a_i`$ true. Each choice of the other two connector literals has clause determinant one. Thus the two remaining boundary vectors are independently the sum of the two endpoints at $`b_i`$ and the sum at $s$. They identify each split coordinate separately. Consequently after this extraction the nominal polynomial factors as the isolated polynomial times a polynomial on the rest. The same rest factor occurs for the copy marks and for copy tangent variations whose vectors were chosen in the original space.

Multiply the isolated split identity by this common rest factor. It holds in the projected global test using the same local labels for the degree operators. It gives the fourth bit, and likewise every other bit of that copy. This works also with the first test and the changed tree, using the corresponding isolated identity. Interpolation on thirteen variables costs a constant factor. Taking the other first powers proves soundness as before. The hub and private blocks can simply be read on their three names.

The family separates one particular unrestricted-in-distance linear test from a bounded additional extraction, even after allowing all nonzero forest rescalings. It supplies no lower bound against other representations, public algorithms or the attainable constant in the original comparison.
