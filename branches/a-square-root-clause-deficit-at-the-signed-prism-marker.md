# A square-root clause deficit at the signed prism marker

[Maximum occurrence six](logarithmic-clause-deficits-without-a-seventh-occurrence.md) gives a logarithmic threshold. Two rails realize the extremal cliques using only degree-five and degree-six primary names.

December 13 UTC. Family 947. [Signed pair reader](../experiments/counting_independent_moves_at_a_guarded_prism_deficit.py) · [Exact-size constructor](../experiments/pair_conflicts_on_new_primaries_at_a_guarded_prism_deficit.py) · [Checks](../experiments/check_a_square_root_clause_deficit_on_both_prism_rails.py) · [Lean](../lean/PrismDeficit.lean)

**Result.** Use connected proper mixed triples with distinct unsigned scopes on $n$ primaries. Set $`d=2n-m\ge0`$ for $m$ clauses. There is no occurrence cap here. Write $`W_{\min}(n,d)`$ for the smallest number of satisfying words among such inputs. On feasible pairs,
```math
 \log W_{\min}(n,d)=\Theta\!\left(\log(d+2)+\frac{d^2}{n}\log(1+n/d)\right).
```
Use zero for the second summand at $d=0$. In particular the minimum is exactly $d+2$ at all sufficiently large dimensions with $`d=o(\sqrt n)`$.

For the [original measured pair](reading-the-guarded-sat-marker-after-both-prism-splits.md) at zero unconditional padding the order $`\sqrt n`$ separates two guarantees.

* On any family with $`d/\sqrt n\to\infty`$, a classical reader has error smaller than every inverse polynomial in the file length for sufficiently large inputs. It only needs the signs and the calibrated output convention.
* For **any** prescribed polynomial-time integer function $`0\le d(n)=O(\sqrt n)`$, a uniform quantum polynomial-time sampler to arbitrary inverse-polynomial accuracy on that slice exists if and only if SAT is in BQP. This includes every fixed multiple of the square root with integer rounding. For $`d(n)=o(\sqrt n)`$, improving over $1/(2(d(n)+3))$ by a uniform positive inverse polynomial already suffices.

These conclusions also distinguish the promises $`d\ge C\sqrt n`$ for fixed $C$ from lower bounds growing strictly faster than $`\sqrt n`$. They make no claim about an irregular function oscillating between the regimes on hard-to-reach sizes. Under the external premise $P=BQP$ the improved sampler on a hard slice would imply $P=NP$. The construction of that sampler is open.

## Count changes of each size

Use the [two conflict graphs](the-guarded-prism-when-both-constant-words-satisfy.md#counting-only-dangerous-pairs). At a constant word, a clause with a single true literal forbids flipping its site. On the remaining vertices add an edge for each clause having two true literals on those sites. Collapse parallel edges. Every independent flip set is legal because each clause keeps one of its initially true literals. At the two constants together there are at least $d$ legal single changes, since each mixed clause forbids only one change. The constants and these changes all differ for $`n\ge3`$, giving $`W\ge d+2`$.

Here is the extra gain over finding just one subcube. Apply the extension count in [Cutler and Radcliffe, Theorem 2.1 and Lemma 2.2](https://msuweb.montclair.edu/~cutlerjo/preprints/maxcliquedegree.pdf#page=3) on any $r$ vertices with induced maximum degree at most $D$. Their regular case is sufficient as a proof method, since the extension estimate only uses an upper bound. If $`J_k`$ counts independent subsets of size $k$ then
```math
 (k+1)J_{k+1}\ge J_k\max(0,r-k(D+1)),\qquad
 J_k\ge\left\lceil\frac{\prod_{i=0}^{k-1}\max(0,r-i(D+1))}{k!}\right\rceil.
```
Indeed at most $k(D+1)$ sites lie in a union of $k$ closed neighborhoods. Each remaining site gives a different child. Each child has only $k+1$ possible parents. This removes the repeated orderings of a single change set. [PrismDeficit.next and falling](../lean/PrismDeficit.lean) verify both inequalities in natural-number form with a reflexive symmetric closed neighborhood map. They use the pinned library's bipartite double count and the number of $k$-subsets of a $(k+1)$-set.

For each degree threshold use every vertex up to that degree and keep the **maximum** lower bound for each $k$. Write $`L_{b,k}`$ for this bound starting at bit $b$, extended by zeros outside the possible sizes. Count by the total number of ones.
```math
 B_0=\sum_{k=0}^n\max(L_{0,k}, L_{1,n-k}) .
```
Words from different summands cannot coincide. Two overlapping proofs of the same weight need not describe disjoint words.

There is a complementary published bound. For a graph $G$ with degrees $`d_v`$, [Sah, Sawhney, Stoner and Zhao, Theorem 1.4, v3](https://arxiv.org/pdf/1805.04021v3#page=3) ([journal version](https://doi.org/10.1016/j.jctb.2019.01.007)) give
```math
 I(G)\ge\prod_v (d_v+2)^{1/(d_v+1)}
```
for the total number of independent sets, with equality on disjoint unions of cliques. This covers isolates. To keep the bit cost explicit, group vertices by degree. For $`m_j`$ vertices of degree $j$, round the factor $`(j+2)^{m_j/(j+1)}`$ down to a multiple of $`1/(2|V(G)|)`$ by integer root comparisons. The empty product is one. Multiply first and take a ceiling at the end. This is exact on unions of cliques because each group has size divisible by $j+1$. The opposite constant contributes one additional word. On a nonempty mixed input an independent change set cannot reach it, since some initial true literal must survive in each row. Take the largest of these bounds, $`B_0`$, and the earlier subcube certificate. This gives an integer $`B\le W`$ in polynomial bit time. The product step can be disabled. The asymptotic guarantee below follows from $`B_0`$ alone.

### Uniform lower estimate

Use the side with $`u\ge d/2`$ legal sites. At most $2n$ edges give at least $`r\ge u/2`$ sites of degree at most $`D=\lfloor8n/u\rfloor`$. Thus $`D+1\le 9n/u\le18n/d`$. Let $`k=\lfloor d^2/(144n)\rfloor`$. For $`k\ge1`$ at least $d/8$ sites remain at each of the first $k$ choices. Hence
```math
 B_0\ge(d/8)^k/k!\ \ge\ (18n/d)^k .
```
Here $`k\ge d^2/(288n)`$ and $`18n/d\ge1+n/d`$. If $`d>0`$ but $k=0$, put $`x=d^2/n<144`$. Then $`x\log(1+d/x)\le144\log(1+d/144)`$ by monotonicity in $x$. The singleton estimate suffices. This proves the lower side of the displayed order with absolute constants.

If $`d/\sqrt n\to\infty`$ the certificate is superpolynomial. Up to $`n^{3/4}`$ the base $18n/d$ is at least $`n^{1/4}`$ while $k$ grows unboundedly. Above that range $k$ is at least $`\sqrt n/144-1`$ and the base is at least nine. The registered file size is polynomial in $n$ for these proper guards with $`m\le2n`$, no extraneous padding and the original repetition. Indeed each old clause makes a constant number of exact-one gates, the complementary rails and the two splits give linear growth in the service list, and the number of logical spins is linear in that list. The repetition and addressing costs are polynomial.

## Program the conflicts on actual primary names

Take a [six-use guard](two-directed-choices-at-the-six-regular-guarded-prism.md) on $n-d$ sites. Its terminals $A,B$ have one zero word at $00$, one all-one word at $11$, and all other solutions at $10$. Denote its count by $`W_0`$. For a simple graph $H$ on $d$ new sites $`z_1,\ldots,z_d`$, use at most one edge per old rail pair. Give each new site the row
```math
 \neg z_j\lor A\lor B.
```
For each edge $`\{j,k\}`$, take a different old site $`s_i`$ of the second rail. Replace its red head, formerly leading to two members of pool $Q$, by
```math
 \neg s_i\lor z_j\lor z_k .
```
All blue heads and all first-rail red heads stay in place.

* At $AB=00$ every $`z_j`$ is zero. The red graph still has an order to the terminals by placing the new sites immediately before the terminals. Every old external bit is zero, and the ten internal clauses force the other zeros. The zero word works.
* At $AB=11$ the unmodified blue graph on old sites forces all old bits one. Exactly the independent zero sets of $H$ are legal among the new bits.
* At $AB=10$ the untouched lock and propagation rows force every $`s_i=0`$. Both the original and changed red heads there are vacuous. All old words in this sector survive with all $2^d$ extensions, and any extended word projects to a valid old word. The lock excludes $01$.

Consequently the exact count after the changes is
```math
 W=1+I(H)+2^d(W_0-2).
```
In particular the only legal single changes are the new bits at the all-one constant, and their conflict graph is exactly $H$. Each modified scope contains two new names and its own rail site. The new terminal scopes each have one new name. This gives distinct proper scopes and both signs everywhere. The unchanged blue arrows still lead to the connected terminals, and the new names meet both terminals. The number of rows is $2(n-d)+d=2n-d$ as claimed. The terminals now have degree $6+d$. The [bounded-degree single-deficit construction](one-clause-below-the-saturated-guarded-prism.md) takes a different step.

### Exact dimensions

Let the original SAT source have $s$ variables and $L$ literal occurrences in nonempty clauses of width at most three. We can assume the variable and clause lists are nonempty. Choose $n$ large enough compared with this source, $`0\le d\le n/2`$. Select the unique $`t\in\{2,\ldots,49\}`$ with
```math
 5t\equiv n-d-15-5L\pmod {48}.
```
Append tautologies on the first variable of total length $t$, using one length-three tautology if $t$ is odd and length-two tautologies for the rest. Occurrences are separate positions in the old construction. The final guard itself still has proper mixed triples with distinct scopes. Choose
```math
 h=(n-d-15-5(L+t))/48-s.
```
Require $`h\ge0`$ and $4(s+h)$ at least the number of private red graph vertices, namely two per clause and two additional per width-three clause after these tautologies. The constructor tests these two conditions and declines an undersized request. They hold for all sufficiently large $n$ at fixed source, and for example $`n\ge 512(s+L+50)`$ suffices uniformly. In that range $`h=\Omega(n)`$.

Now both colors have $a=4(s+h)$ private sites after equalization. In the [old size formula](two-directed-choices-at-the-six-regular-guarded-prism.md#fill-the-four-successor-occurrences) the position count is $p=L+t+2a$. Thus the precursor has $15+5p+2a=n-d$ actual primaries and the number of available second-rail heads is
```math
 K=p+3=(n-d+L+t+3)/6.
```
No extra variables are added by the edge replacements.

### Attain the order

For $`d>0`$ partition the new sites into
```math
 b=\min\left(d,\left\lceil\frac{3d^2}{n-d}\right\rceil\right)
```
cliques of sizes $`c_i`$ differing by at most one. When $b=d$ there are no edges. Otherwise $`\max_i(c_i-1)\le d/b`$, so the edge bill is at most $`d^2/(2b)\le(n-d)/6\le K`$. The unsatisfiable source $`(x),(\neg x)`$ gives
```math
 W_{\rm no}=1+\prod_{i=1}^b(1+c_i).
```
For $d=0$ use the empty product. For $`d=o(\sqrt n)`$ any nonempty graph in this recipe is a single clique for sufficiently large $n$, giving the exact minimum $d+2$. The same holds whenever $`3d^2\le n-d`$ and the dimension test fits.

For $`1\le d\le n/2`$, $`d^2/n\le b\le 1+6d^2/n`$. Concavity gives
```math
 \log I(H)\le b\log(1+d/b)
 \le\log(1+d)+(6d^2/n)\log(1+n/d).
```
For $`d>n/2`$, the trivial ceiling $2^n$ suffices on every feasible pair since the second term in the claimed order already grows at least linearly. This completes the estimate for the minimum. In the hard construction the product certificate is exact on the NO side. When the clique sizes grow, a single subcube can severely understate the count.

## The actual marker

Only the reduction knows the terminals, the grouping or the assignment. The [numbered inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) recovers the signed clauses from the measured input in polynomial time. Use the original independent default and [both splits, offsets and heat](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair). With $N$ logical spins, the probability of XOR one at the requested addresses differs from $W/(1+W)$ by less than $`2^{-13N-217}<\delta=2^{-n-4}`$. Every old solution and the separate default have identical ground multiplicity. Reversing membership of the marked edge is cancelled by the offset. One fair bit followed by its XOR completion gives joint total variation equal to the XOR bias error.

The actual sampler rounds the midpoint of $`[B/(1+B),2^n/(1+2^n)]`$ down to a multiple of $`\delta`$. The joint error is at most half the interval width plus $`2\delta`$, strictly below $1/(2(1+B))$. In the superpolynomial regime even returning XOR one works eventually. For each fixed requested inverse-polynomial tolerance on a family with $`d/\sqrt n\to\infty`$ one may test the explicit bound and solve the finitely many exceptional dimensions by exhaustive computation. This gives a polynomial bound on that promised family. There is no shared finite exception cutoff for all rates of divergence. The short reader itself always runs in polynomial time.

For any polynomial-time prescribed $`d(n)=O(\sqrt n)`$, choose the final $n$ polynomial in the source length as above. Then $b=O(1)$, making $`W_{\rm no}`$ known and polynomially bounded. On YES the additional count is at least $`4\cdot2^{h+d}`$ by the two-path proof. Put $`g=1/(1+W_{\rm no})`$. The two XOR means are within exponentially small errors of $1-g$ and one. A uniform inverse-polynomial improvement over $g/2$ distinguishes the cases by estimating the mean against $1-g/2$ with polynomially many independent calls. Arbitrary inverse-polynomial accuracy suffices since $g$ has an inverse-polynomial lower bound. Conversely, given SAT in BQP, [bounded listing with amplified prefix tests](the-guarded-prism-when-both-constant-words-satisfy.md#the-separating-precision) gives that accuracy. In particular a promise $`d\ge C\sqrt n`$ includes an integer-rounded slice of this form for any fixed $C$, taking a larger integer constant if needed.

### Strict comparison with the earlier subcube

Take $t$ cliques of size $`l=2^{t^2}`$, $d=tl$ and $n=6tl^2$. Use the prescribed dimension formula and these particular clique sizes. The $`t\binom l2`$ heads fit within $K$. Then $`d/\sqrt n=\sqrt{t/6}`$. The [earlier reader](../experiments/counting_legal_moves_on_two_mixed_prism_constants.py) finds $t$ simultaneous moves. No independent set has more. It uses lower count $2^t+1$, giving actual midpoint error of order $`2^{-t}=n^{-o(1)}`$ even on NO, where $W=1+(l+1)^t$. Indeed the true deficit from one is at most $`(l+1)^{-t}+\delta`$, whereas the old coin's deficit is $`1/(2(2^t+2))+O(\delta)`$. For a requested error $1/n$ its refined mode falls back to exhaustive listing. The ordered count already gives $`\binom tj l^j`$ for each size $j$ in this graph. Thus even with the product step disabled the new coin reaches every inverse-polynomial target eventually.

## Finite controls and scope

Run the [checker](../experiments/check_a_square_root_clause_deficit_on_both_prism_rails.py) with Python, NetworkX, NumPy 2 and Z3. From the signed archive at 8043fc00, the independent changes were compared to 9,728 coefficients on all 1,253 Atlas graphs through seven vertices. The degree product beat the ordered count on 1,127 graphs and lost on 29. Their maximum was exact on 58. The product improved the bound on 205 of 630 signed tests. A separate rerun of the [earlier reader](../experiments/counting_legal_moves_on_two_mixed_prism_constants.py) passed. Lean 4.19 at mathlib c44e0c8e checked both count lemmas with trust zero, reporting only propext, Classical.choice and Quot.sound. The remaining arguments are mathematical and computational checks.

The constructor hit 240 prescribed dimensions across all 48 residues, with exact NO certificates. A further nine paired YES and NO constructions reached $`n=16{,}384`$. At that size $d=128,256,1408$ used $4,13,398$ cliques and $`1{,}984,2{,}394,1{,}836`$ red heads respectively. The NO counts had bit lengths $21,57,865$. Z3 checked the equivalence on all bits of both guarded signs for 104 graph attachments beyond ten clique cases. The ten also passed 55,600 literal extension tests.

On the 49-site pair, three cliques of size three give $n=58,m=107,d=9$. Counts $2,98$ become $`65,49{,}217`$. On **both** polarities of the measured pair the earlier midpoint used a subcube of dimension three, hence a lower count of nine. Its actual error exceeded $1/30$ in both cases. The new certificate was 65 even without the degree product and the error was below $1/132$. The two dyadic numerators at denominator $`2^{62}`$ were 4,381,101,717,506,018,500 and 4,576,749,003,136,271,320.

Each comparison used 17,937 final blocks, 6,134,492 logical spins, 19,372,034 measured pairs and $`2^{159173968}`$ named ground lifts per logical word. The tap pairs were $`15{,}824{,}221`$ and $`15{,}824{,}222`$ in one orientation and $`15{,}822{,}211`$ and $`15{,}822{,}212`$ in the other. The 648 checked representatives include the independent default, all extensions from either constant, and the two uniform new-bit extensions of every old nonconstant word, for each polarity. These use [predecoded numbered bundles and the local verifier checks for both layouts](two-directed-choices-at-the-six-regular-guarded-prism.md#finite-controls-and-scope). The full repeated clauses were not materialized. The representatives verify named lifts, while the probability calculation uses **all** continuations with the common multiplicity. There is no claim to sample the full exterior from the short coin.
