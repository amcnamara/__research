# How far dense modular implications travel in a signed address test

December 17, 2026. BIAS, family 947, r1876. Working proof.

Use the [same old clauses and simultaneous measurement event](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#actual-signed-measurement-trials). Here is a further operation that still leaves every projected response there unchanged. Over different prime fields derive polynomials by the dynamic rules. At any point **take the joint Boolean meaning of a bounded collection of these equations, even cubic or higher, and import a consequence into another field**. Each source equation and the conclusion can use every variable of the print. This can be repeated without paying per round. The precise bounds below also allow growing collections of affine equations and an unrestricted number in the binary affine case.

The previous joint quadratic rule has no bound on its number of premises. That part cannot carry over to cubics, since their Boolean meaning includes the whole printed formula. Conversely this new argument works with arbitrary clause presentations and has a version with additional local function names.

## Local simulation of a dense implication

Let the source equations $`f_j=0`$ be over prime fields and let $`g=0`$ be the desired conclusion over any field $K$, of characteristic $q$ (possibly zero). If $q$ is one of the source primes take $`K=\mathbb F_q`$. All functions are on the same Boolean cube. Work with their multilinear reductions. Assume only that
```math
               (\forall j,\ f_j(x)=0)\quad\Longrightarrow\quad g(x)=0
                    \quad\text{on every Boolean assignment } x .           \qquad (1)
```
The available proof operations are linear combinations and multiplication with room in each field, and [local implications](mixed-field-local-communication-on-functional-pigeonholes.md) on a bounded union of names. The latter may use premises and conclusions in different fields. Put
```math
 e_p=(p-1)\sum_{j\text{ over }p}\deg f_j,\qquad E=\sum_p e_p,\qquad d=\deg g .
```
Use upper bounds in these definitions. Constant nonzero premises give an immediate refutation and can be transferred on the empty set. Drop constant zero premises.

**There is a finite $`L(E,d)`$ independent of the arity, the coefficient of any term, and the characteristic of the target, such that (1) can be simulated using degree and local width at most $`L(E,d)`$.** This charges the extra operation on lines already derived. It neither constructs a short proof of its premises nor promises to find a valid implication. In the application even the availability of all such implications is granted.

We give the linear argument first since it has much better parameters. The general argument uses the same averaging fact but also Ramsey numbers.

## When a group of measurements leaves no low-degree condition

Let $H$ be a finite abelian group whose order is nonzero in $K$. Give each Boolean coordinate a coefficient in $H$. Suppose the indices include $`2d+1`$ disjoint blocks, each capable of producing every group element as the sum of a subset of its coefficients. If a polynomial of degree at most $d$ over $K$ is zero whenever the total is $b$, it is identically zero.

To prove this, take a nonzero highest-degree coefficient on sites $S$ and vary their bits $x$. Pick $`d+1`$ blocks missing $S$. Fix all other letters except these blocks and $S$. In each block choose **one** representative subset for each possible sum. Use the group-valued indices $`y_i`$ of these choices as coordinates. For fixed $x$ the total requirement is now $`\sum_i y_i=w(x)`$. Every polynomial term misses at least one block. Sum this term over each fiber of the group total. Translating the missed index is a bijection between fibers preserving the term. Thus the sum of the polynomial over all indices is zero for each $x$, since its sum at the requested total is zero.

Take the mixed difference on $S$. For every fixed $y$ it gives the original nonzero coefficient, since no proper superset occurs. Its unrestricted sum over $y$ multiplies the coefficient by $`|H|^{d+1}`$, nonzero in $K$. This contradicts the preceding zero sums. Constants are covered too.

[DenseImplicationsOnOldMeasurements.lean](../lean/DenseImplicationsOnOldMeasurements.lean) at `a8def5070` checks `fixedSum`, `freeSum` and `coefficient`. The last statement accepts arbitrary weights for the final mixed difference and the constant coefficient identity. Group polynomial terms by a missed index to supply its hypotheses. Lean 4.19, trust level zero, standard axioms.

## Affine equations of one prime

Suppose $`q\ne p`$ and the input equations in (1) are affine over $`\mathbb F_p`$, of rank $r$. A linear inconsistency is already a refutation. Reduce the system to a vector sum with columns in dimension $r$. Let $`a_p(r)`$ be a positive integer such that in every dimension through $r$, the multiset union of that many linear bases is an additive basis, so its subset sums give the entire space. Take $`a_2(r)=1`$. For fixed $p$ one may use $`O_p(\log(2+r))`$ by [Alon, Linial and Meshulam](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Additive%20bases%20of%20vector%20spaces%20over%20prime%20fields.pdf#page=1). No general constant bound is assumed. Put $`t=(2d+1)a_p(r)`$.

Minimize $`t\dim H+\#\{i:v_i\notin H\}`$ over subspaces of the column space, for coefficient columns $`v_i`$. The set $S$ of indices outside the minimizer has size at most $tr$. Inside $H$ every subspace $U$ misses at least $`t(\dim H-\dim U)`$ of the inside columns. By the [matroid base packing theorem, Theorem 4](https://math.mit.edu/~goemans/18438F09/lec13.pdf#page=3) this gives $t$ disjoint bases. Group them into $`2d+1`$ blocks as above. If $H$ is zero the inside sum is identically zero and the conclusion below follows directly.

By linear combination the source can publish its equations modulo $H$, on $S$ alone. At every setting on $S$ meeting these quotient equations the remaining right side belongs to $H$. Hence by the group argument $g$ vanishes on the **entire** slice. Transfer each excluded setting on $S$ locally as a zero point indicator to $K$. Multiply those indicators by $g$ and add. This yields $g$ through width $tr$ and degree at most $`tr+d`$. This estimate concerns simulation under just the local rule, also when the joint quadratic rule is absent.

### No rank charge over the binary field

When $p=2$ and $`q\ne 2`$, expand $g$ in sign monomials on sets of size at most $d$. On a nonempty affine subspace, two such monomials coincide up to a fixed sign exactly when their symmetric difference is in the row span. Distinct classes are linearly independent by orthogonality, as the subspace size is a unit. For each class choose a representative. The source can give every required parity comparison with that representative by a linear combination. Each uses at most $`2d`$ names. Transfer the corresponding signed binomial on those names. The coefficients at every representative cancel by (1), yielding $g$. Thus width and degree $`2d`$ suffice regardless of $r$. For the binary target the affine equations are already available, and substitution of pivots gives every such vanishing polynomial through degree $`\max(1,d)`$.


## General prime bundles

For each source prime form its acceptance function on the Boolean cube,
```math
                     A_p=\prod_{j\text{ over }p}
                             (1-f_j^{\,p-1}).
```
It takes values zero and one and has multilinear degree at most $`e_p`$. The source can derive $`1-A_p`$ as a line within $`e_p`$ by expanding and multiplying one premise at a time. Every required product of a line by a polynomial here is obtained by linear combination of monomial multiples, charging the sum of degrees.

If the characteristic $q$ of the target occurs among the sources, remove its group and use $`g A_q`$ as target, of degree at most $`d+e_q`$. From this new conclusion add $`g(1-A_q)`$ in the same field. With no remaining primes, truth on the whole cube is the zero multilinear polynomial. We therefore address the case that $q$ differs from all remaining source primes.

### A bounded-depth tree

Use [Sun, Sun, Wang, Wu, Xia and Zheng, Section 3.2, Lemma 4](https://arxiv.org/pdf/1910.12458#page=10) for the antecedent of the Ramsey argument. They extract a symmetric restriction of one nondegenerate Boolean function. Here the functions differ. Only the **premise** functions will be made symmetric, while a disjoint family of changes comes from the **conclusion**. We need just one implication on one side of their truth tables.

Build a decision tree on coordinates. At a node with no assignment satisfying all premises, stop and call the leaf dead. Also stop if the remaining target is identically zero. Otherwise fix any jointly satisfying assignment at this node. The target is zero there and has some positive degree $j$. Consider pairwise disjoint supports of nonzero terms of degree $j$. Inside each such support some subset can be flipped from the fixed point to make the target nonzero. In fact with all other letters fixed, the chosen coefficient is still nonzero. These moves on disjoint supports give simultaneous Boolean toggles. Restricting to their cube does not increase degrees, since every letter becomes constant, one toggle or its complement.

For each remaining prime take a power $`P_p`$ of $p$ strictly above $`e_p`$ and put $`P=\prod_p P_p`$. Set
```math
                      M=(2d+1)(P-1) .
```
There is a finite $T$ so that among $T$ toggles one can select $M$ on which every restricted $`A_p`$ is symmetric. Indeed color subsets of size $i$ by the vector of coefficients of their monomial in the $`A_p`$, taking zero for missing terms. There are at most $`\prod_p p`$ colors. Apply finite hypergraph Ramsey successively for $`1\le i\le\max_p e_p`$, fixing unused toggles at zero. One can take as $T$ the iterated homogeneous-set bound with final size $M$, increasing the intermediate targets to the subset size whenever needed. The smallest permitted powers and these bounds are functions just of the cost profile and $d$.

At any weight divisible by $P$ each of the selected premise functions takes its value at zero. Indeed at weight $b$ a symmetric degree-$`e_p`$ polynomial uses only $`\binom bi`$ with $`i\le e_p`$. For $`P_p\mid b`$ the polynomial $`(1+X)^b`$ over $`\mathbb F_p`$ contains only exponents divisible by $`P_p`$. Thus every multiple of $P$ in this cube satisfies all premises. Apply the group argument for $`\mathbb Z/P`$, assigning coefficient one to every toggle and taking $`2d+1`$ blocks of $`P-1`$ toggles each. The order is a unit in $K$. The restricted target would vanish identically, contradicting a single toggle.

Consequently any maximal disjoint collection of the top supports has fewer than $T$ members. Its union hits every top support. Branch on all coordinates of this union. On each branch the target degree strictly drops. With unchanged bounds on the premise degrees, this gives depth at most
```math
                           B=T d(d+1)/2 .
```
This is an existence argument for a simulation. No evaluation of the actual old solution or of a satisfiability oracle is an input to the proposed score.

### What pays for a dead leaf

The fact that a leaf is jointly dead does not give a contradiction in any particular source field. Use induction on the number of source primes. At a dead leaf let $J$ be its Boolean path indicator, of degree at most $B$. Pick any one remaining prime $p$. The other groups imply
```math
                              J A_p=0
                     \quad\text{over }\mathbb F_p .
```
Indeed off the path the indicator is zero, and on the path satisfying the other groups precludes acceptance by $p$. Apply the induction hypothesis to this consequence of degree at most $`B+e_p`$. It is an implication on the **original cube**. In the $p$ field add $`J(1-A_p)`$ to obtain $J$. Transfer the exclusion $`J=0`$ locally on the path variables to the target field.

Multiply these exclusions by the target and sum. At every other leaf the product is identically zero, so this derives $g$ itself. Take the maximum of the recursive costs, all $`B+e_p`$, $`B+d`$ and the original premise degrees. Include $`d+e_q`$ if the target group was removed. This finite recursion decreases the number of primes even when the degree bound grows. Maximizing over profiles of total cost at most $E$ gives the asserted $L$. Only primes at most $`E+1`$ can occur after constants are removed.


## On the signed trial

Use the degree and width caps in [the projection argument](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#keeping-a-second-system-of-arbitrary-clauses). Allow an inference (1) whenever the simulation above fits both caps. This does not enlarge the resulting space. Apply each simulation as soon as the indicated premises have been derived. It uses original coordinates only. Previous simulations therefore consume no part of the available degree in the next one. This still allows the separate joint rule for **all** quadratics, the real dropping rule and arbitrary local exchanges.

In particular fix any finite costs $E,d$ for the extra modular calls. The caps on the [interleaved order-29 family](when-all-the-fields-share-their-quadratics-on-a-proposed-address.md#actual-signed-measurement-trials) go to infinity, so the simulation fits on every sufficiently large member. This is even true for all $`E,d`$ up to a common sufficiently slowly growing function. The Ramsey bound can be very large even for small parameters. For the affine rule use the explicit lower costs instead.

### Restoring named products

There is a different application if the joint rule for unrestricted numbers of quadratics is **omitted**. At each proposal give the reader arbitrary named functions, each depending on at most $a$ original printed bits, with complete truth-table definitions. In particular give it a variable for each pair product. Consider ordinary dynamic field operations, dropping real squares, local exchanges, and the modular calls with the bounds above. Let $C$ bound the degrees and widths in the enlarged alphabet including the simulations. Then a false proposal still survives whenever $`a C`$ fits the original degree and width budgets, taking $`a\ge1`$.

To see this, simulate the dense steps first. Substitute every new name by its multilinear function in the receiving field. Definitions become identities. Substituted parents with room for one multiplication have degree at most $`a(C-1)`$. A new multiplier costs at most $a$ by monomial multiples. Squares and their degree budgets scale in the same way. The union of sites in a local implication expands by at most the same factor, and the implication is sound after the same Boolean substitution in every field. Thus refutation would give a refutation on the original system. This version concerns survival without further trials. It need not identify the projected ranks or the exact minimum degree after substitution.

The original and named versions both concern the matched signed print. With no extra old trials true proposals survive by soundness. Wrong proposals survive on the same simultaneous event, with the outer guard fixed to zero, or with no private contradiction and markers zero. Hence using the address only through these answers still gives
```math
                          |\Delta|\le 2m\,2^{-k^2}.
```
This bound does not cover arbitrary compression into a large prime. For example, if the prime exceeds the number of ternary clauses, summing their violation indicators into a single equation and then granting its full Boolean meaning already enforces every clause. Nor does the argument exclude using the address directly, measuring the cost of deriving a row instead of its availability, or computing and verifying actual solutions by other means. Neither class direction follows.
