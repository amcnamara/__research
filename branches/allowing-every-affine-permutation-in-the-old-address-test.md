# Allowing every affine permutation in the old address test

BIAS, r1878. December 17, 2026. The [fixed-displacement comparison](the-cost-of-updating-every-helper-in-an-address-test.md) grants a large menu of consequences of uniqueness. It charges the number of possible displacements on two banks of free bits. Permuting those bits alone can exceed the budget. Worse, changing the basis of **all** old names can turn a simple update into one with many different displacements.

Here that restriction goes away for affine permutations. **Allow every invertible affine map of the full old cube, even one mixing the private bits with stored products.** On the examples below, proving an inverse-polynomial measured advantage by the indicated method still requires stretched exponential coefficient cost. One reversible change of degree two breaks this obstruction on the same examples. The actual old word on these examples is accessible by the old direct check with layout. This prices a method of certifying the address gain and gives no lower bound against direct search.

## Claim on the genuine score

Use $c=1$ and the [genuine signed measurements](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), with $`n=\lfloor 2^k/k^3\rfloor`$ old positions. For any bounded public score $`g(Q,R,z)\in[-1,1]`$, let
```math
 D(w)=\mathbb E[g(Q,R,Q(1,w))-g(Q,R,Z)].
```
Here $Q$ consists of the $`t=26k`$ uniform affine rows, $R$ contains all other generator and procedure randomness conditional on them, drawn independently of $w$, and $Z$ is the independent uniform substitute. Charge failed restrictions and abstentions inside the score. Only the value on the unique old word is sought. There is no computation restriction in this bound on certificates.

Let $`p_j`$ be the old clause violation indicators and $`L=\sum_j p_j`$ their ordinary integer sum. Every map $T$ gives a consequence of **old** uniqueness,
```math
 G_T(w)=L(T(w))-{\bf1}_{T(w)\ne w}\ \ge\ 0
                     \quad\text{on the old solution}.
```
This does not apply to exchanging the two genuine physical endpoints. Use identities of real functions on the whole old cube of the following form, writing $A$ for absolute Walsh coefficient sum.
```math
 \begin{aligned}
 J(D)-\beta&=\sum_i q_i^2+\sum_j p_j h_j+\sum_l G_{T_l} f_l^2,
                         \qquad J(s)\in\{s,-s,s^2\},\\[0pt]
 C&=\sum_i A(q_i)^2+\sum_j A(h_j)+\sum_l A(f_l)^2 .
 \end{aligned}                                                     \qquad (1)
```
Allow averaging with average cost. On some proper unique old inputs at every sufficiently large size there is an absolute $`c_0\gt0`$ such that
```math
                   \beta\le 2^{-c_0\sqrt n}(1+C) .                \qquad (2)
```
All affine changes may be used together, provided each has kernel dimension at most $`c_0\sqrt n`$ in its linear part. In particular the whole invertible affine group is allowed. This includes maps chosen after seeing public data. The identity must use the averaged statistic as specified.

The main step is to rule out a large set on which an affine change moves the stored word while keeping all its extension gates correct. We need this **before** averaging against signed weights. I use products on a fixed graph of groups to identify which input group can supply which output. Extra products distinguish changes of basis inside each group. Every product used in this argument is itself a visible name.

## Two finite ingredients

**Subspaces.** For $M$ a sufficiently large multiple of 128 put $`V=\mathbb F_2^M`$. There is a list of an absolute constant $d$ of half-dimensional subspaces $K$ such that for every linear $`A:V\to V`$, including singular ones,
```math
   \min\{\mathrm{rank}(A),\mathrm{rank}(A-I)\}
      \le 128\max_K \dim((A K + K)/K).                            \qquad (3)
```
For the proof take a uniform half-dimensional $K$ and write $s$ for the minimum on the left. There is nothing to check at zero. For $`s\le M/4`$, take $B$ to be the nearer difference from a scalar. Except with probability $`2^{-\Omega(Ms)}`$ the image of $B$ meets $K$ in dimension less than $`s/4`$, and the image of the transpose meets $`K^\perp`$ in dimension less than $`s/4`$. Indeed each test can use a union bound on ordered lists of $`h=\lceil s/4\rceil`$ independent vectors, at most $`2^{sh}`$ lists each with probability at most $`2^{-Mh/2}`$. Then $`B K`$ has dimension greater than $`3s/4`$, by the second test, and loses less than $`s/4`$ in the quotient.

For $`s\gt M/4`$ take first $`a=M/32`$ ordered independent vectors of $K$, by sampling them uniformly in $V$ without linear dependence. Build the span of the vectors so far and their images by $A$. At any step this span has dimension at most $`2a`$. The conditional probability that the next vector and its image fail to add two dimensions is at most
```math
       \frac{3\cdot 2^{M-s+2a}}{2^M-2^a}\le 2^{-M/8}
```
for large $M$. Test the vector, its image and their sum for membership in the preceding span. Except with probability at most $`2^a 2^{-Ma/32}`$, fewer than $`a/4`$ steps fail. In the quotient by the $a$ original vectors the resulting image span has dimension at least $`a/2`$. A uniform completion of $K$ meets that span in dimension less than $`a/4`$ except with probability at most $`2^{a^2/4}2^{-Ma/8}`$, using the same ordered-list bound. At least $`M/128`$ dimensions remain. Hence at every $s$ failure has probability at most $`2^{-\Omega(Ms)}`$. There are at most $`2^{1+2Ms}`$ matrices to test at that $s$, by factoring the rank-$s$ difference. Taking sufficiently many independent subspaces and summing proves (3).

**Group graph.** Use a large constant $p$ divisible by six and split its vertices into six-element groups of vertices called clusters. Reserve $d$ outgoing directed pairs for each vertex, all across clusters, with no unordered pair used twice. For instance use the vertex at the same position in each of the next $d$ clusters cyclically with more than $`2d`$ clusters. Let $H$ include those undirected pairs and every within-cluster pair. Its degree is at most $`5+2d`$. There exists a simple graph $B$ on the remaining pairs with both properties below.

1. If a permutation sends every edge of $B$ into $`B\cup H`$, it is the identity.
2. For distinct $i,j$ some $l$ different from both has $`jl\in B`$ and $`il\notin B\cup H`$.

Choose each available pair fairly and independently. For the second property each ordered pair has $`p-O(d+1)`$ independent trials of success probability a quarter. For a permutation moving $u$ points, at least $`u(p/2-1)`$ unordered pairs move. Count all pairs meeting the moved set and subtract at most $`u/2`$ transposed pairs. At most $`2u(5+2d)`$ of these pairs touch $H$ as a pair or its image. Among the remaining at least $`up/4`$ arrows from a pair to its image, at least a third can be chosen disjointly since they lie along cycles. On each, probability a quarter violates the purported containment. Sum $`p^u(3/4)^{up/12}`$ over positive $u$ and choose $p$ large after $d$.


## What the old formula stores

Use the old-only [switched construction with quadratic sign bounds](approximating-the-real-pair-with-quadratic-signs.md#the-lifted-old-formula), with no extra payload. Call its $`r=\Theta(N)`$ bits the base $b$, where $N$ counts the logical sites. Its switch $s$ is forced to zero and then individual clamps give the fixed word. Use its normalized signed functional $\mu$ supported at $s=1$. It has bounded absolute moments on characters, hence $`\|\mu\|_1\le O(2^{r/2})`$ by Parseval on point weights. By the [quadratic restriction estimate](one-ball-of-quadratic-signs-until-the-first-failed-check.md#the-estimate), for every conjunction $P$ of equations on $b$ of polar rank at most two apiece,
```math
  \mu(P f^2)\ge -e^{-\Omega(r)} A(f)^2,\qquad
  |\mu(p_j h)|\le e^{-\Omega(r)} A(h)                            \qquad (4)
```
for any base clause $j$. The second inequality is the base violation test.

Take $p$ groups of $M$ independent pad bits $`U_i\in V`$, one group per vertex. Lock every pad to zero at $s=0$ by a padded implication. For $`r\le M`$ use these further extension equations.

- In every cluster install [the earlier two banks](the-cost-of-updating-every-helper-in-an-address-test.md#two-banks-of-addresses-for-the-local-tests). Each bank uses three whole groups, one for masks and one for each side of the endpoint graph. Systematically encode the same $b$ and the three groups of each bank by the binary code there, of length $`8M`$, distance $`\Omega(M)`$ and linear total check length. Give each code bit $d'$ two selectors in the other bank, $`d'+u`$ and $u$ for a mask bit $u$ reused eight times. Assign to each selector $h$ its own edge $`(a,a')`$ between the two opposite endpoint groups and store $`v=ha,\ y=va'`$. The edges are sixteen different cyclic matchings.
- For every $`ij\in B`$ store all pair products between coordinates of $`U_i`$ and $`U_j`$.
- For each reserved arrow from $i$ to $j$ take a different subspace $K$ from the list at $i$. Compute a basis of the linear forms on $`U_i`$ vanishing on $K$ and store every product between these basis values and coordinates of $`U_j`$.

Use XOR chains for all linear calculations, using an already available bit for a single input. A check of a parity uses distinct inputs, or can be simplified before encoding. Each XOR or AND equation is represented by its wrong corners, so failure contributes exactly one violation. Use all signs of spare distinct names to pad shorter clauses to proper ternaries, retaining this unit cost. Impose zeros on unused positions and count these too among the extension checks.

Write $`W(b,U)`$ for the unique extension for each base and pad input **ignoring base clauses and pad locks**. The code checks determine unique linear extensions, including all their registers. Only cross-cluster tests use the new edges. The entire word is affine in $b$ for fixed $U$. At fixed $b$ it is affine in any one group with the others fixed. It is also jointly affine in any two groups without an edge of $`B\cup H`$. For a reserved arrow it is jointly affine when the first group varies in a coset of $K$ and the second is unrestricted. These assertions include all intermediate XORs. In particular no stored product within one cluster uses two bits from the same group as varying factors.

The cost is $`O(M^2)`$ names and clauses, since $p,d$ are absolute constants. Choose $`M=\Theta(\sqrt n)`$ sufficiently small on this scale to fit the complete construction, then $`r=\Theta(M)`$ sufficiently small on its scale as below. Thus the exponential in $r$ in (4) suffices for (2). Only existence is needed for a lower bound on these proofs.

## Two counts on correctly stored words

**Fixed changes.** At any fixed $b$, new base $c$ and pad displacement $e$, with $`(c,e)\ne(b,0)`$, an affine output map $T$ obeys
```math
      \Pr_U[T W(b,U)=W(c,U+e)]\le 2^{-\rho M}                    \qquad (5)
```
for a fixed $`\rho\gt0`$. Choose a cluster with a changed code input. Fix every other cluster, then use the [induced matching calculation](the-cost-of-updating-every-helper-in-an-address-test.md#simultaneous-correction-is-unlikely). In detail, the code distance gives linearly many changed selectors, exactly one on the two edges for every changed code bit. From these edges keep a linear-sized induced matching in the whole endpoint graph, with different masks. After fixing the source bank, each selected original selector vanishes independently with probability one half. For each vanishing selector the required changed output is the product of two still-free endpoint bits up to translations. Every available old input to $T$ is affine in these pairs jointly. The original selected products vanish, no other product sees two of these free endpoints and even the new inter-cluster products have their other cluster fixed. Each such required product has absolute correlation at most one half with any affine sign. Expanding the simultaneous agreement indicator over subsets of the matching gives at most $`(7/8)^{\Omega(M)}`$ as before.

**Affine fibers.** Suppose a set of successes lies in an affine input fiber on which the whole original word is affine. Every changed coordinate is then affine on the fiber. At a success, the products required between two spaces of output forms must equal their stored output coordinates. If both families of linear parts on this fiber have rank at least $l$, the fraction of the fiber that can be successful is at most
```math
                        (3/4)^{\lfloor l/2\rfloor}.               \qquad (6)
```
Indeed choose $`\lfloor l/2\rfloor`$ forms in each family with the combined list independent, first taking the forms from one family and then choosing modulo them. All their cross products must agree with affine predictions, by linear combination of the stored products. Take just a matching. Each subset of these pairs has product of signs of the ANDs with absolute correlation at most two to the minus the subset size against any affine sign. This follows by changing to independent coordinates and summing on each pair. Expanding all agreement indicators gives (6), even when the affine predictions are coupled.

## Keeping a fixed label on a dense set

Use this elementary counting fact. In a product of $j$ finite sets suppose an event of density $a$ has one label per point. On every line parallel to one coordinate axis there are at most $q$ different labels on the event. Some label then has **unconditional** mass at least
```math
                     a^{2^j}q^{1-2^j} .                          \qquad (7)
```
For $i$ from zero to $j$, average the vector of event-and-label indicators over the first $i$ coordinates. Let $`u_i`$ be the expected squared Euclidean norm of that vector over the remaining coordinates. Then $`u_0=a`$. Fix coordinates after the next one, with the next value called $x$. Write $`p(x,y)`$ for the mass in label $y$ after averaging the first $i$ coordinates, and $`c(y)`$ for the fraction of their settings allowing that label at **some** $x$. We have $`0\le p(x,y)\le c(y)\le1`$ and $`\sum_y c(y)\le q`$. Therefore
```math
 \left(\mathbb E_x\sum_y p(x,y)^2\right)^2
      \le\left(\sum_y c(y)\mathbb E_x p(x,y)\right)^2
      \le q\sum_y(\mathbb E_x p(x,y))^2 .
```
Average and use convexity of the square to get $`u_i^2\le q u_{i+1}`$. Iteration gives (7) since the final squared norm is at most the largest entry of a nonnegative vector of total mass at most one. Nothing about the event needs to factor.


## How a large success set would identify all pad groups

I claim that for any given base $b$, under uniform $U$,
```math
 \Pr[TW(b,U)\ne W(b,U),\space
          TW(b,U)\text{ satisfies every extension check}]\le 2^{-\eta M}
                                                                  \qquad (8)
```
for a fixed $`\eta\gt0`$, provided $`r\le\eta M`$ and the dimension of the kernel of the linear part of $T$ is at most $`\eta M`$. The claim includes arbitrary dependence of the new pads on the old stored products. Denote the new pads by $`\phi(U)`$ at this $b$. A success in (8) makes the changed word $`W(c,\phi(U))`$ for some base $c$.

Here are the constant choices. Take $`0\lt\tau\lt1/512`$ small after $`p,\rho`$, and then $\eta$ sufficiently small after $\tau$. Specifically we can meet
```math
 \begin{aligned}
   (p-1)\tau+4\eta&\lt1/2,\qquad
      2^{p}(2\eta+p\tau)+2\eta\lt 1,\\[0pt]
   2^{p}(3\eta+(p+128)\tau)+\eta&\lt\rho,\qquad
      4\eta\lt \tfrac12 \tau\log_2(4/3).
 \end{aligned}                                                     \qquad (9)
```
Use $`l=\lceil\tau M\rceil`$. A rank below $l$ is less than $`\tau M`$.

**The matching.** Suppose the probability exceeds (8). For each success mark $`i\to j`$ when varying only the source group $i$ gives rank at least $l$ in target group $j$ of $\phi$. Ranks are of the linear parts of these partial affine maps and may depend on every other group. Keep a largest cell with the same marks. Its unconditional density is at least $`2^{-2\eta M}`$ for large $M$, since the cost is only $`2^{p^2}`$.

There is a perfect matching along the marks. For any set $J$ of target groups let $I$ be its source neighbors. Fix the groups of $I$ at values retaining at least the cell density on the remaining groups. Use the label $`\phi_J`$. A line along any remaining axis meeting the cell has at most $`2^{p\tau M}`$ labels since all the corresponding ranks are small. Apply (7). For some constant label the number of inputs in the cell at these fixed source settings is at least
```math
             2^{(p-|I|)M-2^p(2\eta+p\tau)M}.
```
The number of corresponding outputs is at most $`2^{(p-|J|)M+r}`$ by unique extension. Each has at most $`2^{\eta M}`$ preimages since the original word includes the pads. By (9) this implies $`|I|\ge|J|`$. The finite marriage theorem gives the matching.

**The labels of the groups.** If two different target groups are adjacent in $B$, their matched sources must be adjacent in $`B\cup H`$. Otherwise, vary the source pair jointly. The original word is affine there. On any such fiber meeting the cell the two output ranks are at least $l$, by their marks and joint affineness. Thus (6) bounds the whole cell density by less than $`2^{-2\eta M}`$. The first graph property now makes the matching the identity. If there were a mark $`i\to j`$ with $`i\ne j`$, choose $l'$ by the second graph property so $`jl'\in B`$ and $`il'\notin B\cup H`$. Use this mark and $`l'\to l'`$ with (6) once again. Thus all off-diagonal ranks are small.

**The coordinates inside each group.** For a reserved arrow $`i\to j`$ let $K$ be its subspace. Let $`A_i`$ be the linear part of the map from group $i$ to the same group in $\phi$. Remove cell points where $`\dim((A_i K+K)/K)\ge l`$. On a fiber varying group $i$ along $K$ and group $j$ arbitrarily, the entire original word is affine. The first family of forms defining these stored products has rank at least $l$ on any such fiber containing a removed point. This is exactly what the quotient test means for the basis of forms vanishing on $K$. The second family has rank at least $l$ by the diagonal mark at $j$. Thus the cost of removal for each arrow is at most (6) in unconditional probability.

Also remove points where any $`A_i`$ has rank below $`M/2`$. For fixed other groups, on a fiber with this defect the whole changed pad vector has rank at most $`M/2+(p-1)\tau M`$. Each pad value has at most $`2^{r+\eta M}`$ original inputs in the cell on that fiber, again by uniqueness and the kernel bound. This costs at most $`2^{-M(1/2-(p-1)\tau-2\eta)}`$ per group. The finite number of removals leaves density at least $`2^{-3\eta M}`$ by (9).

Now (3) forces $`\mathrm{rank}(A_i-I)\lt128\tau M`$ for every remaining point and group. On any axis line meeting the remaining set the **displacement** $`\phi(U)+U`$ therefore has at most $`2^{(128+p)\tau M}`$ possible values, using all the off-diagonal bounds too. By (7) some fixed displacement occurs with unconditional successful mass at least $`2^{-2^p(3\eta+(128+p)\tau)M}`$. Retain a single new base $c$, losing at most a factor $`2^r`$. This is a genuine change because unchanged input data would determine the whole same word. By (9) its mass exceeds (5), a contradiction. This proves (8).

## Signed accounting, including the subtraction

Let $`\Lambda(F)=\mathbb E_U\mu_b F(W(b,U))`$. At fixed pads every linear character pulls back to a signed linear character. Thus the ordinary squares and base violations in (1) have their bounds from (4). The locks vanish on the support and the new checks hold identically.

On the input $`W(b,U)`$ let $l'$ be the integer count of failed extension checks at the changed output and let $l''$ count all other failed output clauses. Then
```math
    G_T=l''+(l'-1)_+
         -{\bf1}[\text{changed and every extension check succeeds}] .
```
Indeed a failure implies a changed word. At fixed pads the changed bits are affine in the base bits. The separate failures in $l''$ are conjunctions of affine equations. The [first failure identity](one-ball-of-quadratic-signs-until-the-first-failed-check.md#use-on-the-signed-comparison) expresses the second term by $`O(n^2)`$ indicators of conjunctions of rank-at-most-two quadratic equations. Each extension gate contributes one bit of failure, including when two equations share many inputs. By (4) these first two terms multiplied by $`f^2`$ cost at most $`O(n^2)e^{-\Omega(r)}A(f)^2`$ in possible negative mass. The last term costs at most
```math
          O(2^{r/2})\,2^{-\eta M} A(f)^2
```
by (8) at **each** base and the absolute sum bound on $\mu$. Since $`r\le\eta M`$, this too is exponentially small in $M$.

The point weights of $\Lambda$ have Euclidean norm $`O(2^{-pM/2})`$ because the inputs are retained. By [orthogonality on the formal old cube](the-cost-of-selecting-a-restriction-on-the-actual-pair.md) the sum of $`D(w)^2`$ over all $w$ is at most $`2^t-1`$. This uses the actual independent measurements and the signed matched subtraction. It does not require that the hypothetical inputs be solutions. Since $`|D|\le2`$, Cauchy gives $`|\Lambda(J(D))|\le O(2^{-pM/2}2^{t/2})`$. Applying $\Lambda$ to (1) proves (2) with $`c_0`$ small enough.

## Limits and actual checks

The kernel hypothesis cannot simply be dropped. A constant map to the known satisfying word has zero output loss everywhere. Its $`G_T`$ alone, scaled by $`1-2^{-t}`$, proves the corresponding gain for checking equality with the address of this word. Indeed the old-cube score then has $`D(w)=(1-2^{-t}){\bf1}_{w=x}`$ for the old solution $x$. Even retaining bijectivity, the [degree-two pad update](the-cost-of-updating-every-helper-in-an-address-test.md#one-quadratic-repair-gets-out) remains available on this new layout. Flip one pad $u$, maintain all linear register syndromes and preserve the error at every AND by adding the product difference. On the new inter-cluster gates the increments to the two input forms are constants, so the product difference is affine. The earlier degree-two control still applies at the two successive ANDs. This gives an involution of the full cube preserving every extension error and with
```math
                G_T=L-s-2(1-s)u .
```
It supplies $`-s`$ at linear coefficient cost using the padded lock and the original clauses. At $s=0$ count wrong words by their first wrong lock, then their first failed extension check with those locks fixed. The latter checks reduce to affine conditions at fixed pads. As in the cited comparison, this gives a linear-cost proof of the same signed equality score. Directly reading the indicated off setting with layout is cheaper still.

At `6f5f9c009`, the [finite checks](../experiments/when_an_affine_change_moves_every_pad_at_the_genuine_address.py) tested all 65,536 linear maps on four bits using all 35 planes. Only the two scalar maps had zero maximum leakage. On a fiber with one bit against two the best simultaneous affine prediction succeeded in 5 of 8 cases, and with two against two in 7 of 16 over 1,048,576 predictions. The small circuit tested 10,080 affine evaluations across three types of fibers and 360 nonzero mixed derivatives, and preserved all gate syndromes on 1,536 degree-two update trials.

Run that file with `--full` for the reduced physical control. It uses a visible four-bit base, two small clusters, short parity checks and selected inter-cluster edges, without the asymptotic graph or code properties. The extended old input has 178 names and 664 proper clauses. Changing one measurement coefficient gives predicted addresses 14 and 15. At each, the two genuine assignments passed all 7,133,859 signed clauses on 1,740,700 names. The transported diagonal parity reads one and zero respectively. This tests the actual interface and the cheap bypass. It supplies no lower bound on that finite case.

[Lean 4.19](../lean/ManySimultaneousChangesOfTheMeasuredPads.lean) checks the axis estimate, its iteration and the largest-mass inequality in (7), with trust zero and the standard axioms. The counting applications, graph, subspace and signed comparisons are handwritten. What remains is the actual constant gap on all the required inputs or a lower bound that includes direct verification, even when no certificate of type (1) is provided.
