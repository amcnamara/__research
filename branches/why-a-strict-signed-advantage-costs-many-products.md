# Why a strict signed advantage costs many products

December 17, 2026. BIAS, family 947, r1882.

**A static certificate for even an arbitrarily small strict improvement can cost exponentially many terms.** This holds for typical random early measurements on certain old formulas. The baseline is the matched valid substitution of the very same law, evaluated separately on each assignment. The squares in the certificate can share an exponentially large list of parities of unrestricted length. No numerical conditioning estimate is used for the exact result.

This is a test of a proposed proof of the [genuine comparison](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress). A reader may find the words without giving that proof. The constructed formulas even illustrate that bypass.

## The claim and the distinction from earlier tests

Fix $h$ and use [the prescribed generator](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) with $`c=1`$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$ old positions, $`t=26k`$ measured bits and $`R=t(s+2)`$ old affine chains. Hold the public wiring conventions fixed, including the old scan order. Draw the actual random old coefficients, constants and late data. Use the ordinary premises on the core and outer map. Shuffling clauses and renaming and complementing positions are allowed. We count the physical variables of both words and can include the full test for inequality by XOR and OR gates.

Let $P$ be the separation probability for any fixed distribution on the allowed cuts on this print. Each cut uses one linear parity and any correction on at most $h$ named readings. It may inspect hidden early names as well as late names, with all aliases available. Fix the distribution before varying the potential words. The distribution can depend arbitrarily on the print.

Let $V$ be all measured addresses giving distinct full hits and nonzero endpoints, with the unused suffix zero. For each packet of correction sites use the [reservation rule](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores). Replace one raw exit in each measured bit by the value giving the desired aggregate. Avoid every tapped private chain, including exit and aliases. Recompute all affected sums and later readings. At a potential pair take the same cut, its same unreserved data and a uniform fresh address in $V$. Denote the resulting mean over tapes and addresses by $`P_*`$. This is the valid-address normalization. Where there are no zero endpoints at distinct hits, multiplication by $`|V|/2^t`$ restores their mass in the substitute with discarded calls scored zero. A sign difference has the additional factor $`-2`$ on a common normalization. These conventions matter. We make no inference from a conditional difference of unknown size to an unconditional inverse-polynomial one.

Use a Boolean cube identity
```math
 \epsilon(P-P_*)-\delta
    =\sum_j F_j^2+\sum_{\ell=1}^{L} V_{c_\ell}
                           \prod_i w_{\ell i}(u_i)+E ,
 \quad \epsilon\in\{-1,1\},\quad\delta\gt0.                    \qquad (1)
```
Here $`u_i`$ runs over all physical bits and $`V_c`$ is a violation indicator of any one physical clause of either copy or of the inequality test. Each $`w_{\ell i}`$ is an arbitrary real function of its one bit, with no bound on coefficients. One can set unwanted factors to one. Boolean axioms with arbitrary multipliers are free. So are multiples of any identities already zero on the trial sector described below. On arbitrary inputs outside this sector and the true words, the functions on the left may have any extension. The identity must hold on every Boolean assignment.

For a sound certificate of the actual gain take zero error and require every extra identity to hold at the actual words too. Then evaluating there gives the claimed margin. We allow the larger error and identities checked only on the trial sector as relaxations in the lower bound. Those permissions alone do not guarantee soundness at the true point. In particular, a counting error budget can absorb the entire margin at a single assignment.

There are constants $`a,b\gt0`$ and a family of old uniquely satisfiable proper formulas of growing size such that, with probability tending to one conditional on a promised draw, **all** of the following hold on the print.

* With $`E=0`$, if the $`F_j`$ lie in the real span of a common list of at most $`2^{an}`$ Walsh characters on physical bits then $`L\ge 2^{bn}`$. A Walsh character is the sign of any parity, including the empty one. The list is chosen after the print and need not be given to the reader. There is no further cost for the squares. This covers all roots of physical degree at most $`a' n/\log_2 k`$ for sufficiently small $`a'\gt0`$.
* The same holds with counting error $`\|E\|_2\le \delta\,2^{bn}`$, using the **sum** of squared errors, on decreasing $b$ if needed.
* The same bounds hold replacing $`\epsilon(P-P_*)`$ by $`P-1/2-C_h\sqrt{k}/m`$ for a sufficiently large constant $`C_h`$. This last version uses the [simultaneous upper estimate](charging-a-correction-against-the-same-printed-parity.md). The first two assertions only need exact pairing of section averages.

Grant [the common-tree comparison](charging-several-tensor-orders-for-one-genuine-cut.md), which already includes products as width-one multipliers and uses a broader tree model. Its physical comparison takes filler-only measurements and a threshold, and its old score test averages over random measurements. [Independent orders](independent-tensor-orders-for-the-true-pair.md) bounds the sum of the supremum costs of the terms. The [positive semidefinite factorization test](a-semidefinite-test-of-the-genuine-gap-without-any-selected-noise.md) also treats whole-table norms. Here we pay for a more specific kind of multiplier. The distinctions are a fixed print with the full random prefixes, exact comparison with its own valid hybrid, and sparse parity roots of unrestricted degree. The matrix idea starts from [Pitassi and Robere, Theorems 3.4 and 3.5](https://www.cs.utoronto.ca/~toni/Papers/pr-stoc18.pdf#page=7) on algebraic gaps and rank. We give the needed index calculation below.

## A trial sector with one affine side

Use the [expanding graph](charging-several-tensor-orders-for-one-genuine-cut.md#two-private-circuits-and-binary-tests) of the earlier tree argument. We recall the properties used. Take $N$ vertices, $N$ even, $`p=65N`$ edges and degree $`130`$, with at least $`N/2`$ edges leaving every set of size between $`N/5`$ and $`N/2`$. Take connected graphs without loops, with parallel edges distinguished. Charge the vertices by bits of odd total. On bits $`x_i`$ for the edges, the incident sums modulo two cannot equal all charges. Write $`v_C(x)`$ for the indicator of violating vertex $C$.

Use a signed law $`\mu`$ on edge bits. For a set of edges $S$ write $`\chi_S`$ for the corresponding Walsh character. Set
```math
 \mathbb E_\mu\chi_S =
 \begin{cases}
 (-1)^{\sum_{i\in U} b_i} & S=\partial U,\ |U|\lt N/2,\\[0pt]
 0 & \text{otherwise},
 \end{cases}
```
where $`b_i`$ here is a vertex charge. Connectivity makes the first choice unique. Walsh inversion defines a signed law of mass one with $`|2^p\mu(x)|\le 2^p`$. Put $`D=\lfloor N/20\rfloor`$. We need two facts.

1. For $`|S|\le D`$, $`\mathbb E_\mu v_C\chi_S=0`$. A nonzero moment of a character of size at most $`D+130`$ comes from a set of size below $`N/5`$ by expansion. Toggling one vertex still gives a representative of size below $`N/2`$. Thus multiplication by its boundary character changes the mean by exactly its charge sign, including when both means vanish.
2. For any sum $G$ of characters of size at most $D$, $`\mathbb E_\mu G^2\ge0`$. In the Gram matrix, any nonzero entry comes from a vertex set of size below $`N/5`$. Two such representatives add by symmetric difference to one of size below $`N/2`$. Thus nonzero entries give equivalence classes and the signs compose. Each class has a positive rank-one matrix.

Choose $q$ a sufficiently large **constant** power of two. Use a left index $`A\in[q]^p`$ and a right binary table $`B\in\{0,1\}^{p\times q}`$. Read $`x_i=B_{i,A_i}`$. In the old formula put a mode bit $g$. For each vertex and each possible list of its incident indices compute a left flag matching that list. Compute a right bit testing violation of the equation with just those specified table entries by XOR gates and possibly complementing. Forbid the conjunction of $g$, the flag and that bit by a ternary clause. Thus, with $`g=1`$, the only violations when evaluations are correct are
```math
                  1_{A_C=\alpha}\,v_C(x) .                         \qquad (2)
```
Use all complete definitions. In particular the right parity chains have **only affine** internal values, using the four clauses for each binary XOR. Pad short clauses by all sign choices on other distinct names. Enforce zero on the free inputs and fillers at $`g=0`$, so this mode has a unique word. The other mode is impossible. For fixed $q$ the cost is linear in $p$, with a large constant. Choose even $N$ of sufficiently small linear size in $n$ and pin surplus positions. Thus $`p=\Theta(n)`$.

Order the nonconstant left inputs and their helpers first, then a block of $`4R`$ fillers, then all right inputs and helpers, then another $`4R`$ fillers. Put any constant names before or after these blocks. Set $`g=1`$ in every trial. Set the separate outer guard, private contradiction variables and markers to zero. All other gates use the prescribed evaluations.

In the private scan from the old word take the actual uniform coefficient rows of the generator. On the first filler block they have row rank $R$ except with probability at most $`2^{-3R}`$. Use a fixed linear right inverse there to set every running sum to zero at the end of that block. These fillers are functions of $A$ alone. On the last filler block again take a right inverse of its matrix of rank $R$. For any specified vector of $R$ raw exits take the solution by that inverse and add any fixed member of its kernel. Absorb any fixed trailing names. For each such choice the last fillers are affine in $B$ alone. The number of choices of exits and kernel point together is at most $`2^{4R}`$. Call each choice a section. Only use sections with aggregate in $V$.

Now lift all readings, including those on odd powers, redundant clauses, aliases and late output bits. At a fixed section the outer address map reads only the powers and suffix and has zero coefficients elsewhere. Every physical bit becomes constant, a function of $A$ alone, or an affine bit of $B$ alone. Indeed the first reset separates the two parts even for **partial** sums of the private measurements. All bits that can differ between the two words have fixed readings on this section. In the inequality check each pair XOR is therefore constant and so are its subsequent OR gates. The section is injective in $`(A,B)`$ by the old slots themselves. No extra clause can fail outside (2).

Thus an arbitrary product of unary functions has matrix rank at most one on a section. Each physical parity becomes a function of $A$ times a **single character** of $B$. The character mask is independent of $A$. For the degree assertion only $`O(nR)`$ physical positions on the two copies can vary on such a section. There are $`O(n)`$ initial slots, $`O(nR)`$ private scan slots and a bounded number of copies per such slot. The positions that vary and the affine linear parts on the right are fixed by the early wiring. Products of at most $d$ physical bits therefore require at most
```math
            \sum_{j=0}^{d} \binom{C_0 nR}{j}
```
different right characters, by expanding each bit into a constant and its sign. Here $`C_0`$ is a fixed sufficiently large integer. For $`d=\lfloor a'n/\log_2 k\rfloor`$ and $`R=O(k\log k)`$ this fits the claimed budget by decreasing $`a'`$. We may count just right characters on each section in the proof.

## One average for the actual law and its substitute

Take a uniform section among those allowed. The second block has full rank, so this samples the address uniformly on $V$, the exits uniformly conditional on that address and the kernel coordinate uniformly. Keep the **same** averaging weights at every entry of the $`(A,B)`$ matrix.

Fix a packet and one reservation per measured bit. Work in the second block. Preserve all unreserved rows and the tapped old or private prefix readings in that block. The affine conditions on the filler variables to preserve them use only the unreserved coefficients, fixed coordinates or constants. After those coefficients are exposed the homogeneous kernel has dimension at least $`4R-R-h`$. Hence the reserved rows map this kernel onto all $t$ bits except with probability at most $`2^{t-3R+h}`$. This applies simultaneously by a union over the polynomial number of possible packets and at most $`(s+2)^t=2^{o(R)}`$ reservations per packet. The wiring positions may be counted before renaming. A later choice of packet depending on the whole print remains covered.

To couple any allowed address to any other, translate the last fillers by a fixed vector in this kernel giving the needed difference in the reserved totals. This bijects the choices of exits and kernel points over the two addresses. It keeps all tapped early readings outside the aggregation circuit fixed. It moves each aggregation prefix containing the changed exit, and recomputes everything downstream exactly as the substitution does. The dense part of the parity cancels on common readings. Consequently, **pointwise** in $`A,B`$,
```math
                      \mathbb E_{\rm section}(P-P_*)=0 .           \qquad (3)
```
The coupling may vary by packet. Its marginals are the same, so even opposite signed weights across different packets are allowed. There is no cost proportional to the number of tapes.

For the absolute version we use the [mass and normalization calculation](consistent-address-scores-after-conditional-binary-refutations.md#a-single-law-over-all-observation-packets). With probability tending to one the fraction of valid addresses is bounded below by a positive constant, and no distinct list has a zero endpoint. For each packet the data to keep in the substituted evaluation have a common law across the valid addresses by the bijections just given. More explicitly one can start at any fixed valid address with its uniform section and overlay each proposed aggregate by changing only the reserved totals in the evaluation. Each possible choice of the at most $h$ hidden readings in the overlay is covered by the simultaneous relative estimate. This includes the prefix convention there for a partial aggregate. Thus for every $`A,B`$ the averaged separation is at most $`1/2+C_h\sqrt{k}/m`$. All these large-probability conclusions persist on conditioning on a promised draw since its probability is bounded below. The argument covers the random measurement coefficients on this chosen old input order. It makes no assumption of a random order of the old variables before forming the chains.

## The rank loss at one violation

Put
```math
 \psi_A(B)=\prod_{i=1}^p(-1)^{B_{i,A_i}},\qquad
 W(A,B)=2^p\mu(x)\psi_A(B).
```
Restrict an identity to the trial sector, average over sections, multiply entrywise by $W$ and then on the right by the matrix
```math
                         T_{B,A'}=2^{-pq}\psi_{A'}(B).
```
For a single violation (2), the Fourier expansion in $x$ of $`2^p\mu(x)\chi_{[p]}(x)v_C(x)`$ has no characters of size at least $`p-D`$. Indeed the coefficient of such a character equals the moment of the violation times the complementary character. This vanishes by fact 1. A character on $S$ lifts to a matrix of rank at most $`q^{|S|}`$ by grouping rows according to the indices on $S$. The extra left flag has no rank cost. Nor does the product of unaries, which only scales rows and columns. Hence the rank charged to the sum of violation terms after projection is at most
```math
                        L\,2^{4R} 2^p q^{p-D}.                    \qquad (4)
```
The same proof charges an arbitrary multiplier by its own matrix rank on the section, taking a uniform bound per term. That stronger version presupposes this particular split.

## Sparse roots and the projection diagonal

Write $`e=\lfloor D/2\rfloor`$. At each section consider the list of at most $`2^{an}`$ right masks in all the roots. Their coefficients may depend arbitrarily on $A$ and the section. For each symmetric difference $H$ of two masks in the list, let $`H_i\subseteq [q]`$ be its entries in group $i$. Call a choice $A$ good if, for every such difference in every section,
```math
           |\{i:1\le |H_i|\le 2,\ A_i\in H_i\}|\le e .
```
For fixed $H$ the failure probability at independent uniform indices is at most $`2^p(2/q)^e`$ by a union over groups of trials. Since $`D/p`$ is bounded below, first take $q$ sufficiently large, then $a$ sufficiently small given the resulting ratio $`p/n`$. Even with $`2^{4R+2an}`$ tests the bad fraction is below a half for all large $n$. Greedily retain a set $`\mathcal C`$ of good indices of pairwise Hamming distance above $e$. One choice excludes at most $`2^p q^e`$ indices, so
```math
                     |\mathcal C|\ge q^{p-e}/2^{p+1}.             \qquad (5)
```

Restrict rows and projected columns to $`\mathcal C`$. Each projected square has the following properties.

**Off the diagonal it vanishes.** For a cross term of two masks the entry at $`A,A'`$ is an average against
```math
                2^p\mu(B_A)\,\psi_A(B)\psi_{A'}(B)\,\chi_H(B) .
```
Here $`B_A`$ is the vector of selected bits. Unless for every $i$ we have
```math
             H_i\setminus\{A_i\}=\{A'_i\}\setminus\{A_i\},
```
one unselected bit flips the sign and preserves the density. If the equalities hold then every position where the indices differ counts toward the good-index bound for $`A'`$. This contradicts their distance.

**On the diagonal it is nonnegative.** The two selected characters cancel. Average first over the independent uniform unselected bits. Group all root masks by their common restriction to these bits. The result is a sum of squares in the selected bits, one per group, since distinct groups are orthogonal. Inside each group multiply the root by the selected character of one representative. This preserves its square. Every remaining character is now the restriction of a difference with no unselected entries. Thus all its occupied positions are counted for $A$ and it has degree at most $e$. Averaging over the selected bits with the density $`2^p\mu`$ is nonnegative by fact 2.

These two different uses of goodness are formalized in [SparseParity.distant and agreeOff](../lean/SparseParitiesAtTheChosenEntry.lean). The first gives an unselected bit for the involution. [AddressProducts.cancel and price](../lean/CountingTheProductsAtAChangedAddress.lean) check cancellation by such an involution and the factor dimension bound for an exact projected diagonal. These are Lean 4.19 checks at trust zero with standard axioms. The construction, probability, Fourier arguments and application to this print are written proofs.

## Completing the comparison

Move the squares and the error to the left in (1). By (3) the averaged score difference is zero on the whole matrix. A constant one projects to the identity by mass one on the diagonal and cancellation on any unselected differing bit off it. Thus without error the left side projects on $`\mathcal C`$ to a diagonal with all entries at most $`-\delta`$. For the absolute comparison there is a small extra point. The pointwise upper bound on the average score cannot on its own be integrated against a signed law. The following argument supplies the necessary positivity.

For each cut, keep a base address as above and its uniform choice of section. The parity difference away from the correction is fixed at each proposed address. The common early inputs for the correction across all overlays are at most $h$ bits. At a fixed $A$ these inputs are constants or affine bits of $B$. One can use the actual readings at the base address, updating a tapped partial sum by the known change of its reserved exit. All later queried readings are functions of the proposed address. Thus the average separation is a function on at most $h$ right parities. At most polynomially many additional right masks per section are needed for every packet, including all sums within each packet and the empty mask. Include them when choosing $`\mathcal C`$, decreasing $a$ if necessary. The same off-diagonal argument applies to these characters. On the diagonal even the indicators of specific packet values have nonnegative mean. Each indicator is its own square and uses just these characters. Their means sum to one. For every possible setting the valid-address average is at most $`1/2+C_h\sqrt k/m`$ by the simultaneous estimate, also for infeasible guesses. This proves the required diagonal inequality before averaging over sections at the base address and tapes.

An error of counting norm $K$ has restricted and averaged Frobenius norm at most $K$ by injectivity per section. Multiplication by $W$ costs at most $`2^p`$. The columns of $T$ are orthogonal of length $`2^{-pq/2}`$. Hence the projected error has operator norm at most $`2^{p-pq/2}K`$. For the stated errors this is strictly less than $`\delta`$, taking $b$ small, so the restricted matrix still has full rank.

Combining (4) and (5) gives
```math
                        L\ge q^{D-e}\,2^{-2p-1-4R}.
```
This is exponential in $n$ by the same order of parameter choices, increasing the fixed $q$ at the outset if necessary. There is no cost depending on the reciprocal of $`\delta`$ in the exact comparison.

## Signed check and limitation

The [first check](../experiments/checking_a_rank_certificate_against_the_two_printed_words.py) uses a reduced layout. It takes the four ternary XOR scopes $`012,013,024,034`$, with targets $`1,0,0,0`$. Each index occurs evenly. It uses two choices per group, five groups, and one private filler per raw row with measurements separated by side. These are deliberately chosen coefficients for the small check. The signed law has density one plus the four oriented equation characters. This gives uniform pair marginals and the correct triple equations. No asymptotic degree conclusion uses this small law.

* The old part has $`132`$ bits, $`387`$ clauses and true address $`24`$. The full print has $`1\,462\,556`$ bits and $`6\,021\,190`$ clauses. Both actual words pass. The check tests all $`32\times1024`$ left and right choices at all $`32`$ proposed addresses by bitsets. Only the $`32`$ predicted cross violations remain, independently of address.
* At address zero the multiplier takes $2$ plus the physical bit at **every** position of both words and multiplies them all. Modulo $`101`$ it has rank one. The witness has rank $`32`$, dropping to $3$ for each violation after including this multiplier. A cut distribution using the signed partial aggregate $`1037041`$ scores $`17/32`$ at the actual pair against $`1/2`$ at valid substitution. Its mean difference on the trial addresses is zero. In an initial score check the unused zeroth entry of the signing list reached the loop test. The signed program starts at the first physical name.
* For projection of a linear root squared, using entries of different groups gave only diagonal values. Putting both alternatives of the same group in the root also gives adjacent off-diagonal entries. The [second check](../experiments/testing_a_wrong_diagonal_in_the_signed_address_square.py) shows why good indices are needed even on the diagonal. Use a root equal to two minus the sum of the four oriented equation characters on the first entries. With the factor $`1/1024`$ of the projection omitted, its square projects to $`-8192`$ at row zero. Six indices pass the overlap test at $`e=1`$. Taking the five with exactly one zero gives minimum distance two. All five diagonal values become $`8192`$, and every pair of root characters gives the predicted Gram matrix there. The first draft counted five good indices by overlooking the all-ones choice. The check now separates the two selections.

Both Python files and the two Lean files passed from a clean archive. The signed control is deliberately easy for someone with the generator. In general in this family set the old mode and free entries to zero, evaluate, lift both physical words and verify them. A differing coordinate then separates with probability one. No theorem here forces a successful algorithm to produce (1), and there is no proof of either class conclusion.
