# Reading the two recursive SAT restrictions from binary Reed–Solomon permissions

The affine SAT reduction at 6f467e95 preserves positive input polarity, its terminal condition and the count of names after occurrence splitting. The full input has $`L=8\binom N3`$ coordinates, including permissions for unused clauses. For every fixed polynomial size bound $N^D$, the published binary matroid estimate gives the following lower on the number of shared **internal** NOT gates, allowing a free output inversion. With $`R=\log_2 N,\ \lambda=\log_2 R,\ \mu=\log_2\lambda`$, it is
```math
        R-3\lambda-9\mu+3\log_2\mu-O_D(1).
```
This gives an explicit secondary loss in the earlier $`R-(3+\varepsilon)\lambda`$ bound. The promise consists of proper ternary parity packets with at most three packets per name, and any two distinct packet scopes meet in at most one name. Gaussian elimination decides the promise and returns a full witness at unrestricted inversion cost. [Original proof and compiler](near-logarithmic-negations-for-proper-affine-sat-decision.md)

## The positive cube and the terminal

The published starting matrix is binary. It has $`d=\ell k`$ rows and $`s=\ell m`$ columns, where $`m=\lceil k^{3/2}\log^2 k\rceil`$ and $`\ell=\lceil\log_2m\rceil`$. The generator is obtained by evaluating over $`\mathbb F_{2^\ell}`$ and expanding each field coordinate into $`\ell`$ binary coordinates. Selecting columns is an operation on these *individual bits*. The monotone size lower is for full row rank of the selected binary submatrix. [Cavalar, Fabris, Mukhopadhyay, Srinivasan and Yehudayoff, Corollary 4.15 and Theorem 4.16](https://arxiv.org/html/2512.19515v1#S4.Thmtheorem16)

Let the positive source bits be the $s$ column absences $`a_j`$ and $d$ selector absences $`b_i`$. In the leaf, $h=1$ is feasible exactly when there exists $`v\in\mathbb F_2^d`$ with $`L_j(v)=0`$ for $`a_j=0`$ and $`v_i=1`$ for $`b_i=0`$. These are simultaneous requirements, while full-rank duality uses $d$ separate restrictions fixing all but one selector absence to one. Their OR is one exactly when some nonzero vector survives the selected columns. De Morgan dualizing the resulting monotone circuit, including its constants, gives the presence-based full-rank circuit. This changes the *description of the whole circuit*. The emitted SAT permissions use only constants and copies of positive absence bits.

For a concrete leaf take $`k=2,\ell=2,m=3`$ and the evaluations $`0,1,\alpha`$ with $`\alpha^2=\alpha+1`$. In the bit order $`a_0,a_1,b_0,b_1`$ of the coefficients of $a+bz$, the six binary column forms have masks $1,2,5,10,9,14$. Absence masks 0 and 9 both keep at least one bit from each evaluation point, yet their binary kernels are $`\{0\}`$ and $`\{0,13\}`$. Single-selector answers on the latter are $1,0,1,1$, while requiring all four coefficient bits simultaneously fails. On the full ten-bit leaf cube, the masks 35 and $1023-35$ both pass. Complementing the input and reversing the output would therefore change the specified decision.

Pack $a$ in the six low bits and $b$ above it. At 496 only the final coefficient is required to be one and the selected forms span all four rows. At 504 the same coefficient is required, and its unit vector now survives. Only absence bit 3 changed. After occurrence splitting the two dense files have 542 names and 211,119,840 byte-valued permissions each. Zero-based coordinates 57,118,752, 57,118,755, 57,118,757 and 57,118,758 all change from zero to one. An ordinary clause solver on the four *individual* edits finds that only releasing 57,118,755 alone changes the decision. A legal source-bit change releases all four. The two byte-stream SHA-256 digests begin d182bef666defec5 and b7854c0d4f98af6e.

## Two successive restrictions on the final print

Before the final pin every packet is homogeneous. Thus every terminal always admits zero. It admits one precisely on the corresponding increasing subproblem. The join $x+y+z=0$ with $x$ retained gives the output $`A\land(B\lor C)`$. Sources in the three branches are disjoint and their common pads are forced zero. On the probe $`X=\mathbf1,\ Y=\mathbf0`$ the desired answer is the fresh leaf $H(Z)$. The bottom and top of every branch give false and true. [Kardeş, Section 2, including the first-internal-NOT restriction](https://arxiv.org/html/2612.00464v1#S2)

For a first internal inverter in a circuit smaller than the monotone leaf threshold, its entering positive wire omits $H$ on some probe. If $H=1$ and the wire is zero, lower $X$, fixing $Y,Z$. If $H=0$ and the wire is one, raise $Y$, fixing $X,Z$. In each case the inverter becomes constant at every consumer and the selected child survives. Induction reuses the same cost bound. At depth zero a purely monotone circuit with terminal output inversion would be antitone, incompatible with the two proven corners. The free output inversion is terminal and has no intermediate consumers.

The independent check composes both choices at two successive joins in all four orders. The probes use the actual leaf masks 496 and 504. A sample first AND on one received $X$ selector and fresh bit 0 is forced low in the downward restriction. A sample first OR on one $Y$ selector and fresh bit 4 is forced high in the upward restriction. The actual decision and both sampled gates are checked at the probe, then the selected child is varied. These finite gates illustrate the two cases. The monotone size theorem supplies the mismatching probe for an arbitrary small candidate.

The independent reader receives the declared $N$ and zero positions of the length-$`L`$ ordinary permission array. Reversed colex unranking recovers each signed clause. Its four forbidden corners determine its parity. Low-pivot elimination either returns a named word, checked against every active signed row, or a list of received parity equations whose sum is $0=1$. Nothing in the reader requires leaf labels. At depth two the 24 checked restrictions give sixteen contradictions and eight satisfying words, over 212,432 signed clauses. The contradiction sums use 644 through 1,024 distinct received packets. Removing just the four root pin clauses admits zero in every case. Requiring the surviving original terminal copy to be one reproduces all 24 decisions. The depth-two input is represented exactly by its sparse zero positions.

## Counting every copy and the original input size

Let $G$ be the number of ternary XOR gates per leaf, including the $s$ fresh named output copies. At depth $j$ write $`c=2^{j+1}-1`$ for the leaf count and $h=2^j-1$ for the join count. Before the occurrence split the numbers of possible equations and used names are
```math
       E=5+c(G+s+d)+h,\qquad v=4+c(G+d+1).
```
Four pad equations and the sole final pin account for the five. Original coefficients have a selector even if reused by the evaluation program. Every gate and terminal has a named occurrence, including on optional packets.

There are three fresh copies for each possible equation, whether required or absent in a particular instance. Consecutive occurrences need $3E-v$ equality links. Each link adds one port, seven internal names, one equality equation and five graph-vertex equations. Summing those five equations forces the port to zero. All-zero internal edges realize the forced port. Each solution therefore contracts or expands consistently. Copy names occur in at most three packets and the private graph shares at most one name between any two of its equations. The resulting counts are
```math
 N_0=27E-8v,\qquad E_0=19E-6v.
```
If padded to $`N\ge N_0`$, exactly $4c(s+d)$ coordinates copy a source bit, each source bit appearing four times. Exactly $`4[E_0-c(s+d)]`$ coordinates are fixed zero. The other $`8\binom N3-4E_0`$ are fixed one.

The four-element-field implementation has $G=11$. At depth two it gives $`c=7,h=3,E=155,v=116,N_0=3257,E_0=2249`$. Thus 280 coordinates copy source bits and 8,716 are fixed zero in a 46,024,797,280-coordinate projection. The checker also prices levels zero through four, checks every intersecting pair and every occurrence degree, and reads eight complete byte-valued permission arrays from the smaller two-element field. [Literal audit, dense digests and certificates](../experiments/check_binary_rank_selectors_on_both_affine_sat_restrictions.py)

## The explicit secondary loss

The proof of Theorem 4.16 sets $`w=\sqrt{d^*(\mathcal C)-1}/(b\log s)`$ for a constant $b$, with $`d^*(\mathcal C)\ge k`$. Its final estimate gives a monotone size at least $`(c_0\log m)^{w/2}`$ for sufficiently large $k$, with fixed $`c_0>0`$. Since $`\log m,\log s=\Theta(\log k)`$, the binary full-rank lower therefore has base-two logarithm at least $`c_1\sqrt{k}\,\log\log k/\log k`$. The $d$ single-selector restrictions and their OR cost only $d$ copies of a candidate and $d-1$ extra gates. Their effect on this logarithm is $`O(\log k)`$. [Last estimate in Theorem 4.16](https://arxiv.org/html/2512.19515v1#S4.Thmtheorem16)

The binary straight-line evaluation uses $`G=O(s\log^3s)=O(k^{3/2}\log^6 k)`$, including fresh outputs. Indeed the two remainder computations at each field split use linear operations with fixed field constants, and a fixed $`\ell`$-bit field multiplier is a binary linear map of quadratic gate size. The preceding exact formula charges each of its names and occurrences. [Bit-level evaluation budget](the-first-degree-three-rank-test-on-proper-sat-permissions.md#the-size-of-the-explicit-generator)

Choose $`k=\lceil A(R\lambda/\mu)^2\rceil`$ with $A$ sufficiently large for the asserted fixed size exponent. Then the logarithm of the leaf lower exceeds $D R$, and exceeds $3D R+O(1)$ if the size bound is given as $L^D$. The cost per leaf after splitting is at most $`O_A(R^3\lambda^9/\mu^3)`$ names. Taking the largest depth fitting that upper budget and padding by unused names gives the stated count of internal NOTs, including the integer rounding. The leading term in original input length is $`\tfrac13\log_2 L`$. Neither this sharper subleading loss nor the original asymptotic lower follows from the miniature. Both use the stated full-rank theorem for its growing binary codes.

Applying the fixed-permission lift to every signed row before either terminal restriction carries this bound to SAT on any fixed individual-clause incidence girth. The growing-girth bounds charge every clone in the final number of names. [High-girth permission transfer](one-positive-projection-to-sat-with-large-individual-clause-girth.md)
