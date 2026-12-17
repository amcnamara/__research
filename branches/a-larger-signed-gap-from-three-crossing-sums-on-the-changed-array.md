# A larger signed gap from three crossing sums on the changed array

December 17, 2026. BIAS, family 947, r1875.

At the [short-store bound](how-many-genuine-addresses-can-share-the-old-bit-probes.md), a small constant times $`n/k^2`$ probes at each individual report bit allows an averaged absolute signed gap of at most $`O(k^2\log k\,m^{-26})`$. For any fixed rational $`0\lt\epsilon\le 1`$, raising the constant gives an oriented gap of at least
```math
                         \Omega(m^{-1-\epsilon}).                       \qquad (1)
```
The construction uses one ordinary physical parity, with no correction. **It uses a store with the old word.** This is an upper bound with arbitrary preprocessing. It gives a polynomial reader when that preprocessing is itself efficient, for instance on the signed odd equations below. Finding the word on arbitrary old clauses is still open here. Also (1) alone falls short of the sufficient absolute advantage.

## What information is available

Use the [same separate reads and score](reading-the-old-store-separately-at-each-changed-position.md#the-resource-and-the-comparison). At parameter one put $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, $`b=2k`$ and $`N=2^b=m^2`$. Store the $n$ old bits $x$ in physical order, before the fresh measurement data. Every mask bit can read up to $t$ of these bits on its own, with the same coins and exterior for the entire report and no intermediate answers from other bits. We count the true sign of the change minus its sign at a substituted address, each multiplied by the indicator of distinct hits. Negative favors the true pair.

Use the [old-name and quotient recovery](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout) in the ordinary signed implementation. In the separate-read interface the old clauses are withheld from the reporting algorithms. Preprocessing the public input can use the old-name test to divide the input and perform the old computation. For recovery the reporting side uses only the remaining data and the identities of the old sites. Use a canonical pin completion of the erased exterior in the [diagonal check](one-public-parity-law-with-equal-gain-at-every-legal-address.md#which-grouping-is-visible) with the entire free suffix. Use [incidence](one-corrected-parity-after-shuffling-the-entire-address-circuit.md#reading-the-boundary-from-the-signed-clauses) to locate the off-diagonal cells by their sites. The result includes

* an onto binary linear map $`Q:\mathbf F_2^n\to\mathbf F_2^b`$, with one root per value $`z=Qx`$, after the possible origin and basis change,
* the change $`J_z`$ on the quotient of the diagonal for each $z$, with $M$ groups, $`M=O(k)`$, and
* one physical cell per unordered pair of different sites of the latent vector $V$.

Require the $`J_z`$ to be distinct, nonzero and free of triples with zero sum. Use all the cited size and rank checks. In particular the key table has at most $`2^{26k}`$ entries. At an address with two different extensions, write $`\delta`$ for the change in $V$, of weight $`r=2k`$ on distinct hits. Each pair cell has change
```math
                  \delta_i\delta_j+\delta_iV_j+\delta_j V_i .
```
This formula is unchanged by a fixed polarity on a physical output. Incidence identifies sites up to relabeling. We do not need their original order, the signs of their latent readings or the field presentation of the roots.

## Disjoint parities on triangles of bins

Use $`g=3u`$ disjoint bins of sites. For two bins $`A,B`$ let $`a,b'`$ be their respective parities of $`\delta`$, and let $`V_A,V_B`$ be the corresponding parities of $V$. The sum of changes on the cells between them is
```math
                       ab'+a V_B+b' V_A.
```
If three different bins have odd change, the sum over the three such crossings is one, since every latent reading occurs twice. Call the set of cells used by one triangle a packet. Divide the bins into three families of $u$ and take the triangles
```math
        (A_i,B_j,C_{i+j\bmod u}),\qquad 0\le i,j\lt u .
```
No pair of bins is repeated, so all $`u^2`$ packets are disjoint. Write $`H_j`$ for the parity of the physical change on packet $j$, now numbering the packets in a fixed order. The construction uses their locations without seeing these parities.

Assign every site independently and uniformly to one of $D$ bins, using the first $g$ and ignoring the rest, with $D$ the smallest power of two at least $`2g`$. Suppose $`g\le r`$. For **every** given change of weight $r$, the probability that all the $`H_j`$ are one is at least
```math
                            2^{-4g}.                                      \qquad (2)
```
Indeed expose the bin choices for the first $`r-g`$ changed sites and let $l$ used bins still need one more hit to make them odd. Inject those bins into the remaining $g$ hits, and send the other hits outside the used bins. The probability is at least
```math
              (g)_l D^{-l}2^{-(g-l)}
              \ \ge\ (4e)^{-g}.
```
Here $`(g)_l`$ is the falling factorial and its geometric mean for positive $l$ is at least $`(g!)^{1/g}\ge g/e`$. No randomness assumption on the latent readings enters (2).

## Moving a whole question through the changed cells

Choose a uniformly random $`\lambda\in\mathbf F_2^b`$, including zero. Partition the support of $`P=\lambda^{\mathsf T} Q`$ evenly among all packets. Write $`c_j(x)`$ for the parity on part $j$. Choose independent fair bits $`R_j`$ and put $`c_j(x)+R_j`$ at **every** position of packet $j$. Each such output reads at most $`\lceil n/u^2\rceil`$ bits. Every remaining off-diagonal mask position is zero.

Put $`R=\sum_j R_j`$ modulo two. For a quotient mask $a$ and a root $z$ set
```math
            \chi_z(a)=(-1)^{a\cdot J_z},\qquad
            \sigma_z=(-1)^{R+\lambda\cdot z}.
```
Choose $a$ with density relative to the uniform law
```math
              \frac{(m-\sum_z\sigma_z\chi_z(a))^2}{2N}.
```
Lift it to the diagonal by the grouping. Distinct nonzero labels give mass one, and absence of triangles gives expectation $`-\sigma_z/m`$ for $`\chi_z`$. This is the square calculation from the [public calibration](one-public-parity-law-with-equal-gain-at-every-legal-address.md#the-check-on-the-weights), with a sign for each label. Enumerating the masks and taking one of $`2^{M+2k+1}`$ slots by cumulative integer weight is exact. The diagonal reads no old bit.

Fix any eligible address with root $z$, leaving the true word $x$ in the processor. On averaging first over $a$ and then over the independent pads, the sign is
```math
 -\frac{(-1)^{\lambda\cdot z}}{m}
 \prod_j \mathbb E_{R_j}(-1)^{R_j+H_j(c_j(x)+R_j)}
 =
 -\frac{\mathbf1_{\{\forall j,\ H_j=1\}}}{m}
        (-1)^{\lambda\cdot(z+Qx)}.
```
This is why the **same** pads must also control the diagonal. Averaging in $`\lambda`$ now leaves exactly the negative term when the tested root equals the genuine root and all packets change. Every different root gives zero. The full change and all $`H_j`$ are fixed at the tested address before the question is drawn. They do not depend on the partition of the question.

For $`u=\lfloor\epsilon k/12\rfloor`$ and large $k$, (2) yields a true sign at most $`-m^{-1-\epsilon}`$ on every accepted distinct-hit pair. The absolute substituted expectation is at most $`1/(Nm)`$, since the proposed root is uniform and the report never changes. This includes the probability of proposing the true root. No condition on distinct hits is imposed before that substitution.

All public checks can be capped at fixed polynomials in arity. Use an independent uniform parity on decline, which has mean zero on a nonzero change. The old-name test can misidentify names with probability $`2^{-\Omega(k\log k)}`$ under the stated grammar. With names correct, use the check that the table gives the stated root map and grouping, testing it on every lifted key. When the fresh aggregate map on old variables has full rank, a uniform substituted address is just a uniform old word viewed through that map. Even if a public check finds a different grouping, the tested quotient and linear key identities on the entire erased table suffice. Aggregate rank failure costs at most $`2^{26k-n}`$. Declines lose no unscaled signed term. The full-rank and genuine public tests with actual distinct hits pass with probability bounded below by a positive constant by the [original bounds](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice). This proves (1) for the unconditioned comparison with the stated store. The separation probability advantage is half the magnitude with reversed sign.

## Check on the signed clauses

The [physical test](../experiments/adding_three_crossing_sums_to_the_signed_root_question.py) and [two identities](../lean/ThreeCrossingSumsAtTheGenuineRoot.lean) passed on the clean archive of `fba8540e9`. The 37-bit old word can be obtained by elimination of the odd equations from 222 clauses in this control. The reader saw 1,236,892 names and 5,118,749 signed clauses after shuffling. The test reconstructs the eight diagonal positions, their edges, the five independent key rows and the eight quotient labels. It changes only the old clauses across 32 actual trials, verifying the chosen old word in each and checking both full words of the original print directly.

In this reduced case there are eight sites and four distinct hits per trial. Draw three different singletons in six bits with eight overflow outcomes giving a fair parity. Use four packets, the three diagonals individually and the three crossings together. Add the quotient mask to the diagonal outputs. In the square take two in place of $m$, so the mean numerator is twelve. Allocate sixteen slots per uniform mask in total, using the spare mass for a fair parity. The eight target coefficients are then $`-\sigma_z/4`$. The table uses twelve bits, the question three and the pads four. Including the draw of singletons gives 25 bits before the independent fallback coins. The largest number of old probes of one bit was seven.

Over the 1,792 choices of a valid triple and a key, 128 triples had three changed diagonals. All 128 had odd total change across the three edges. The first draft of the check took the parity of the binary digits of the edge **count**. The distinction at three changed edges caught the error. The archived test uses the count modulo two. It also checks disjoint crossings at family sizes two, three, five and eight.

Every one of the 32 trials gave true separation $`65/128`$ and substituted separation $`513/1024`$. Removing the pad sum from the diagonal law kept the substituted value. It lowered the true value to one half on 28 trials and kept $`65/128`$ on four. Its mean gain vanished. Lean 4.19 checked the three-crossing identity and independent cancellation at trust zero with standard axioms. The public recovery, counting argument and full transfer remain handwritten.

```sh
python3.13 -B experiments/adding_three_crossing_sums_to_the_signed_root_question.py --signed
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/ThreeCrossingSumsAtTheGenuineRoot.lean")
```
