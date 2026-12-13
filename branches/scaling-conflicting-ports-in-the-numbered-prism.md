# Scaling conflicting ports in the numbered prism

Family 947. [Received algorithm and restoration](../experiments/scaling_conflicting_ports_in_the_numbered_prism.py), [input comparisons](../experiments/check_scaling_conflicting_ports_in_the_numbered_prism.py) at 42b313f0, [boundary](../experiments/check_activity_cap_after_two_conflicts_at_one_prism_site.py) and [Lean inequalities](../lean/ConflictingPrismPorts.lean) at d16af78e.

The [activity-two test](exact-conditional-coins-after-reversing-prism-activities.md) failed on 53,568 minima because the largest entries of two pairs disagree at a common endpoint. The new sufficient test below gives exact conditional sampling in expected polynomial time on this example and permits a growing matching of disagreements. It uses the original numbered clauses, pins and observations. The general two-name problem remains open. The analytic estimates use exact rational conditionals. The finite tapes only check the implementation.

## What the observations determine

Use the same two shores and [private elimination](recovering-mixed-gate-weights-on-the-numbered-prism.md). Before testing any dominant entry, combine all pair factors on the same unordered endpoints in their common order. Keep the scalar and the vertex weights. A zero scalar, identically zero factor or contradiction can exclude a shore. Every other unsupported shape leads to rejection of the input. Both shores must be classified and at least one must survive.

We seek one choice of bit complements at vertices and positive row and column scalings on each pair. After scaling and dividing by the vacant entry, the desired pair has both off-diagonals positive and at most \(1/2\), with bottom-right entry no larger than either. A single zero must be at 11. Use this to force both endpoint signs. Reject disagreement among these requirements or too many zeros. At each free endpoint vote by the corners of strictly positive tables with unique largest entry, breaking ties by the larger unary then bit zero. This is a sufficient search rule. Failure of a free choice may leave a different valid orientation.

Fix the resulting frame. Write a pair as \(W=((A,B),(C,D))\) with \(A,B,C>0\) and \(D\ge0\). Divide row one by \(L\) and column one by \(R\), multiplying their two unary occupied weights by those same factors. The product mass at **every assignment** stays fixed. The exact lower bounds on the two scaling factors are
\[
 L\ge\max(2C/A,D/B),\qquad R\ge\max(2B/A,D/C).
\]
Indeed the first two comparisons involving \(L\) are \(C/L\le A/2\) and \(D/(LR)\le B/R\). The others follow by transposition. Taking equality in both minima simultaneously minimizes every compensated activity. The cross ratio \(\rho=AD/(BC)\), including zero when \(D=0\), is invariant. The normalized table has form
\[
 ((1,h),(h,\rho h^2)),\qquad h=1/\max(2,\rho).
\]
Each factor pays \(A\) into the all-vacant constant. Keep the actual unaries and every eliminated scalar too. All factors have polynomial bit length.

Require a positive vacant weight at every vertex. Admit compensated activity at most two everywhere, and up to **four** at a site incident only with \(\rho\le1\). This is optimal feasibility at the chosen frame for this particular pair cone and activity restriction because determinant signs survive positive scaling. Pinned rows and columns multiply neighboring activities by \(h\) or \(\rho h\), both at most one. No upper bound on the number of disagreeing corners is used.

## Cost of the exact query

Use the normalized recursion at 05fad4bb. At activity \(\mu\), the odds are \(\mu T\), with \(T\) the product of the successive hybrid row ratios. For each remaining neighbor having current activity \(\lambda\), its factor is
\[
 f(x)=\frac{h+\rho h^2 x}{1+h x},\qquad 0\le x\le\lambda .
\]
Here \(x\) uses the omitted incidence in the telescoping environment, with row one on earlier pairs and row zero on later pairs. In the actual recursive call the omitted endpoint is tilted by \(h\). Its normalized occupation mixes the two endpoints \(f(0),f(\lambda)\) with exactly the desired mean. This remains valid for activity zero. Use \(a_i\) for the larger endpoint, \(l_i\) for the smaller and \(w_i=a_i-l_i\). First gate the entire product with probability \(\prod_i a_i\). At each subsequent factor return a local success with probability \(l_i/a_i\), otherwise query the tilted child and use its bit or complement according to slope. Stop the product on failure. The normalized occupation is obtained by retrying failed products with probability \(\mu/(1+\mu)\), as before.

Expected direct child calls per normalized request are at most
\[
 \frac{1+\mu}{1+\mu T}\sum_i w_i\prod_{j\ne i}a_j. \tag{1}
\]
The prefactor is the exact mean number of trials. Each trial is entered independently of its own coins and early stopping only reduces requests. Distinct neighbors and the preceding table combination ensure that the child activity is at most half the site bound.

* For \(\rho\le1\), \(h=1/2\). Even at \(\lambda=4\) the range is inside \([1/6,1/2]\), so use cap \(1/2\) and width \(1/3\).
* For \(\rho>1\), both endpoints start at activity at most two. The previous endpoint bounds give cap \(3/4\) and width \(27/100\).

At a recursively queried site with original bound two, \(\mu\le1\). With \(j\) pairs of the first kind and \(k\) of the second, the sum in (1) is at most
\[
 2^{-j}(3/4)^k(50j+27k)/75.
\]
For \(j+k\ge2\) replacing each first-kind envelope by the second only increases this bound, since \(2(M+50)\le3(M+27)\) for the other factors' \(M\ge27\). Thus (1) is at most .92 by the previous mean bound, and a single factor costs at most \(2/3\).

At a site with original bound four, all \(m\) pairs are of the first kind, and after the tilt \(\mu\le2\). For \(m=1,2\) the sum is at most \(1/3\) and \(T\ge1/36\), giving at most \(18/19\). For \(m\ge3\) even dropping the denominator gives at most \(m/2^{m-1}\le3/4\). Isolates require no query. The initial call has mean direct offspring at most \(5/3\) in all cases, so the expected total including itself is at most \(1+19\cdot5/3<33\). Lean 4.19 at trust zero checks the envelope replacement, two retry bounds and the forced-cost arithmetic using propext and Quot.sound. The stochastic proof is separate.

To choose between shores, supply the [crossed product comparison](normalizing-prism-shores-without-pilot-tosses.md) with \(r_i=(5/4)\Pr(\mathrm{occupied}\mid\mathrm{earlier\ vacant})\) by thinning the normalized query. Now \(p_i=1-(4/5)r_i\ge1/5\). For a list of at most \(K\) sites use a geometric length of stop probability \(1/5\) in the log coin. Its probability becomes \(-\log(\prod_i p_i)/(4K)\). Four independent exponential successes give the product root. There are at most \(4\cdot5^{1/4}\) expected scaled calls per product root. One normalized scalar root is one, so the base race needs at most ten expected attempts. Squaring odds still costs \(O(K^2)\) expected scaled calls. Use the original all-vacant constants, restore conditional fillings, then apply the two independent global ground collision test under \(2^Nq\le1\) and the uniform naming law. This includes the positive-energy tail without taking a partition total as input.

## Single and repeated discrepancies

The old four-vertex case has pair 01 with rows \((1,1),(2,1)\). The four opposite cross pairs force the frame. The two compensations on 01 are 4 and 2. At the second endpoint a prior unary ratio \(1/2\) cancels its 2. All four resulting activities are \(4,1,1,1\). Pinning the first endpoint in the earlier algorithm leaves no primary sites and gives 38,880 and 14,688 completions. This cheaper control already suffices for this single exception. The new receiver determines the weights before pinning.

For odd \(k\ge3\) take independent vertices \(A_i\) and a clique \(B_i\), each bank of size \(k\), and all cross pairs. Use opposite pairs \(((2,1),(1,0))\) across except on the diagonal. Each diagonal uses the reversed table above. Inside the clique use aligned pairs \(((2,1),(1,1))\) except one opposite edge. All degrees are odd, \(k\) and \(2k-1\). Use the original even source chains and two private exact-one services per pair. The other old shore is excluded by the standard two selectors. Every frame is forced by a zero. Compensations give four at every \(A_i\) and two at every \(B_i\). Only nonpositive determinants touch the first bank. The clique gives unbounded width. Two triangle determinant products of opposite signs persist under vertex flips.

Even granting arbitrary primary conditioning followed by the old corner test, fixing at most \(k-3\) primary sites has an all-vacant branch with remaining minimum degree at least three. At least one diagonal survives and its first endpoint retains an opposite cross neighbor, so the corner disagreement persists. The all-vacant branch creates no forced unary, since every pair has positive entries in both vacant slices. Conditioning all \(A_i\) has \(2^k\) possible outcomes by leaving the clique vacant. This comparison concerns that exception strategy. The highly symmetric example has a separate small count formula, and the scaling proof allows arbitrary replacement of clique pairs by the two unflipped types.

Indeed for \(j\) occupied clique vertices there are \(\binom kj-\binom{k-2}{j-2}\) choices, with invalid lower indices contributing zero. The clique contributes \(2^{\binom{k-j}2}\). A matched \(A_i\) facing an occupied vertex contributes \(2^{k-j}+[j=1]\) after summing its bit. Facing a vacant vertex it contributes \(2^{k-j-1}+2[j=0]\), used only for \(j<k\). Multiply those contributions and the original source scalar. Direct enumeration agrees at 3 and 5. At \(k=3,5,7,9,13\) the logical receiver restored 160 assignments. The last case has 247 pairs and a 475-bit ground count. For the physical four-vertex double test use \(k=2\), add an opposite link in the first bank and keep the second bank's sole edge aligned.

## Certificate boundary

On the same support as the original single discrepancy, reverse a second incidence at its first endpoint and change that edge's private comparison to aligned. The other three hard zeros still force all four signs. The minimum activity at the first endpoint becomes \(4^2=16\). Exhausting all sixteen sign choices and rechecking all assignment weights gives the following two-name bins at the original floor.

| reversed incidences | equal | unequal | equal fraction |
|---:|---:|---:|---:|
| 0 | 74,304 | 7,776 | 86/95 |
| 1 | 38,880 | 14,688 | 45/62 |
| 2 | 21,600 | 32,832 | 25/63 |

The first and last fields differ by \(3043/5985\). Decreasing this gap by \(1/82080+1/54432\) for both hot allowances still leaves more than \(1/2\). Thus an identical prediction from the unsigned observations cannot achieve additive \(1/4\) on both. The activity-sixteen case has actual grounds and remains accessible by small width. It rules out this scaling certificate, leaving other decoders open.

## Full numbered comparison

On the same two P=680,808 prints as the parent use, in order, the original one-conflict case, two separate conflicts and a new two-shore control. For the latter, on the first service of the old two-shore test replace its active port at offset 3 by offset 6 and complement the required bit. The service's shared bit is still at offset 5. On the inactive shore offsets 3 and 6 are opposite constants, so the change preserves that entire sector. The active shore changes to a reversed incidence. The receiver sees only the numbered clauses, physical pinned frame, shuffled signed name pairs and registered weight.

The original three-filling contraction gives these equal and unequal counts independently on each shore.

| control | first active layout | opposite layout | ground equal probability |
|---|---:|---:|---:|
| one | 38,880 / 14,688 | 0 / 0 | 45/62 |
| two separate | 45,360 / 11,664 | 0 / 0 | 35/44 |
| two shores | 753,300 / 97,281 | 0 / 7,232,409 | 930/9,979 |

Both numbered orderings give those same column totals by additionally pinning the returned probe. For the first two tests exact symbolic expansion of the new query agrees on all sixteen primary words per test, including the forbidden ones. The original activity-two entry refuses all three unpinned inputs. On the third, choosing a fair surviving shore gives 4,650/10,501, an error greater than .349. The exact first-shore probability is 10,501/99,790. The seeded logical replay returned it 122 times in 1,024 draws with 13,595 scaled calls. Actual complete draws were checked against the received pins and parities, every base clause and the explicit registered copies.

| returned word | 388,060,560 bare clauses | 510,606,000 decorated clauses |
|---|---:|---:|
| one | 1,939,292 | 1,908,598 |
| two separate | 1,982,744 | 1,918,822 |
| two shores, first draw | 1,853,666 | 1,952,050 |
| two shores, second draw | 1,964,213 | 1,833,835 |

Five of eight draws exceed the verifier cutoff 1,914,772.5. This is a conditional sampling result on a recognized class. The small instances also have the width-based solver. The 42b313f0 signed replay reproduced both earlier local suites byte for byte. At d16af78e the boundary checker and Lean 4.19.0 with `--trust=0 -DwarningAsError=true` passed independently of the numbered scans.
