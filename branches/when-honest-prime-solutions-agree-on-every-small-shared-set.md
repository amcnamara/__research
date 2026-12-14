# When honest prime solutions agree on every small shared set

**Two exact distributions on complete solutions can agree on every small shared set even when there is no joint solution.** This happens on the [fixed SAT transfer](one-fixed-pair-of-demand-matrices-for-all-formulas-of-a-size.md) with either impossible trial bit. Agreement includes the physical token assignments. It persists under further shared pins, and a separate pair of signed integral weights of total one can pass a narrower test.

In the 110-group example the largest possible width of agreement for arbitrary probability laws is exactly two whole groups. One extra group would force a genuine solution. For the particular laws constructed here, even three individual site bits expose the difference. In the growing construction the width of guaranteed agreement grows linearly with the number of groups.

## The information exchanged

Fix a trial in two consistent affine systems on the same $N$ coordinates, over $`\mathbb F_3`$ and $`\mathbb F_5`$. Let $d$ be the smaller minimum nonzero check support in the two **full** row spaces. Treat a zero row space as having distance $`N+1`$. At each coordinate the shared value $w$ is one of the integers one through fourteen. It represents $`(u,v)=(w\bmod3,w\bmod5)`$. The only impossible residue pair is $`(0,0)`$. In the signed implementation $w$ is the positive count minus 59 in a group of 133 sites. The group includes **both** banks, their leaves and every prefix bit.

At prime $q$ retain its entire packet system, the fixed header and **all** the common groups with their token clauses. Call this one arm. Its solutions are complete assignments for these clauses, including the relevant links and all private packet names. Keep unchanged global indices when the other prime is omitted. Conditional on a fixed marker the added control gates in the balanced or single-sign versions also have fixed values. The arms share no free variables outside the groups.

Use the [placement theorem](choosing-a-protected-marker-in-two-affine-demand-kernels.md#actual-clauses-and-the-two-separate-field-trials). Every admissible sequence of group contents solving one prime has a filling in that arm. The count bounds give at least sixty sites of either kind. Prefix variables can be set from any legal placement of the tokens. The signed checks let us choose the links in sequence, with the total equation paying for the last packet. Conversely satisfying the arm enforces all its checks. Consequently the existence of a shared group tuple in both projections is equivalent to joint feasibility.

We allow exact global solution sets at each arm and compare the restrictions of measures on them. The constraints are equality of all marginal tables on at most $t$ common groups. The probabilities at an arm must be nonnegative and sum to one. The optional integral test also asks for signed integer weights on complete solutions of each arm, of total one and agreeing across the arms on the given views. Their supports must be contained in the positive supports. This last refinement is in the spirit of [Brakensiek, Guruswami, Wrochna and Živný on the combined LP and affine test](https://www.cs.ox.ac.uk/standa.zivny/publications/bgwz20sicomp-preprint.pdf#page=6). Our tables refer to complete arm solutions and all the specified shared views.

The [prime-thirteen test](one-false-pin-for-local-real-and-dynamic-field-tests.md) addresses low-degree computation and communication on a different source. Here the two arms have genuine solutions individually. Our result gives feasibility of the agreement constraints. It does not rule out algorithms inspecting the descriptions of both systems, passing a dense equation between them, comparing private names, or learning new global constraints by case splits.

## Honest probability laws

Use the following array, divided by 120.

```math
 J=\frac1{120}
 \begin{pmatrix}
 0&10&10&10&10\\[0pt]
 12&7&7&7&7\\[0pt]
 12&7&7&7&7
 \end{pmatrix}.
```

Its marginals are uniform over three and five symbols. It gives positive probability to every admissible shared value.

In arm three, sample a uniform ternary word satisfying the whole affine system. Independently at each position sample the other symbol using the row conditional of $J$. In arm five reverse the roles and use the column conditional. In either construction, choose the site and token placement with the same local law given $w$, independently between groups. Give every legal placement positive probability. Complete the selected arm. Every solution can receive positive weight by using a full-support conditional on its private fillings. For existence this can be uniform on a finite nonempty set. One deterministic filling per supported placement also suffices when only that support is desired.

On any set of fewer than $d$ coordinates the affine word is uniform. Indeed failure of surjectivity gives a nonzero linear functional on those coordinates annihilating the homogeneous space, a check too short. Each fiber has the same size by translation. Thus on any such set both complete distributions induce the same product of $J$ and the local lifting laws. This is the ordinary dual-distance orthogonal-array property, proved here for the affine inputs.

Fix any supported shared pin event involving $r$ groups. It may specify the entire contents or just some token bits. This event has the same positive probability on both sides provided $`r\lt d`$. Conditioning gives identical answers to every further view whenever

```math
                              r+t\lt d .
```

For nested pins charge their union. Deterministic adaptive transcripts with this bound have equal probabilities by applying the same result to each path. This assertion concerns shared observations only. It does not identify the conditional law of the private variables across the primes.

On the [certified construction](certifying-linear-check-support-at-both-demand-primes.md#why-all-nonzero-checks-are-long) every draw has $`d\gt N/262144`$. Both affine systems admit either trial separately. Use a formula forcing one bit and a good draw of the fixed transfer. At the wrong trial there is no joint word. Hence agreement on the stated views is insufficient even if one grants unrestricted work for **each arm's** construction. Flipping the forced source bit gives the other wrong sign with the same coefficient pair. This is a statement about the width of the interface measured in groups, independent of the polynomial enlargement of the base print.

## Integral agreement by reproducing a local point

A stronger test asks for matching signed integer marginals as well. For this part assume

```math
                             r+2t\lt d.
```

Choose one full admissible group value and placement for every group touched by the supported pins, consistent with the pins. On both sides restrict to these same fixed contents. On the other groups each conditional affine space at prime $q$ is uniform through $`2t`$ positions, by applying the previous proof before conditioning.

First fix an **arbitrary** target tuple of complete group placements on the other groups. Write $`a_i`$ for its residue at prime $q$. The tuple need not satisfy the $q$ equations. For each word $y$ of the conditional affine space put integer weight

```math
       K(y)=\sum_{\lvert S\rvert\le t}
                \prod_{i\in S}\big(q\,\mathbf 1[y_i=a_i]-1\big),
```

where $S$ uses only the unfixed groups. For each coordinate take exactly its target contents when the symbol matches, and any admissible local contents determined by that symbol otherwise. The affine word and those contents always lift at this prime. Choose one honest completion.

For a set $B$ of at most $t$ positions and prescribed symbols there, compute the uniform sum of $K$ over the corresponding fiber. Terms using any index outside $B$ vanish after summation. The extra centered factor is independent of the other factors and the fiber event because $`\lvert B\cup S\rvert\le2t`$. The remaining terms range over every subset of $B$, summing to

```math
                        \prod_{i\in B}q\,\mathbf 1[y_i=a_i].
```

Multiply by the fiber size $`H_q/q^{\lvert B\rvert}`$, where $`H_q`$ is the size of this conditional affine space. The projected signed weight is therefore $`H_q`$ on the target and zero everywhere else. The same holds on complete group contents because the lifting rule on each group depends only on the local symbol. Taking the empty view gives total $`H_q`$.

Choose **one target per arm** that is an actual shared tuple of one of its honest solutions. Let these be $`A_3,A_5`$. A common signed marginal system of total $`H_3`$ is obtained by using the ternary interpolant aimed at $`A_5`$, and $`H_3`$ copies of its honest quinary witness on the other side. Reverse roles for total $`H_5`$. The two totals are powers of different primes, including possible exponent zero. A Bézout combination gives total one and preserves equality on **every** requested view. Use positive laws with full support for the real test, so all used integral witnesses belong to their supports. This argument supplies feasible signed weights without enumerating a polynomial-size list of all global solutions.

There is also no need for exponentially many **bits per weight**. The absolute value of an interpolant term is at most $`(q-1)^{\lvert S\rvert}`$. Summing the bound over all subsets gives $`q^N`$. The totals and Bézout coefficients have polynomial bit length. The number of global assignments or even marginal constraints can still be exponential.

## Where the probability agreement must end

Take a spanning list of checks of **one** prime with prescribed right sides. Suppose any two probability laws on complete honest assignments agree on the whole groups touched by each of those checks. The law of the other arm then satisfies every such check almost surely. There are finitely many checks. A word from its support therefore gives group contents satisfying both systems, hence a joint assignment after completion. A spanning list suffices even if its equations were obtained by row operations. This argument uses positivity.

One can weaken each whole-group observation to all tests on at most thirteen site bits per group, retaining the same implication. A function of an admissible count is a polynomial in that count of degree at most thirteen by interpolation at fourteen integers. Expand each count as the sum of the signed Boolean sites and reduce powers. Tensoring over the groups gives every required count marginal.

For the particular positive laws above there is an even narrower exposing test. Assume a nonzero check exists. At the prime attaining $d$, take a check of support $B$ of size $d$. In the other arm, conditional on its own residue word, the opposite residue at any one position has at least two choices. Its conditional choices are independent across positions. Thus it can violate this check with positive probability. The two distributions of shared counts on $B$ differ.

In each group with count $T$ use a mixture of two placements, with equal weights. The first placement makes the first $T$ sites positive. The second uses a uniformly chosen subset of size $T$. Sample legal bank placements with full support. If $`P_j(T)`$ is the conditional probability that the signed site at position $j$ is positive, then

```math
   266 P_j(T)=133\,\mathbf 1[j\le T]+T,\qquad
   2(P_j(T)-P_{j+1}(T))=\mathbf 1[j=T].
```

Use $`60\le j\le73`$. For any count vector on $B$ its probability is therefore a linear combination of probabilities of events testing only one site per group, by conditional independence of the placements. Some such event must distinguish the arms. Together with the product law this gives first disagreement exactly at $d$ individual sites for these laws. This last exact threshold does not quantify over other choices of positive weights.

## Finite checks

```sh
python3 -B experiments/coupled_marginals_on_complete_ternary_and_quinary_checks.py
python3 -B experiments/check_the_same_token_bits_on_two_complete_prime_arms.py
lean --trust=0 -DwarningAsError=true lean/PrimeMarginalTransfer.lean
```

The [exact tables](../experiments/coupled_marginals_on_complete_ternary_and_quinary_checks.py) at `e20864504` start with a 364-position construction. The ternary columns are all projective points of vector dimension six. The quinary columns are 364 distinct projective points of vector dimension five selected by the stored seed. The 729 and 3,125 homogeneous words have at least eight common zeros for every pair.

The smaller test uses the 110 columns in the [original signed placement controls](../experiments/check_both_alignments_on_dense_signed_placements.py). The 243 and 625 homogeneous words have minimum overlap one. Both codes have distinct projective columns. The enumerated 3,627 and 5,586 projective weight-three checks span the full dual dimensions 105 and 106 respectively. The checks have been rebased so the all-ones vector has syndrome one in the first row and zero elsewhere. The [affine printer](../experiments/one_common_pair_of_checks_for_all_affine_marker_queries.py) uses neutral first offset $`-5`$ and its live trial adds $`5+\beta`$. Thus the cosets are the homogeneous spaces translated by the constant marker. Zero is impossible jointly. One admits the common all-ones assignment. On the zero trial the upper bound by spanning checks and the construction give an **exact two-group maximum for arbitrary probability laws**.

After fixing group zero to value one, at either mark there are 81 ternary and 125 quinary words, dividing equally over every other residue in counts of 27 and 25. In group order $`(0,1,38)`$ the ternary coefficients $`(1,2,-1)`$ give a check. The quinary projection has all 125 triples. The positive laws give the following unequal probabilities for the event that the three indicated signed literals are all true. The table gives the difference, ternary minus quinary, with denominator $`1125(120\cdot266)^3`$.

| Marker | One-based positions in their respective groups | Signed literal names | Numerator |
| ---: | --- | --- | ---: |
| 0 | 61, 69, 69 | 4094, −11175, −2353 | 2,244,085,176,375 |
| 1 | 69, 65, 65 | −1868, −7332, −8873 | −2,334,510,964,125 |

On trial zero the signed test uses shared values six and ten, with common singleton weights $`-147500`$ and 147501 at every position. Indeed $`607\cdot243-236\cdot625=1`$. The signed lifts use the deterministic prefix placements on these values. The test also reproduces one prescribed target in a five-position sum check through two-coordinate projections at each prime. A pin plus a singleton query at distance three is outside the interpolation guarantee. On the homogeneous ternary triple, fixing its first symbol to one forces the second to be one exactly when the third is zero. No signed extension of a simultaneous all-ones point exists. The attempted first-degree interpolation gives 54 instead of 81 for each singleton at one. This last failure concerns one particular target. It leaves alternative signed marginal systems open.

The [literal replay](../experiments/check_the_same_token_bits_on_two_complete_prime_arms.py) at `4bb602d3a` scores all 549,900 bank clauses of each of 28 local cases, covering the fourteen counts at both orientations. It then retains the original numbering across 4,107 packets. All three assignments below have exactly the same 133 signed site choices and 31,680 private bank bits at group zero. The two separate scores include the same 60,489,000 bank clauses and the common header. Unused private packet positions in the separate tests are excluded from both the bits and clause score.

| Marker | Active packets | Bits filled | Clauses passed |
| ---: | --- | ---: | ---: |
| 0 | Ternary | 5,405,466 | 70,099,040 |
| 0 | Quinary | 9,867,746 | 126,211,230 |
| 1 | Both | 11,757,746 | 135,805,230 |

[Lean 4.19](../lean/PrimeMarginalTransfer.lean) at `4bb602d3a` checks `observed`, `split`, `removeOutside`, `exactMass`, `pointFactor` and `isolate` at trust zero with at most `propext` and `Quot.sound`. The formal interpolation uses an explicit cancellation hypothesis. Dual-distance uniformity, that cancellation, the Bézout combination, the interface bounds and physical transfer use the arguments above. The 110-group and 364-group examples are finite controls without the growing distance amplification.
