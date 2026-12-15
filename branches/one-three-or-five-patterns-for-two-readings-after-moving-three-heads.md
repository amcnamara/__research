# One, three or five patterns for two readings after moving three heads

**The same two pins change from seven attainable pairs to nine and then stay at nine.** The minimum numbers of fixed local choices whose images cover the attainable pairs are respectively three, five and one. All three graphs pass [the criterion for every single affine reading](one-affine-line-for-three-ternary-readings-after-permuting-distant-heads.md). A second placement has eight distinct endpoints and misses exactly one pair at arbitrarily large separation.

[Joint reader](../experiments/choosing_two_colours_on_permuted_short_ternary_links.py) · [Signed tests](../experiments/checking_one_three_and_five_ternary_patterns_on_the_same_links.py) · [Disjoint placements](../experiments/keeping_eight_endpoints_distinct_after_three_ternary_head_changes.py) · [Finite implications in Lean](../lean/ThreePermutedTernaryStretches.lean)

A pattern chooses equality of the two incoming readings or of the two outgoing readings at each cell. Both alternatives require conservation of the sum. With a pattern fixed, the solutions form an affine space over $`\mathbb F_3`$ if consistent. Their image on two linear measurements is a point, line or plane. Conversely, a whole affine subspace of legal words satisfies one pattern. Two proper affine hyperplanes cover at most two thirds of that space. This is why a span computation alone cannot substitute for the joint test. In particular [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233) gives a real cycle space for a fixed circuit partition.

## Three placements

Index the cells modulo $`n=18k+7`$ with $`k\ge1`$. Tail readings $`a_i,b_i`$ go respectively one and two steps forward. Give them shifts $`+1,-1`$ at arrival. For three marked positions $`s_0,s_1,s_2`$, redirect the arriving pair $`b_{s_j},a_{s_j+1}`$ from $`s_j+2`$ to $`s_{j+1}+2`$, with indices of marks taken modulo three. The alternating tour only changes the names of its three incoming visits.

Use the following triples, with stretch $j$ running from cell $`s_{j-1}+2`$ through $`s_j+1`$. Write $`m_j`$ for its length.

| Placement | Positions | Lengths modulo three | Number of pairs | Minimum patterns |
| --- | --- | --- | ---: | ---: |
| First | $`(3k-2,9k+1,15k+3)`$ | $`(2,0,2)`$ | 7 | 3 |
| Middle | $`(3k-1,9k+1,15k+4)`$ | $`(2,2,0)`$ | 9 | 5 |
| Last | $`(3k-1,9k+2,15k+4)`$ | $`(2,0,2)`$ | 9 | 1 |

The physical instance uses [two crossed reversals](three-prescribed-ternary-values-without-a-common-centre.md) at $`a_0,b_0`$, swapping both their heads and offsets. The measurements after rejoining are

```math
X=a_{9k+2}+a_0+b_0,\qquad Y=b_{-1}+a_0+b_0.
```

These are the same departures and shifts as the five-pair example of [the short cycle](one-missing-pair-despite-every-affine-ternary-reading.md). The two measured links remain far apart. The reversals share a departure. The last section removes this overlap.

Each underlying graph is simple and four-edge-connected. Inside each stretch the short path and every two-step edge along it remain. Between each two stretches are three links. To see why no cut has size two, a divided stretch already costs two since every path edge lies on a triangle. If only one is divided, the two intact stretches must agree in a cut of size two, as must both ends of the divided stretch with them. A nonconstant path with equal ends has at least two changes. If just two, the length-two edges also see a change, since an alternating path of this length has more than two. All cuts have even size. The physical crossing at a common departure preserves this graph.

## What the endpoints can do

The [stretch calculation](one-affine-line-for-three-ternary-readings-after-permuting-distant-heads.md#local-coordinates) gives constant $`t_j=a_i+b_i+b_{i-1}`$ along stretch $j$. Set $`(t_0,t_1,t_2)=(y,a,b)`$. Here $`Y=y`$. Write $`u_j=b_{s_j+1}`$. Conservation across a join says $`u_{j+1}-u_j=t_{j-1}-t_j`$. Translate all readings to set $`u_0=0`$, so

```math
(u_0,u_1,u_2)=(0,b-y,b-a).
```

A stretch of length $m$ has jumps $`d_i=B_i-B_{i-1}`$, where the long readings start at $`B_0=u_{j-1}`$ and end at $`B_m=u_j`$. Their sum is $`\Delta_j=u_j-u_{j-1}`$. With flux $t$ the internal tests are

```math
d_i=t-1\quad\text{or}\quad d_{i+1}=-t\qquad(1\le i\lt m).
```

Let $`L_j`$ prescribe $`d_m=t-1`$ and $`R_j`$ prescribe $`d_1=-t`$. Each join requires $`L_j`$ or $`R_{j-1}`$. If $t$ is not identically two on a fixed affine family, the two jump prescriptions are distinct as functions. The pattern then has a prefix of $`t-1`$ jumps, one jump set by the sum, and a suffix of $`-t`$ jumps. Indeed a right test cannot be followed by a left test at the same jump. Selecting $`L_j`$ forces all jumps to be $`t-1`$, and $`R_j`$ forces all to be $`-t`$. If $`t=2`$ identically, any isolated jumps can be changed from one, provided every selected endpoint remains one.

## Counting the patterns

In the first two placements let $`r=b_{-1}`$ and let $z$ be the final jump of stretch one. The measured short reading is at the final position, giving $`X=a+b+z-r`$. Put $`d=s_0+2`$, the distance from the measured long position to the end of stretch zero. For the first and middle placements its residues are zero and one.

Here are the necessary tests in [the Lean check](../lean/ThreePermutedTernaryStretches.lean). An equality on an affine family means the same identity at every point of that family. To test a line it is enough to give two distinct parameter values.

* Unless $`y=2`$ identically, $r$ comes from the prefix or suffix. The two forms are $`b-a+(2-d)(y-1)`$ and $`dy`$. A selected $`L_0`$ requires the first and $`\Delta_0=2(y-1)`$. A selected $`R_0`$ requires the second and $`\Delta_0=-2y`$.
* Unless $`a=2`$ identically, $z$ is $`-a`$ or $`\Delta_1-(m_1-1)(a-1)`$, according as the suffix is nonempty or empty. When $`L_1`$ is selected, $`z=a-1`$ always and $`\Delta_1=m_1(a-1)`$ unless $`a=2`$. Likewise $`R_1`$ requires $`z=-a`$ and $`\Delta_1=-m_1a`$ unless $`a=2`$.
* Always require $`L_1`$ or $`R_0`$. For the other joins, if $`b=2`$ allow both endpoints of stretch two. Otherwise require one of the pairs $`(L_0,R_1),(L_0,L_2),(R_2,R_1)`$, with $`L_2`$ testing $`\Delta_2=m_2(b-1)`$ and $`R_2`$ testing $`\Delta_2=-m_2 b`$. Both ends of this stretch cannot be selected together in this case.

Dropping restrictions at constant flux two only weakens these necessary tests. In Lean, `compatible` applies each alternative to the same two points. For a singleton use the point twice. With $`Y=1`$ on the first placement, `old` forces $`X=2`$. In the middle placement `listed` bounds the fibre at $`Y=1`$ by six tuples. On two of these in one pattern, `vertical` forces equal $X$. For a varying $Y$, `sloping` bounds $`(X(0),X(1))`$ by $`(0,2),(2,0),(2,1)`$, where the argument is $Y$. Thus every nonconstant line of a single pattern lies in the following list.

```math
Y=0,\qquad Y=2,\qquad X=-Y,\qquad X=Y-1,\qquad X=2-Y.
```

A plane would contain the forbidden line $`Y=1`$. To cover all nine outcomes, each sloping line in the display is required, since each meets $`Y=1`$ in just one point. The other two lines are required by $`(1,0)`$ and $`(2,2)`$. For this count a singleton can be enlarged to one of the listed lines through its point, even if the enlarged set is only used for the bound.

Here are matching constructions. Correcting a sum on a stretch of flux two means starting with all jumps one and changing jump three, away from both ends. Any separately freed jump below is nonadjacent to that correction.

* On both placements, for $`y=0,2`$ take $`(y,2,2)`$. At zero use all zero jumps on stretch zero. At two use the sum correction there. Both choices give $`R_0`$. Vary $z$ freely on stretch one and correct the sum. Correct stretch two, satisfying both ends. This gives the two lines of constant $Y$. On the first placement all fluxes one and all jumps zero add $`(2,1)`$. Seven outcomes need at least three patterns since a single pattern giving more than three would give nine.
* On the middle placement use $`(y,2,2)`$ again and correct both later stretches keeping both endpoints. In stretch zero take jumps $`y-1`$ except at the last, or $`-y`$ except at the first, using the exception to correct the sum. This gives $`r=y-1`$ or $`r=y`$ respectively, hence $`X=-y`$ or $`X=2-y`$. For $`X=y-1`$ use fluxes $`(y,y-1,2)`$, jumps $`-y`$ throughout stretch zero and $`y-2`$ throughout stretch one. The sums follow from $`m_0=m_1=2`$ in the field. Stretch two covers both ends.
* On the last placement the short reading is penultimate. Use $`(y,2,2)`$ and jumps $`-y`$ except at the first in stretch zero. Keep both endpoints on the other two stretches. Free the penultimate jump on stretch one and set it to $`X+r`$. This gives the desired short reading since its long neighbour equals $`u_1-1`$. Correct both sums. All readings are affine in $`(X,Y)`$ on this single pattern.

## Eight different endpoints

Keep the first placement but now cross and reverse the long links with readings $`g=b_{s_0+1}, h=b_{s_1}`$. Request the long links $`e=b_{s_1+1}, f=b_{s_2+1}`$. Their eight endpoints are distinct. The two measured positions recede from each other with $k$. The physical crossing replaces two edges between stretches zero and one by an internal edge in each. These are long chords from the last vertex to the first in zero and from the penultimate to the second in one. The graph remains simple. The three multiplicities between stretches are now one, three, three. Each end of each stretch still has an external neighbour, so the preceding cut proof still applies.

In the normalized positive chart $`g=0`$, $`h=u_1-z`$, $`e=u_1`$ and $`f=u_2`$. The physical trits are

```math
(X',Y')=(e+g+h,f+g+h)=(y-b-z,\,y-b-z+y-a).
```

For all values of the three fluxes, `disjoint` excludes $`(2,1)`$ by the same endpoint tests. The independent dynamic calculation below finds the remaining eight at $`k=1`$. To extend any of those witnesses from $k$ to $`k+1`$, add six jumps in the interior of each stretch. At any internal test, either the preceding jump is the left value or the following jump is the right value. In the first case insert six copies of the preceding jump and in the second case six copies of the following jump. All tests are maintained. The added sum is zero. End jumps and seam values are unchanged, which preserves both requests. The old coordinate $r$ is no longer measured. This proves the exact table at every length. All four projective directions see all three values even though this one pair is missing.

## Decision and replay

The [public reader](../experiments/keeping_a_second_exterior_reading_on_a_short_ternary_cycle.py) recovers the signed names and rejoins the two reversed links. The [three-stretch calculation](../experiments/choosing_two_colours_on_permuted_short_ternary_links.py) uses the recovered tour. For the explicit patterns it tries both orientations and both common slopes. Align the common departure at zero. Differences on the two links reaching the same cell determine successive vertex translations from a chosen initial zero. Check every head shift before accepting. Reversing a positive wire exchanges tail and head readings and negates the shift. This step matters, since the first recovered orientation at 3,870 clauses can already decide the table while missing the explicit common patterns.

For general shifts of sum zero at three marks cyclically permuted as above, try all 27 flux triples. The seam equations determine the three final long readings starting at zero. With offsets one uses $`u_{j+1}-u_j=t_{j-1}-t_j-c_j`$, where $`c_j`$ sums the outgoing paired shifts along stretch $j$. For each next long trit, conservation supplies the short one. Keep the latest long reading, the two outer equality flags of the prefix and both partial measurements. Require the internal test each time a new position is appended. Prefixes with the same state have identical continuations. After joining three tables check all three joins and add the measurements. One predecessor per key recovers actual words in linear time and space on the ordered chart. Recognition and the literal lift are polynomial. A refusal to recognize is separate from a certified absent pair.

At 2,250 clauses both signs use the first and second literal pairs $`(961,-1254)`$ and $`(-1299,-579)`$ for $`(0,1)`$ throughout the three placements. Both miss at first and lift on the next two. For the disjoint exclusion the pairs are $`(588,-963)`$ and $`(-1071,-1087)`$. For each of the three 25-cell graphs the [census](../experiments/keeping_eight_endpoints_distinct_after_three_ternary_head_changes.py) checks 588,540 disjoint placements, unordered within each of the reversal and observation pairs. Exactly two placements per graph miss a pair. It packs witnessed choices in bit sets and calls the exact joint calculation on any gap left by the current bank.

The two replays check all nine trials on each of 32 signed inputs through 16,830 clauses, retaining the first literal when appending the second. They include 96 comparisons against direct boundary enumeration with arbitrary shifts and both orientations, the earlier single-reading lines, 2,048 host assignments, parity, original probes, both shortened 3,144,952 calls and the heavy refusal. The Lean file verifies the stated finite implications. The graph reduction, endpoint interpretation, growth and lifting are mathematical and executable checks. This is a restricted deterministic tool. In particular the step-one perturbation leaves the higher-step common-plane theorem separate and gives no complexity-class consequence.
