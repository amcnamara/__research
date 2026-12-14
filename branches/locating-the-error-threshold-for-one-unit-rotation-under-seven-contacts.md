# The error threshold for two prism names at seven contacts

Family 947. Keep the input of the [degree-seven comparison](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md). The three-cycle prism has one surviving shore. Each recovered cell has one private color and two routed colors nominating different rotations. Identify flags around the two circuits. Each cell gives one edge of a simple connected graph of degrees two through seven. Each independent set has weight one. The two free names test the rotation in which **both flags of the marked edge are absent**, with its measured inversion.

Let $`F(x)=(1+x)^{-6}`$ and $`G=F\circ F`$. Let $a$ be the unique fixed point of $G$ in $`[1/64,1/40]`$ and $b=F(a)$. Set

```math
 D_*=\frac12\left(\frac1{1+2a}-\frac1{1+2b}\right)
     =0.2953374448633902\ldots
```

**Decision.** At total variation error $`D_*`$ a uniform classical polynomial-time algorithm samples the two names, including the original positive temperature. For every fixed positive error strictly smaller than $`D_*`$, a uniform polynomial-time quantum sampler exists on the whole indicated class if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. On bipartite conflict graphs the latter sampling task is equivalent under randomized polynomial oracle reductions to relative approximation of $`\#\mathrm{BIS}`$. All statements hold for the XOR alone. These are implications about algorithms. No complexity separation or unrestricted sampler is assumed.

The earlier comparison proved the implications at error $1/4$. The equality case here requires a strict gain on finite graphs. An arbitrary fixed depth around the marked edge cannot give it, even with the graph size supplied. The obstruction below concerns the marked neighborhood of the acquired flag graph. It permits a global algorithm to inspect the rest of the graph.

## Law and interval

Use [ReceivedJoin](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) on the numbered clauses, pins, disjoint observations and two names. Use [RotationFactors](when-a-two-route-prism-marker-needs-no-completion-count.md) on its labelled triples. Require every cell to give an edge, one flag per circuit, no repeated conflict, the stated degree and connectivity tests, and the tested label in the $00$ selector. These checks are in [decide](../experiments/the_error_threshold_at_seven_contacts_per_prism_flag.py). The measured inversion $i$ is retained. There are $n$ distinct flags and $c$ cells, with $`c\ge n\ge3`$. Given the XOR, the first name is fair in the actual law. The ground XOR is the tested membership plus $i$ modulo two. At registered strength the off-floor probability is below $`2^N q < 2^{-13N-217}`$ for $`N=76\lceil(3+243c)/6\rceil`$ free bundles. The receiver's [signed coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) checks the weaker allowance $`2^{-B_0}`$ with $`B_0=12c+12`$.

Delete the opposite endpoint for each of two root queries. The occupied-to-vacant ratios $`x_1,x_2`$ are measured against the same denominator, the number of sets avoiding both endpoints. Hence membership has probability $`1/(1+x_1+x_2)`$. To compute a root ratio, delete the root and require its neighbors vacant in any order, permanently deleting each earlier neighbor before querying the next. The product of the resulting conditional vacancies is exact. A recursive call sees at most six children, including on graphs with cycles and common neighbors. Truncate at depth $d$, starting with $`[1/64,1]`$ at the boundary. From child intervals $`[l_j,u_j]`$ take

```math
 l=\prod_j(1+u_j)^{-1},\qquad u=\prod_j(1+l_j)^{-1}.
```

These are rational inclusions. The regular unit tree gives the sequence $`L_0=1/64, U_0=1`$ and $`L_{d+1}=F(U_d), U_{d+1}=F(L_d)`$. Write $`W_d=1/(1+2L_d)-1/(1+2U_d)`$ and $`W=2D_*`$. We use the [weighted interval argument](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md#sharp-continuous-bound) at six children, `0e891213`. Its non-strict width bound $`W_d`$ also follows from the two ratios in [Weitz, Lemma 4.2](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12). Here is the size dependence needed beyond that bound.

First $G$ maps $`[0,1/40]`$ into $`[1/64,1/40]`$, by monotonicity and direct substitution at $1/40$. On this interval,

```math
 0\lt G'(x)=\frac{36G(x)F(x)}{(1+x)(1+F(x))}\le\frac{18}{40}<\frac12 .
```

This proves the asserted uniqueness and gives $`4/5\le U_d\le1`$, $`1/64\le L_d\le1/40`$ by iteration. The lower sequence increases and the upper sequence decreases. At depth $2m$ with $`m\ge1`$, the error of $`L_{2m}`$ is at most $`2^{-m}`$, while $`U_{2m}=F(L_{2m-1})`$ errs by at most $`6\cdot2^{-(m-1)}`$. Thus

```math
 0\le W_{2m}-W\le26\cdot2^{-m}.
```

## The quantitative effect of a missing child

Write $L,U$ for the regular endpoints at the depth remaining to a child and $r=L(1+U)/(U(1+L))$. The exponent bound $r$ increases with depth. Use the following strengthened form of the earlier power inequality at a genuine vertex, simultaneously for $`r\le t\le1`$,

```math
 \frac uU\le(1-\delta)\left(\frac lL\right)^t .
```

One can always take $`\delta=0`$. We show that an absent child gives its parent $`\delta=1/512`$, and that every step up from this parent retains at least $1/256$ of the incoming deficit.

Indeed take an allowable exponent $t$ for the parent. It satisfies $`r\le t\le1`$, so $`\rho=r/t`$ is allowable for a child. To prove the parent's inequality, multiply over its six slots the factors

```math
 Q=\left(\frac{1+u}{1+U}\right)^t\frac{1+L}{1+l}.
```

Their product is the normalized upper ratio divided by the normalized lower ratio to power $t$ at the parent. At genuine children the two tangent inequalities in the earlier argument give

```math
 \left(\frac{1+u}{1+U}\right)^t
 \le 1+t\frac{u-U}{1+U}
 \le \frac{1+l}{1+L}
      -t\frac{U}{1+U}\delta\left(\frac lL\right)^\rho .
```

Here $`t\ge2/65`$, $`U/(1+U)\ge4/9`$, $`(l/L)^\rho\ge5/8`$ since $`l\ge1/64`$, and $`(1+l)/(1+L)\le2`$. Thus $`Q\le1-\delta/256`$. At an absent child use $l=u=0$. Since $`2r\le1`$ and $`\sqrt{1+U}\ge4/3`$,

```math
 \begin{aligned}
 Q &\le (1+L)\left((1+U)^{-1/2}\right)^{2r}\\[0pt]
   &\le (1+L)\left[1-2r\left(1-\frac1{\sqrt{1+U}}\right)\right]\\[0pt]
   &\le 1+L-(1+L)\,\frac{8rU}{7(1+U)}
    =1-\frac L7\le1-\frac1{512}.
 \end{aligned}
```

One improved factor suffices. At the boundary the normalized ratios are one. This proves both statements by induction.

Let $j$ be the least integer with $`6^j>n`$. In either root tree there must be a node at depth less than $2j$ missing a slot. Otherwise every nonbacktracking walk of length at most $2j$ starting at this root and avoiding the opposite endpoint on its first step is present. In fact fullness means every neighbor other than the predecessor is still available. A return to any earlier vertex would contradict its permanent deletion. In particular all such paths are simple. Two different length-$`j`$ paths cannot end together. After their common prefix, follow the first path to its first further meeting with the second, then the second backwards to their divergence. This gives a nonbacktracking repetition within $2j$ steps. The resulting $6^j$ different endpoints are impossible. The proof applies to **every** neighbor order.

Consequently at any evaluated depth at least $2j$, one can take $`\delta=2^{-9-16j}`$ at a root. Let $`A=1+2L_d`$, $`B=1+2U_d`$ and $K=(B/A)^2$. Use exponent $`t=K L_d/U_d`$ at both roots. It is allowable since $`(1+U_d)/(1+L_d)\le K\le U_d/L_d`$, the second inequality using $`4L_dU_d\le1`$. With $`s=1+l_1+l_2, z=1+u_1+u_2`$, the tangent now gives

```math
 z+\delta/2-B\le K(s-A).
```

The gain from one root is at least $`\delta U_d(5/8)\ge\delta/2`$. Apply the [earlier reciprocal-width inequality](../lean/EightLayerPrismWeights.lean) at the enlarged denominator $`z+\delta/2`$. Since $`z\le3`$ the product $`z(z+\delta/2)`$ is at most 63, very conservatively. Hence

```math
 \frac1s-\frac1z\le W_d-\frac{\delta}{126}.
```

Choose $d=32j+48$. Reverse and complement the interval for inversion one, and round its midpoint down to $`B_0`$ binary places. Use the resulting Bernoulli draw and one fresh fair bit to supply both names. With $`c\ge n\ge3`$ we have $`B_0\ge16j+20`$. Including off-floor mass and rounding gives total variation at most

```math
 \frac W2+2^{-16j}\left(\frac{13}{2^{24}}-\frac1{2\cdot512\cdot126}
                          +\frac2{2^{20}}\right) < D_* .
```

This is an exact tolerance guarantee for a finite-bit sampler. Its worst-case work is large. There are $`O(6^d)=O(n^{32})`$ tree visits, each implementable with polynomial work. Integer bit lengths grow at most linearly in the subtree size, by adding child bit lengths at a product. The code tries smaller depths first, stopping if the certified error is below a rational lower bound on $`D_*`$. Early termination is optional. The bound uses no test of equality with an irrational number.

## Every smaller fixed error transmits a count

For a promised error $`e\lt D_*`$ choose a rational $`0<\gamma\le D_*-e`$. Grant the [degree-seven construction](../experiments/unit_degree_seven_at_a_both_absent_prism_rotation.py) through its 30 final levels. It reduces relative independent-set counting at maximum degree six to comparisons of a vacancy probability $p$ with a threshold $z$, with an ambiguity interval of half-width $`\tau`$. It provides two disjoint, equal rooted graphs. If $`p\le z-\tau`$ each output root has ratio at most $1/32$, and if $`p\ge z+\tau`$ each has ratio at least $4/5$. Both have one spare port. All the copies, leaf replacements, tuned side paths and calibration are as in that construction.

Use `calibrate` from [the new rule](../experiments/the_error_threshold_at_seven_contacts_per_prism_flag.py). Choose $k=3+$ the bit length of $`\lceil128/\gamma\rceil`$. Before joining the roots, add **another $2k$ levels** with six fresh copies per parent. Each new internal vertex has six children and one parent, including the two final roots once the marked edge is inserted. This retains a connected simple graph, degrees two through seven, and bipartiteness on the bipartite inputs. There are $36^k$ copies of each previous root graph and $(36^k-1)/5$ new internal nodes per side. Every physical test is still on one pair of names. The common inactive default and both physical signs are available.

Write $H(x)=1/(1+2x)$. Membership in the first separated case is at least $H(G^k(1/32))$, and in the second at most $H(G^k(4/5))$. The first approaches $H(a)$ and the second $H(b)$. To check rates, $G^2(1/32)$ and $G^2(F(4/5))$ are both below $1/40$ by substitution. Use $`G^k(4/5)=F(G^{k-1}(F(4/5)))`$. The error bounds on the two root ratios are $`2^{-(k-2)}`$ and $`6\cdot 2^{-(k-3)}`$.

The arithmetic uses a grid of mesh $`2^{-8k-16}`$, alternately rounding down and up since $F$ decreases. Include the initial rounding. At most $2k+1$ steps introduce error less than $`6^{2k+2}2^{-8k-16}<2^{-k-10}`$, by the Lipschitz bound six. Round the two probabilities **inward** by choosing the indicated directions for the ratios. Call the resulting small and large probabilities $`p_-,p_+`$. Since $H$ is 2-Lipschitz, the loss in half-separation is below $`8\cdot 2^{-(k-3)}`$. The same directional calculation from $1/64$ and $1/40$ brackets $`D_*`$, applying $2k$ and $2k+1$ steps to obtain $a$ and $b$. Its upper bound exceeds $`D_*`$ by at most $`8\cdot 2^{-k}`$. Thus even against that rational upper bound the half-separation exceeds it minus $`\gamma/4`$. These bit costs are polynomial in the precision. Directed rounding with $k=56$ puts $`D_*`$ between $0.29533744486339021115733925$ and $0.29533744486339021115733931$.

Undo the known tap inversion and compare the fraction of ones to $`(p_-+p_+)/2`$. Since $`c\ge36^k`$, heat contributes less than $`\gamma/4`$. A sampler at error $e$ therefore leaves mean separation from the cut greater than $`\gamma/2`$ in the correct direction for either separated case. In the earlier reduction let $M$ bound the number of comparisons and $`\rho`$ be the allowed failure probability. Use

```math
 \left\lceil 2\gamma^{-2}\mathop{\mathrm{bitlength}}\nolimits(\lceil M/\rho\rceil)\right\rceil
```

fresh calls per comparison. Conditional on the prior answers, the one-sided Hoeffding inequality bounds failure outside the ambiguity interval by $`\rho/M`$. The adapter passes a yes or no decision to the earlier bisection. Inside the ambiguity interval either answer still retains the required precision. The cost is polynomial in the original input length, reciprocal count accuracy, $`\log(1/\rho)`$ and $`1/\gamma`$. For a fixed error below the endpoint a single rational choice of $`\gamma`$ suffices. This proof gives no lower reduction at equality.

### Consequences for uniform algorithms

Use the [earlier complexity transfer](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#complexity-consequences-and-converse) after the repriced bisection. At degree six, unit activity is above $5^5/4^6$. The randomized gap reduction in [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) composed with the bounded-error relative count puts NP in BQP for a uniform quantum sampler. On bipartite graphs [Cai et al., Corollary 3](https://arxiv.org/pdf/1311.4451#page=4) gives the corresponding reduction from $`\#\mathrm{BIS}`$.

Conversely, at fixed $`0\lt e\lt D_*`$ estimate the independent-set counts of the graph and of the graph with the two endpoints removed, each within relative error $e/32$ and failure probability $e/16$. Take their ratio in the order giving the both-absent probability, clip to the unit interval and restore the sign. For the general class under $`\mathrm{NP}\subseteq\mathrm{BQP}`$ use the earlier affine-hash procedure on $t$ independent copies with $`2^{5/t}<1+e/100`$. An uncertainty of five in the log of the powered count plus a root rounding allowance of $e/100$ meets the specified precision. In the bipartite case both graphs are bipartite, so use the relative count oracle directly. The ratio error is at most $2e/(32-e)$ on success. Together with the two failure probabilities, rounding the coin within $e/8$ and an off-floor allowance of $e/8$, the error is below $e$. When the registered off-floor bound exceeds $e/8$, $N$ is bounded in terms of the fixed $e$. One can instead enumerate the measured exterior and its rational weights, then round the exact two-bit law. The equivalences are for positive fixed error. They assert no exact-sampling converse at error zero.

## Why the endpoint needs more than a fixed neighborhood

Here are equal-size, simple bipartite continuations. Build one 55-vertex terminal from a center with six branches. Each branch is a complete bipartite graph with sides of size two and six. Attach the center to one vertex on the six-side in each branch. On just the first branch add a single edge from a two-side vertex to a separate six-cycle. For the incoming port choose either the center or a **different** six-side vertex on the second branch, away from its attachment to the center. Both have room, and minimum degree is two. The two pairs of counts at the terminal before the incoming edge, in vacant and occupied order, are

```math
 (1614749627972,32563562500),\qquad(861203287560,786109902912).
```

These are obtained by enumerating independent sets in each individual block and multiplying child counts at fixed articulation bits. The ratios are respectively below $0.021$ and above $0.9$. The limiting ratios satisfy $`a>0.023`$ and $`b<0.9`$ by ten and three steps respectively from $1/64$, with even steps below $a$ and odd steps above $b$.

On each side take a full six-child tree with $h$ levels, using a separate terminal at every leaf, then join the two roots. Use the same port choice throughout each graph. The two versions have equal vertex and edge counts and equal rooted balls to depth $h-1$ at the marked endpoints, including ambient degrees. They can use the same incident orders on those balls. Their two root ratios straddle the limiting two-cycle strictly at every depth because $F$ is strictly decreasing. Their membership separation therefore exceeds $W$. More quantitatively, their excess over $W$ is at least $(2/9)(0.002)(3/64)^h$ by the derivative lower bounds for $H$ and $F$ on $`[0,1]`$. The two thermal tails together are smaller, since $`c\ge6^h`$ and $`N\ge c`$. Therefore a single distribution determined by any fixed-radius ordered marked ball, graph size and common sign must miss the endpoint on at least one continuation.

The previous [range rule](when-a-two-route-prism-marker-needs-no-completion-count.md) returns the midpoint of $`[65/193,32/33]`$ before inversion and rounding for both versions when $`h\ge2`$. The higher membership exceeds $H(0.024)$ since $`a\le G(1/40)<0.024`$, which makes its error larger than $0.30$. The [weighted degree-six reader](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md) declines at the marked edge. An induced six-cycle persists through any exact twin and pendant reductions. Its vertices are pairwise nontwins within the cycle and each retains two neighbors. When a cycle vertex is deleted as a twin of an external vertex, substitute that twin in the cycle. Hence that pruner also declines. The terminals still allow direct block counting. These tests distinguish the local algorithms without making any hardness claim about solving a particular two-terminal instance.

## Checks and limits

The [finite checker](../experiments/check_the_error_threshold_at_seven_contacts_per_prism_flag.py), `6c92e80a`, used the [received rule and comparison](../experiments/the_error_threshold_at_seven_contacts_per_prism_flag.py), `b6ec6eb2`.

* Direct enumeration on the 583 eligible atlas graphs through seven vertices checked 27,712 intervals at 6,928 marked edges. Ordered deletions at 1,918 directed roots of four degree-seven graphs found the first missing child at depths one through three.
* On actual three-cycle programs for $h=0,1,2$ the pairs of graphs have respectively 171, 1,033 and 6,205 cells. Recover the triples from successor slots before invoking the rule. At $h=2$ the earlier coin gives $0.653242267$ on both ordinary signs. The true floor probabilities are $0.957593035$ and $0.360802423$. The new rule gives $0.806393385$ and $0.512685928$ at depths four and three, with 2,002 and 332 total tree visits. Both inversions were checked. Larger depths through 96 use directed probability bounds only. The measured thermal tail is bounded analytically on these growing programs.
* For comparison margins $`2^{-7},2^{-14},2^{-24},2^{-10}`$ use a six-leaf star, a six-cycle, a seven-clique and a complete six-by-six bipartite graph. The counts $65,18,8,127$ were recovered to five percent under both directions of synthetic bias. There were 414 calls. The largest expansion had 138 levels and more than $`10^{110}`$ cells. These calls evaluate identical copies by scalar recurrence. They neither build such a file nor assume a physical oracle has been implemented.

The [two-name replay](../experiments/check_seven_contacts_at_two_original_prism_names.py), `7d3989f0`, takes two degree-seven centers joined by the marked edge. The six neighbors on each side induce either two triangles or a six-cycle. Use the same decoded identity frame, 76,988 bundles and 243,074 disjoint observations. The tap is $(125249,125250)$ or, after inversion, $(123239,123240)$. Respectively 2,820 or 1,680 partner changes leave all targets and that tap fixed. Direct enumeration gives membership counts $(32,256)$ versus $(36,324)$. The named XOR probabilities at the floor are $8/9$ and $9/10$ or their complements. The registered positive-temperature change is below $`2^{-2000}`$. Eight lifted assignments passed every observation, the corresponding tap and the minimum spin-energy check. The old range coin already meets a quarter on these small controls. Exact pruning succeeds on the triangles and declines on the six-cycle. These runs begin with decoded bundles. The earlier [packed numbered checks](testing-the-both-absent-marker-on-two-routed-prism-colors.md#original-numbered-tests-with-a-common-word) exercise the preceding parser. The Python outputs reproduced byte for byte from the signed archive.

    python3 -B experiments/check_the_error_threshold_at_seven_contacts_per_prism_flag.py
    python3 -B experiments/check_seven_contacts_at_two_original_prism_names.py

The [Lean obligation](../metrics/lean-search-benchmark/captures/seven-contact-finite-endpoint.json), `78ed4f9e`, located the non-strict endpoint tangent. [SevenContactDeficit](../lean/SevenContactDeficit.lean), `a6541962`, imports `EightLayerPrismWeights.width` from `49ea9943`. The new declarations `missing`, `propagate`, `root`, `narrow` and `budget` verify the quantitative inequalities including the last two dyadic charges. Each passed trust zero with only `propext`, `Classical.choice` and `Quot.sound`. The clean two-file build reproduced that output. The graph argument, contraction, count transfer and calibration remain mathematical proofs outside Lean.

    repo=$PWD
    scratch=$(mktemp -d)
    cd /Users/amcnamara/Workspace/math
    export PATH="$HOME/.elan/bin:$PATH"
    export LEAN_PATH="$scratch:$LEAN_PATH"
    lake env lean --trust=0 -DwarningAsError=true --root="$repo/lean" -o "$scratch/EightLayerPrismWeights.olean" "$repo/lean/EightLayerPrismWeights.lean"
    lake env lean --trust=0 -DwarningAsError=true "$repo/lean/SevenContactDeficit.lean"

The build used Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The result concerns the calibrated linear three-cycle image. It does not establish that a particular upstream SAT translation reaches those programs, that every vertex can be required to have degree exactly seven in the lower reduction, or that a uniform quantum procedure exists below the stated error. Under the external premise $`\mathrm P=\mathrm{BQP}`$ such a procedure would settle $`\mathrm P=\mathrm{NP}`$. The project objective remains open.
