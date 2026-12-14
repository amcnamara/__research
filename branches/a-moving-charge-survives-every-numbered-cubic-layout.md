# A moving charge survives every numbered cubic layout

**The [global moment reader](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md) can keep both bits at one prescribed reachable syndrome, even after trying its entire polynomial list of layouts.** The instances have exactly three checks per variable and three variables per check. The budget is $N/8$, the SAT assignment is unique, and the actual protected answer is either sign as chosen by the constructor. Even allowing $h/2-2$ simultaneous diagonal probes fails at side $h$. The matrix still measures only real first and second moments. The polynomial reader tries at most three probes. Allowing the larger number here even grants a superpolynomial list of probes as the graph grows.

The older [single-charge integer argument](integer-marginals-and-every-rejected-cubic-sat-address.md#how-a-single-charge-exposes-the-pin) applies to the exposed constraints. The example isolates one inference rule. It gives no lower bound for general protected-bit decision. All positions below use the original numbering.

## A larger graph retaining the four vertex roles

Use an even side $`h\ge10`$. At each torus cell $(i,j)$ put two vertices, with last index 0 or 1. The first joins the second in its cell and the second at $(i+1,j)$ and $(i,j+1)$. Assign the role

```math
          2((i+k)\bmod2)+((j+k)\bmod2)
```

to $(i,j,k)$. Each vertex has one neighbor of each other role. Orient edges by increasing role. Pick an edge with roles 2 and 3. From its role-2 end go to its role-1 neighbor. Mark the edge from the latter's role-0 neighbor to that role-1 vertex. Write $o$ for the role-0 end of the marked edge.

Use [the same simple ternary charge grammar](../experiments/moving_a_ternary_charge_past_a_prescribed_cubic_probe.py), with one modulus three. True and false indicators of a Boolean variable are its two labels. Edge symbols have three indicator variables with exactly one true. The gate $b$ being zero forces every edge symbol to zero and the answer variable to the specified sign. At $o$ replace the value of the marked edge by its value minus $b$ in the field of order three. There are explicit clauses for the shift in both modes. Forbid each nonconserving triple of incident symbols by one clause of three negative indicators. The actual divergence of the real symbols must then be $b$ at $o$ and zero elsewhere. Summing forces $b=0$.

Append the [adjacent-swap segment](integer-marginals-and-every-rejected-cubic-sat-address.md#why-all-the-actual-rejection-equations-hold) with $4M$ bits. Each bit is forced zero if $b=0$ and free if $b=1$. Include the duplicate constant clause for odd block count. The resulting label count is $L=375h^2+149+36M$. Choose $`M\ge\log_2 Q`$, where $Q$ is the least power of four at least $64L$. Starting at 32 and increasing if needed is sufficient in logarithmic order. Use the [original regular printer](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py) and the canonical reached SAT address. In particular the unique assignment supplies a short lift and the [absent-label distance](protecting-a-forced-prism-sign-with-three-tensor-indices.md#the-actual-offset-promise) gives the marked kernel promise.

## Local laws on the actual records

Keeping the contradiction in a large residual component is a standard Tseitin device. Compare [Alekseev and Itsykson, ECCC TR24-128 revision 2, §4.2](https://eccc.weizmann.ac.il/report/2024/128/revision/2/download/#page=20) for the binary parity game, and the [prior isolated-mode construction](all-characteristics-on-one-rigid-mask.md). Here we need consistent real distributions, binary tensors conditioned on supported local events, and a joint Gram matrix at the same label positions.

Fix the wrong sign and $b=1$. Assign each label block to one vertex that can read it from its three incident colors and the common constants. This works also for the shifted symbol at $o$. Keep the free segment zero for now. An owner set $S$ of size at most $h/2+1$ leaves a unique component of more than half the vertices. Indeed every row without a deletion and every column without a deletion is an intact cycle. Their connected union covers all cells except at most $`|S|^2`$ at dirty intersections. Its size is at least $`2(h^2-|S|^2)>h^2`$. The large component for a superset lies inside the large component for a subset.

Choose a sink in this component. Take the uniform distribution on real edge assignments of divergence one at $o$ and minus one at the sink, adding the two demands if they coincide. The system has solutions by routing along a path, and is affine over the field of order three. Read the owner set only. Changing the sink within that component translates by a path avoiding every vertex of $S$. This gives a bijection preserving all incidences of $S$. Nestedness therefore makes these local laws consistent under restriction. Every clause read there is true.

For a probe of at most $h/2-2$ diagonal bits, take any supported tuple under this law. **Freeze a complete local reading** of its owners witnessing the tuple. The event of that complete reading is affine. Merely conditioning on a zero indicator could leave an even number of states. With at most three more owners, every relevant extension probability now has odd denominator, since it comes from a nonempty affine system over the field of order three. To construct the required binary tensor, evaluate each joint event on three further labels and reduce the resulting rational number modulo two. The same frozen choice works for all these entries. Nestedness makes all marginal sums agree, even with repeated blocks. Incompatible labels have zero entries. Every frozen indicator obeys the full probe equation $`T_{ijk}=a_iT_{jjk}`$. These normalized tensors lift to the linear solutions of the printed coset. Their costs need not be short.

Every supported tuple therefore passes the binary tests. A permanent fixing can remove no setting in the support, since it extends to the other queried owners. The next witnesses still satisfy every forced bit because these bits have probability one or zero identically at their forced value. This proves stability by induction, including after testing single records as in the [independent shift audit](one-missing-record-in-the-two-charge-shift.md).

For the real step use the **unconditioned** moments of the same local laws. Their restriction to every tested set is a convex combination of passing settings. They have an exact positive semidefinite Gram matrix. Indeed deletion of one or two vertices leaves the graph connected. For two deletions, any remaining intact cell at a dirty intersection can reach a clean column from one side, since at most two columns are dirty. At a singly damaged cell at least one external neighbor of the surviving vertex belongs to an intact cell. If the other deleted vertex damages a different cell, it affects only one of the two distinct external neighbor cells. Thus the intact row-column union suffices in these cases.

As a result, any compatible readings at two vertices extend with the chosen sink outside them. After their incident edges have been fixed, the demands on the connected remainder balance. Every such pair has equal extension count. Two nonadjacent readings are independent. Adjacent readings are independent conditioned on the common edge, which is uniform. At one vertex every pair of its three edge symbols is independent. Apply [the explicit Gram decomposition](two-charge-moments-after-a-third-cubic-probe.md#the-unprobed-moments-really-work) by a common mean, orthogonal edge spaces and private vertex residuals. The resulting matrix has norm at most $L+1$ in Frobenius norm by its trace. So the bounded rational procedure cannot reject it either.

## No other tested layout recovers the sign

This part rules out a different successful interpretation of **the identical written input**. Use the precise layout list and the affine checks in [f8e2a257](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#a-testable-projection-from-the-written-checks). Write $B=Q^6$, $N=kB+8D$, $`k=\lceil128D/B\rceil`$. Primes denote competing parameters. A valid candidate requires the homogeneous parts of each group of $k'$ repeated copies to be identical. On a difference of two solutions, its decoded bit equals the actual difference at any one copy, because their minority corrections are constants.

Index scalar positions by evaluation then binary form, with integers representing low-degree coefficients at the low bits. Thus scalar index 1 reads raw coordinate zero. Use the kernel difference of the real selector cube and a normalized binary active tensor from the preceding section. Its entry at $(0,0,0)$ is one, since the first label is $b=0$.

### Bounding the start

The final two columns before the true repetition area, $D-2,D-1$ in zero-based order, support a weight-two kernel word. They form the last free pair of a five-column zero group. If $`D'\lt D`$, column $D-1$ is inside the candidate repetition area. That area has length at least $3k'B'/4$ even in the small 64-cell chart, and $`k'B'\ge16N/17`$. Its purported copies are spaced by three, so no other copy meets the pair. This contradicts homogeneous equality. From the rates,

```math
            D\le D'\le N/136\lt D+B/136 .
```

In particular $`B'\ge B`$ forces $D'=D$, since $8(D'-D)$ is then a multiple of $B$ smaller than $B$.

### A smaller field mixes an alternating triple

For $`B'\lt B`$, including the small chart, $`k'>2k`$ by the ratio of the sizes and $`k'B'\ge16N/17`$. The first-mode orbit of the form $f=Q/16+1$ is $(f,2f,3f)$ under the printer's rotation on successive bit pairs. It is preceded by $(Q/16-1)/3$ orbits on the nonzero forms below $Q/16$, and the orbit starting at $Q/16$. Indeed the rotation preserves the leading nonzero pair. The chosen orbit lies wholly in the first quarter of the forms.

Take its first port at evaluation zero, second scalar index 1 and third scalar indices 0, 1, 2. Since $f$ is odd and the field evaluation is zero, these positions read **zero, one, zero** on the chosen difference. The first physical copies have indices

```math
       D+3k(jQ^5+Q^2+i),\qquad
       3j=Q/16+2,\qquad i=0,1,2 .
```

They start after $D+B/136$ and end before $N/2$. They are therefore inside every candidate area. All three are in the same residue class modulo three. In this class they are spaced by $k$ and the candidate has constant runs of length $`k'>2k`$. Some neighboring pair would agree, a contradiction.

### A larger field sees a forced zero

For $`Q'>Q`$, put $`\lambda=(Q'/Q)^6=k/k'`$. Use the first orbit, first evaluation and first port, scalar indices 1 and 1 on the other two axes. The physical column $D+3k(Q^2+1)$ has difference one. It is also the first copy at the candidate triple number $`\lambda(Q^2+1)`$, inside the candidate area. Its third scalar index modulo $(Q')^2$ is $`\lambda\bmod (Q')^2`$. If $`\lambda\ge Q'`$, the two are powers of two and the form is zero. Otherwise this is an even form at evaluation zero, annihilating all binary-coefficient polynomials there. Both possibilities require difference zero.

### The same size fixes the arithmetic

Now $Q'=Q$, $k'=k$ and all decoded arrays coincide. A different irreducible modulus could still change the meaning of an array. To exclude this, take two normalized active tensors differing only in one free segment bit. In the second and third raw slots evaluate at the label $b=1$. Their difference on the remaining slot has four ones, the two variable labels and two clause labels of the change. To see this directly, the gate labels are constant, the bit has a fixed value in each law, and the other record readings are unchanged. Apply the corresponding two rows of a binary left inverse of the true encoder to the common dense difference. The resulting scalar word is in **both** encoder spans, regardless of the claimed label count.

At field element 2 the values of these polynomial differences span all $`m=\log_2 Q`$ bits. This is precisely the [swapped-segment calculation](integer-marginals-and-every-rejected-cubic-sat-address.md#why-all-the-actual-rejection-equations-hold) at the element represented by the polynomial variable, of degree $m$. For each common scalar word the full set of binary forms reads the same field-value bits in the two representations. In either field, evaluation at 4 squares the value at 2 because the polynomial coefficients are binary. These element indices agree since $`m>2`$. The two squaring maps are binary linear, hence coincide everywhere by the span. Squaring the bit $`2^{m/2}`$ now identifies the lower coefficients of the monic modulus.

Finally the label counts need not be unique. Pad both representations to the larger count. The common encoder is injective there, so all tensors coincide after zero padding. A shorter valid representation omits only identically zero coordinates in every normalized tensor, including every witness from a supported probe. In particular it omits no label of positive local probability, by testing that label. Extra coordinates in a longer representation are zero and have the zero vector in the Gram construction. The same proof therefore retains both marker values on **every** admitted layout.

The homogeneous comparisons and the conclusion survive the [low-minority perturbations](a-global-capacity-test-at-one-prescribed-cubic-syndrome.md#many-prescribed-addresses) as well. In the original chain order the majority corrections exactly undo the perturbation, and translation shifts both trial signs by the same marked coordinate.

## Evidence

* [Original lift](../experiments/moving_a_ternary_charge_past_a_prescribed_cubic_probe.py) and [numerical check](../experiments/check_a_defect_behind_the_cubic_charge_probes.py), 12793cd4. At side ten and $M=32$, each sign has 1,036 variables, 5,247 clauses and 38,801 labels. Each of the 19,900 pairs of deleted vertices leaves a connected graph. The 167 distinct vertex-function types cover 1,505,517,601 ordered label pairs per sign.
* Challenge the same two positive clause records at the chosen roles 2 and 3 as in [f9ed1892](two-charge-moments-after-a-third-cubic-probe.md#two-clause-records-with-the-switches-free), and the **actual** real edge indicator for the predicted sum at roles 0 and 1. In the covering graph the neighboring roles can belong to distinct copies. Of 81 patterns, 54 fail the shared edge. The other 27 include nonzero colors. Each has $`3^{97}`$ completions per value of the marked real symbol with a remote sink. For an indicator zero there are two such sets, so choose one color before reducing modulo two. The checks move the defect 243 times per sign, exposing the previous sink and preserving every frozen incidence. They verify exactly one failed clause at the new sink. Repeated singleton exclusion, including [50a938e9's stronger test](one-missing-record-in-the-two-charge-shift.md), cannot remove a positive record from the certified support.
* [Layout test](../experiments/check_all_numbered_layouts_for_the_moving_charge.py), dd0a0422. The numbered free pair in the small regular control is $(8309,8310)$. Nine true field sizes and five synthetic rate choices each gave 450 smaller-field endpoint checks. Larger competitors gave 52 zero forms and 20 even forms at zero. For both actual SAT signs, $`Q=4{,}194{,}304`$ and the differences have rank 22 at 2, recovering the original binary modulus 4,194,307. These are index computations. The full regular files for the largest fields were not materialized.
* A clean 16f760fb archive passed the two new checks and both [the three-probe](../experiments/check_external_record_pairs_on_a_prescribed_charge_syndrome.py) and [prescribed-matrix](../experiments/check_prescribed_cubic_moments_from_written_matrix_rows.py) regressions with `python3 -Bu` and NumPy. [Lean 4.19](../lean/NumberedCubicFieldSizes.lean) at trust zero checked `shortRun` and `alternating` with `propext` and `Quot.sound`, and `sameSquare` without axioms. Build `ShortParityBoundary`, `RejectedCubicProjection`, `SwappingCubicSatLabels` and `NumberedCubicFieldSizes` in order in a clean directory using `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean`. The physical indices, field-span application, conditional distributions and Gram proof remain separate arguments.

The result leaves arbitrary readers free to use the ternary conservation law. An input-derived transport of that law through recovered local tables is a different operation. Permutations of physical names and programs that search general coordinate changes are outside this layout comparison.
