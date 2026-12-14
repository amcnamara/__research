# What do the records on a selected tree boundary reveal?

Keep the [measured cubic tree](charging-information-on-a-tree-of-measured-cubic-totals.md) fixed and give each edge a record before selection. The entire record may be arbitrarily long. The cost of describing the label can be bounded by the information in the records on the chosen boundary **jointly**. The names of the boundary edges are transmitted once. They may depend on the sample and on the records.

A further consequence concerns privacy against a fixed number of record reads. If every set of fewer than $k$ records is independent of the retained label, a growing $k$ forces a lower bound involving $`\log_2\min(k,H)`$. An example with many masked arms shows why a fixed number of reads cannot charge the whole boundary.

## Conditional costs and a finite bound

Use a common subcubic tree with $`m\ge2`$ leaves, arbitrary jointly distributed binary leaf flags and a fixed binary column of length $`2b`$ per leaf. Write $`U_e,V_e`$ for the two sums on opposite sides of edge $e$, with $`Y=c+U_e+V_e`$ for every edge and fixed offset $c$. Retention $R$ has probability $`p\gt0`$ and implies $`Y=(x,x^3)`$ in the two exact binary field coordinates over $`\mathbb F_{2^b}`$. There can be further rejection. A subscript $R$ on an information quantity denotes the retained law. Let $`H=H_R(Y)`$ in bits.

Allow any finite records $`T_e`$ on the original probability space. They may depend on each other, the flags and the retention event. Measure the following **unfiltered** conditional informations under that same law.

```math
 C_T=\sum_e I(U_e\,;\,V_e\mid T_e).
```

For each suppressed path of degree-two vertices keep one fixed original edge and its record, dropping other nonnegative costs. The remaining tree has $`2m-3`$ edges. Take integers $`\lambda,L\ge1`$ and put

```math
 \begin{aligned}
 a&=\lceil\log_2(4m)\rceil,\qquad
 t=\lceil\log_2(6(2m-3)m(1+2m)/p)\rceil,\\[0pt]
 D&=10(a+t+2)2^L.
 \end{aligned}
```

The selector $S$ below names an ordered list of oriented boundary edges, a single edge or no edge, together with a tag. Write $`T_S`$ for their records in that order. Use deterministic tie breaking throughout. Then

```math
 \begin{aligned}
 J&=\min\big\{I_R(Y\,;\,T_S\mid S),\ I_R(Y\,;\,T_{\rm all})\big\},\\[0pt]
 H-J&\le8+a+4(\lambda+t)+2D+
       \left(\frac2{3L}+\frac D\lambda\right)\frac{C_T}p,\qquad (1)\\[0pt]
 \mathbb E_R |S|&\le2^L\left(2+\frac{C_T}{p\lambda}\right).
 \end{aligned}
```

Here $`|S|`$ counts named edges. Charging $`I_R(Y\,;\,S,T_S)`$ also suffices. A small conditional term alone suffices even if other, unused records fully reveal $Y$.

### The code

For $`\lambda+t\gt m`$ take the empty selector and use $`H\le m`$. Otherwise follow the [tree code](charging-information-on-a-tree-of-measured-cubic-totals.md#finite-lower-bound) with one change. For every realized edge record, use the marginal tables of the **unfiltered law conditional only on that value at that edge**. Let $P$ be this joint table of the two totals and $Q$ the product of its marginals. At the observed cell take the floors $u,v$ of its two marginal surprisals in bits and set

```math
 \begin{aligned}
 w_e&=\max(0,\lfloor\log_2(P/(3Q))\rfloor),\qquad W=\sum_e w_e,\\[0pt]
 M_e&=\min(m,u,v,\lfloor\max(u,v)/2\rfloor).
 \end{aligned}
```

The [single-cut likelihood and rectangle bounds](measuring-information-between-cubic-partial-totals-before-selection.md#from-the-measured-likelihood-to-a-price-at-a-cut) apply separately on each nonempty record value. Each uses the same fixed cubic graph. They bound the expected price by that table's mutual information and the expected $`1_R 2^{M_e-w_e}`$ by $`6(1+2m)`$. Average over the unfiltered record at that edge. Thus $`\mathbb E_R W\le C_T/p`$. By a union bound all $`M_e\le w_e+t`$ except on at most $`1/m`$ of the retained law. The argument never conditions these price inequalities on the chosen boundary.

Use the same two tag bits as in the original code. Move all edge names and orientations to the start so the selector is a separate prefix code.

* On an exceptional sample name no edge and send the flags in full.
* If some light edge with $`w_e\lt\lambda`$ has both marginal prices above $`w_e+t`$, name one in $a$ bits. Both prices are below $`2(\lambda+t)`$. Given that edge's record, the two ranks in those lists cost at most $`4(\lambda+t)`$ bits.
* Otherwise use the [minimal head region](charging-information-on-a-tree-of-measured-cubic-totals.md#a-region-with-predictable-boundary) of the original proof. Every light edge has a cheap exterior side. Contract heavy edges for distance, retain the anchor and minimize the nonanchor boundary price over radii zero through $`L-1`$. The geometry uses only those realized prices and orientations. There are at most $`W/\lambda`$ heavy edges. Both the selected region and its boundary have size at most $`2^L(2+W/\lambda)`$. The nonanchor boundary price sums to at most $`W/L`$.

In the last case the selector sends the boundary size in $a$ bits, then each edge index and orientation in $`a+1`$ bits in canonical order. The residual message sends the corresponding light prices in $a$ bits each and the interior flags. Knowing the selected records, the decoder now has exactly the marginal tables used by the encoder on those edges. Every exterior total belongs to its announced list. Allowing independent choices from the lists remains an upper bound even if the records are dependent. The [unequal split into two lists](charging-information-on-a-tree-of-measured-cubic-totals.md#encoding-the-possible-labels) prices the final rank among compatible cubic outputs with the original constants.

Write $`\ell_1,\ell_2`$ for the selector and residual lengths. Their sum is unchanged, with expected value bounded by the right side of (1). For fixed $`S,T_S`$ the residual code is prefix-free and determines $Y$. Consequently

```math
 H=I_R(Y\,;\,S)+I_R(Y\,;\,T_S\mid S)+H_R(Y\mid S,T_S)
 \le \mathbb E_R(\ell_1+\ell_2)+I_R(Y\,;\,T_S\mid S).
```

Alternatively, given all records, decode the selector and then the residual code. This bounds $`H_R(Y\mid T_{\rm all})`$ by the same expected length and proves the minimum in (1). The list construction is an entropy argument with known tables, without an efficient decoding assumption.

With $`m/p`$ polynomial in growing $H$, the original parameters $`\lambda=\lceil H/\log_2 H\rceil`$ and $`L=\lfloor\log_2(H/(\log_2 H)^5)\rfloor`$ give $`C_T\ge(3/2-o(1))pH\log_2 H`$ whenever $`J=o(H)`$ for that selector. At $`C_T=O(pH\log H)`$ the expected number of records it names is $`O(H/(\log H)^3)`$.

## How many fixed records must be private?

Suppose every fixed tuple of fewer than $k$ edge records is independent of $Y$ under retention, with arbitrary dependence within a tuple. The selector may see the entire sample. Privacy for fixed tuples need not hold conditional on the selector.

First consider a selector $F$ that always reads fewer than $k$ records. On the retained law set $`p_y=\Pr_R(Y=y)`$, $`\pi_s=\Pr_R(F=s)`$ and $`q_s(t)=\Pr_R(T_s=t)`$ for a fixed possible name $s$. Then

```math
 \Pr_R(F=s,Y=y,T_s=t)\le p_y q_s(t).
```

The relative entropy of the actual joint law from the reference mass $`\pi_s p_y q_s(t)`$ is at most $`H_R(F)`$. Indeed on each positive atom the likelihood ratio is at most $`1/\pi_s`$. [SelectedTreeRecords.disclosure](../lean/SelectedTreeRecords.lean) verifies this upper inequality including zero cells, in natural units. Using the actual marginal of the selected record and index can only lower that relative entropy, by subtracting the marginal divergence. Thus

```math
 I_R(Y\,;\,F,T_F)\le H_R(F).
```

For a sharp small example, let the only two recorded bits be copies of a common fair pad independent of a fair label bit. Select the position indexed by the pad XOR the label bit. The index is independent of the label, the entire fixed pair is independent of the label, yet the named bit and index together recover it. This illustrates an arbitrary selection rule and the value of the second term in the minimum in (1).

Now replace $S$ by a no-read overflow symbol when it names at least $k$ records. Call the result $F$. Returning to the original selected records can cost at most $`B=\min(m,b)`$ bits on overflow, since the retained label has at most $`2^B`$ possibilities. If $`d=2m-3`$ and $`k\ge2`$, this gives

```math
 \begin{aligned}
 J&\le I_R(Y\,;\,S,T_S)\le H_R(F)+B\Pr_R(|S|\ge k),\\[0pt]
 H_R(F)&\le\log_2\left(2+d+\sum_{i=0}^{\min(d,k-1)}2^i\binom di\right),\\[0pt]
 \Pr_R(|S|\ge k)&\le\frac{2^L}k\left(2+\frac{C_T}{p\lambda}\right).
 \end{aligned}
```

The first line uses that overflow is indicated in $F$. On nonoverflow the original selector and tuple are already known. The second counts the exceptional and overflow symbols, the direct edges and the canonically listed oriented boundaries.

### Large alphabets and rare labels

Suppose $`m/p`$ is polynomial in $H$ and $`h=\min(k,H)\to\infty`$. Even without bounding the field size in terms of $H$, we have

```math
 C_T\ge (3/2-o(1))pH\log_2 h .
```

Truncate at $`k_0=\lfloor h\rfloor`$. It suffices to consider $`C_T\le2pH\log_2 h`$. The crude overflow bound with $B$ might charge too much for a rare collection of very many labels. Encode first the integer

```math
 A=\min\{m,\lceil-\log_2\Pr_R(Y=y)\rceil\}
```

on observing $`Y=y`$. This uses at most $`\lceil\log_2(m+1)\rceil`$ bits. We have $`\mathbb E_R A\le H+1`$, and on the event $`A=j`$ there are at most $`2^j`$ labels. This holds at $`j=m`$ by the number of flag strings. Privacy for each fixed small tuple persists conditional on $A$ because $A$ is a function of $Y$.

Use $`L=\lfloor\log_2(h/(\log_2 h)^5)\rfloor`$ and choose the threshold separately on each such event,

```math
 \lambda_j=\left\lceil (j+H)/\log_2 h\right\rceil .
```

Keep $t$, the unfiltered price tables and the good event **unchanged**. Use an empty selector and send the flags directly whenever $`\lambda_j+t\gt m`$, covered by the threshold allowance. Conditional on $A$ repeat only the deterministic code and entropy estimates, then average. We still pay at most one bit on average for exceptional flag strings, using the global exceptional probability. This gives

```math
 \begin{aligned}
 H &\le \lceil\log_2(m+1)\rceil+8+a+4(\mathbb E_R\lambda_A+t)+2D\\[0pt]
 &\quad+\left(\frac2{3L}+\frac{D\log_2 h}{H}\right)\frac{C_T}p
 +I_R(Y\,;\,T_S\mid S,A).
 \end{aligned}
```

Truncate the resulting selector as above to form $F$. Charge the last term by $`H_R(F\mid A)+\mathbb E_R[A\,1_{\{|S|\ge k_0\}}]`$. Indeed the possible labels on overflow in each event still number at most $`2^j`$. Since $`|S|\le2^L(2+W/\lambda_A)`$ pointwise, the overflow term is at most

```math
 \frac{2^L}{k_0}\left(2(H+1)+(\log_2 h)C_T/p\right)
 =O(H/(\log h)^3).
```

A tag, size and edge identities bound $`H_R(F\mid A)`$ by $`O((1+\mathbb E_R|S|)\log m)`$. The size estimate and $`\lambda_A\ge H/\log_2 h`$ give $`\mathbb E_R|S|=O(h/(\log h)^3)`$. The name cost is $`o(H)`$, splitting at $`h=\sqrt H`$. Also $`D=O(h\log H/(\log h)^5)`$ gives $`D\log_2 h/H=o(1/L)`$ by the same split. Finally $`\mathbb E_R\lambda_A=O(H/\log h)`$. Substitution proves the claim.

## The many-share test

The comparison used the terms threshold secret sharing and adaptive corruption. In the [2026 evolving secret-sharing model, §3.1, Definitions 21–22](https://link.springer.com/article/10.1007/s10623-026-01953-4), an adversary chooses queries from its current view, with the full adaptive model also allowing changes to the access structure. Here the selector already sees every flag and record, even the answer. A security guarantee about an observer with access only to queried shares would not control that selection rule. This is why the index entropy appears. No novelty claim about adaptive privacy is needed.

[Shamir's threshold formulation](https://dspace.mit.edu/entities/publication/91c51bfc-5678-409c-80c5-44ce8fcdbadf) motivates testing joint privacy up to one fewer than the threshold. For this test every share is necessary, so plain XOR suffices. The [two masked transcripts](what-crosses-a-cut-before-the-cubic-tape-is-read.md#three-sharp-charges) already disprove a separate charge per transcript. Here we need the **conditional cost of every edge** and the exact records picked by the tree code.

Take $`k\ge3`$ arms. Start with a trivalent tree on $k$ leaves and replace each leaf by a balanced tree carrying all $`2b`$ unit columns, one per leaf. A stem joins each arm to the interior tree. Draw $Y$ uniformly on the cubic graph. Put independent uniform $`2b`$-bit shares on the first $`k-1`$ arms, and their XOR with $Y$ on the last. Retain everything. Every proper set of shares is uniform independent of $Y$, by counting the completions of the missing shares.

On every edge in one arm, including its stem, supply that arm's share as the record. One sum is deterministic given this record, so the cost is zero. On each of the $`k-3`$ interior edges use a constant record. The two sums are $U$ and $`U+Y`$, with $U$ uniform independent of $Y$. Both sums have $`2b`$ bits of entropy and the pair has $`3b`$. Therefore

```math
 m=2bk,\qquad H=b,\qquad p=1,\qquad C_T=(k-3)b.
```

For $`b\ge3`$, the interior price is $`b-2`$ by the exact likelihood ratio $`2^b`$. Both marginal prices there are $`2b`$. On arm edges the price is zero and the marginal prices are zero and $b$. With $`\lambda=L=1`$ and $`t\ge2`$ in the nonvacuous range, the minimal head region at radius zero has the whole interior and boundary exactly the stems. The selected records determine $Y$ by XOR. The same selection occurs with the asymptotic parameters of (1) when $`k=o(\log b)`$, since the nonanchor cost is already zero at radius zero and ties use the first radius.

In particular, let $`k\to\infty`$ with $`k=o(\log b)`$. Even choosing fewer than $k$ edge names after seeing the sample reveals only $`O(k\log m)=o(b)`$ bits including the names, by the private-tuple argument with canonical ordering. Yet the cost is $`o(b\log b)`$. A bound for the full tree using only a fixed number of joint record reads would fail here. Between the logarithmic lower dependence on $k$ and this linear example there remains a gap.

## Signed checks

Run `python3 -B experiments/charging_only_joint_record_information_on_a_cubic_tree.py`. The [checker](../experiments/charging_only_joint_record_information_on_a_cubic_tree.py) constructs the unfiltered integer tables before filtering. It passes only the chosen boundary tables to the list decoder. A constant record also represents an independent pad of any length since the conditional tables are identical. Entropy displays use floating point.

| Field bits | Arms | Success | Retained tapes | Constant records | Share records | Selected shares disclose |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 2 | 1 | 512 | 38 | 0 | 3 bits |
| 3 | 2 | 1/3 | 512 | 38.33445223 | 0 | 3 bits |
| 2 | 3 | 1 | 1,024 | 23.43383437 | 0 | 2 bits |

For two arms add one zero leaf with a constant record at the central vertex. For the rare test add the nonmember $`(1,0)`$ with twice the total retained weight and use the same independent mask. All 23 edges then use those unfiltered tables. With price threshold one and a single radius the first constant-record test selects nine edges. The other two constant-record controls select one. Each share-record test uses three edges and the selector is constant across the retained tapes. These small checks use $`t=2`$ for full retention and $`t=4`$ for the rare case. Two bits of slack failed on the rare constant-record test. The checker verifies the stated allowances cell by cell. The universal allowance in (1) would be vacuous here.

For four field bits the checker also constructs the trees on 3, 4, 13 and 64 arms, using the exact projected law of a proper block XOR and $Y$. The 1,021-edge case costs 244 bits and names all 64 stems. This projected check does not enumerate the entire many-share law.

The signed source archive `728649aa6` passed the Python replay and `cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/SelectedTreeRecords.lean` under Lean 4.19. The lemma uses `propext`, `Classical.choice` and `Quot.sound`. The coding and asymptotic arguments are written proofs. This result concerns measured classical totals with both field coordinates exact. It does not produce a SAT algorithm or a lower bound on unrestricted coherent access.
