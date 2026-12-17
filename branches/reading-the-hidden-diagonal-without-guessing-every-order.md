# Reading the hidden diagonal without guessing every order

**A restricted route to [BIAS](../OBLIGATIONS.md#claims).** A failed old clause identifies at most three groups to open. If one order in a hierarchy admits a small rank completion at the genuine signs, only the groups containing a few fixed pivots ever need to open along one search path. A hierarchy can list exponentially many orders implicitly. The decoder receives no genuine signs, no pivots and no selector of the right order. Even on a uniquely satisfiable proper ternary input, minimizing rank over signs and orders can get arbitrarily many bits wrong.

## A public matrix with a hidden order

Use the [old signed incidence matrix](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives) of a uniquely satisfiable proper ternary input with $n$ variables. All arithmetic is binary. Write

```math
  C=[C_+\ C_-],\qquad k=\mathrm{rank}(C)-n,\qquad
  R=C_++C_-,\qquad h_0=n-\mathrm{rank}(R).
```

Here $k$ denotes signed surplus only. Choose **any** matrix $G$ with $`RGR=R`$, for example by Gaussian elimination. The reader computes $`H=GC_+`$. For the unknown true word $x$ put $`D_x=\mathrm{diag}(x)`$. There is an order such that

```math
   H=D_x+A+L,\qquad A\ \text{strictly upper triangular in that order},
   \qquad \mathrm{rank}(L)\le 12k.                     \qquad (1)
```

Indeed, rearrange $C$ in the proof into the true and false columns $T,F$ in variable order. For each variable $i$ there is a clause made true only by it, by flipping $i$. Choose these clauses and put their false parts in the rows of $U$. Then $T$ has full column rank, $`E=F+TU`$ has rank $k$ by eliminating the chosen rows, and every row of $E$ has at most six entries equal to one. The union $S$ of its column support has size $`s\le6k`$ by taking a row basis. Outside $S$ the arrows in $U$ have no cycle by the [shortest cycle flip](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives). Zero the columns of $U$ in $S$ to get $`U_0`$. Take a topological order, so that $`U_0`$ is strictly upper triangular.

Write $`R=T(I+U_0)+Z`$. Here $Z$ is supported on $S$, hence $`h_0\le\mathrm{rank}(Z)\le s`$. Set $`J=(I+U_0)^{-1}`$. Using $`C_+=T+R(I+D_x)`$ gives

```math
   H=D_x+(J+I)+GZJ+(I+GR)(J+I+D_x).
```

The second term is strictly upper triangular. The last two terms together have rank at most $`s+h_0`$, since $`I+GR`$ projects onto the kernel of $R$. More generally for **any** proposed order admitting $`U=U_0+\Lambda`$ with $`U_0`$ strictly upper triangular there, take $`Z=E+T\Lambda`$. The same proof bounds the rank by $`k+\mathrm{rank}(\Lambda)+h_0`$. The search can also use (1) directly with any certified or conjectured bound $r$ on the rank of $L$.
## What an unopened group reveals

Suppose a consecutive group $B$ in the right order has earlier sites $P$ and later sites $W$. Only those sets, and the entries of $H$, enter the prediction. At $`i\in B`$ solve

```math
   H_{iP}=\sum_{j\in W}a_j H_{jP}.
```

On failure predict $`H_{ii}`$. Otherwise take any solution and predict

```math
   H_{ii}+\sum_{j\in W}a_j H_{ji}.                       \qquad (2)
```

For the proof only, scan the rows of $L$ in reverse order and keep a row whenever it increases rank. Separately scan its columns in forward order the same way. Mark the union of the two pivot sets, at most $`2r`$ sites total for **all** groups. If $B$ avoids them, each row of $L$ in $B$ is spanned by the later rows in $W$ and each column in $B$ by the earlier columns in $P$. The entries used in the system all lie strictly below the diagonal, hence equal those of $L$. A solution exists by the row span. Any such equality on columns $P$ holds also at column $i$ by its column span. The sum in (2) therefore equals $`L_{ii}`$, proving the prediction.

The triangular minimum for a fixed order and word can be checked separately. Use the rank increments in [Woerdeman, Theorem 2.2, version 1](https://arxiv.org/pdf/math/0608130v1#page=3). In this binary case, read from the last row up. For each row $i$ of $`H+D_x`$, charge one if its prefix through $i$ lies outside the span of the same prefixes of the later rows. Independence on these columns is unavoidable. Otherwise fill the row's unknown suffix by that same combination of later completed rows, at no cost. This proves the minimum formula here. The prediction (2) does not need to compute this minimum or know $x$.

## Opening only at a violation

Use a public rooted tree of depth $d$ ending in singleton leaves. Each internal group has a fixed partition into children and a list of at most $q$ orders of those children, $`q\ge1`$. Choices are independent at different nodes. Require a uniform polynomial time construction of the tree and lists from the old input, or include their construction cost explicitly. The hypothesis on the resulting hierarchy is that at least one represented order has a decomposition (1) with rank at most $r$.

Start with the root unopened. Keep one predicted word, using (2) or its fallback in each unopened group and the fixed readings of previously corrected singletons. Verify the whole word. If a clause fails, branch on each of the at most three **unfrozen** groups meeting it.

* At a singleton, complement the prediction and freeze it.
* Otherwise replace the group by its children in each listed order, one branch per order. Recompute the predictions of the children. Earlier and later **sets** for every other group stay unchanged, including the positions of frozen sites.

Stop at a verified word. Abandon a branch with no moves or after $`2r(d+1)`$ moves and a final verification. Follow the good order in the proof, freezing only wrong predictions. Every failure then has a wrong site in an unfrozen group. This group contains a pivot by (2), so it lies on one of at most $`2r`$ fixed root-to-leaf paths. Every move on this branch uses a different node of those paths. This proves success within the budget. A depth first implementation takes polynomial space and at most

```math
        (3q)^{2r(d+1)}\mathrm{poly}(\text{input length})
```

bit operations including the checks, for polynomial size trees. Cap the rank parameter at $n$. A uniform polynomial clock requires $`r(d+1)\log(3q)`$ at most a fixed multiple of log input length. Impose the clock before search, and return failure unless the word verifies, including off promise. With a supplied single order, compute all singleton predictions immediately. Branching only on wrong bits in failed clauses takes at most $`2r`$ levels. No inspection of a successful branch is needed to choose a hierarchy.

The [signed comparison](recovering-the-old-word-from-shifted-address-pairs.md) may use the old formula and generator records inside the reduction. On recovery, test equality of the candidate address to the measured rows applied to the verified word. This gives one at the genuine address and $`2^{-t}`$ in expectation on a fresh uniform $t$-bit replacement. On failure give zero in both experiments. This uses no supplied endpoint. A clocked randomized hierarchy with inverse polynomial coverage on every unique source would suffice. Coverage remains an assumption.
## A genuine long reversal

Take an odd number $N$ of chain names followed by three anchors $`a,b,c`$. Pin those anchors to zero by the seven proper ternaries forbidding all other settings. Let $`\ell_1,\ldots,\ell_N`$ be the chain names in some order, with arbitrary signs. Use the following row order for Gaussian elimination.

1. First use $`(\neg a,\neg b,\neg c)`$ from the pins, then $`(\neg\ell_1,\neg a,\neg b)`$.
2. Use $`(\ell_i,\neg\ell_{i+1},a)`$ in increasing order for $`1\le i\lt N`$, then $`(\ell_N,a,b)`$.
3. Use the other six pins.

The unique word makes all the chain literals true. The first extra clause is redundant logically. In the signed incidence space the pins have rank four, the $N$ chain implications and terminal row add $N$ by their true columns, and the extra clause contributes a new false column at the first site. Thus $`k=2`$. In $R$, the first pin and the next $N$ rows are independent. The terminal row is the sum of those $N$ rows after the first pin since $N$ is odd. The other pins repeat the first unsigned support.

Choose the first available independent rows in this order and pivot on the lowest available name, setting the two free anchors to zero. In the homogeneous system each chain bit is determined by the anchors, so all chain names are indeed pivots. The first pin pivots on $a$. For all positive chain literals, solving with the positive columns as right sides gives zero anchor rows in $H$. On the chain square, row one is zero, and moving from row $i$ to row $`i+1`$ adds the $i$-th unit vector. Changing the sign of a chain site adds its unsigned column to the corresponding positive column. Since that site is a pivot, this changes precisely its diagonal entry in $H$.

Consequently the raw diagonal is wrong on **every chain site**. Reversing the chain and placing the anchors last gives a rank-zero completion for that diagonal. All optima of cost zero must use exactly this diagonal. In the true chain order the lower triangle of $`H+D_x`$ on the chain square consists of ones. Complete it to the all-ones square, with rank one and zero outside. In the reversed order the true lower triangle on that square instead has ones only on the diagonal, forcing rank $N$. The example uses the stated public pivot convention. Different free coordinates change $H$.

## Checked comparison

[The search and print](../experiments/opening_only_the_order_groups_at_wrong_measured_bits.py) at `92a08c6a4` checked all 1,024 four-by-four lower triangles against all 64 fills apiece. The counts by minimum rank zero through four were 1, 112, 702, 208 and 1. On 768 additional decompositions, every one of 5,445 erroneous group predictions contained a pivot.

The public hierarchy in the reversal check first groups consecutive names by a fixed width, in order, with a final group of anchors. Each group then permits the forward and backward orders. With 27 groups of five chain sites and independent reversals there are $`2^{27}`$ possible chain orders. Using all sites as singletons in ordinary name order made 86 mistakes. The grouped search took five steps on its successful path and 19 nodes total with cap six. With seven groups of nine, it also took five steps and 19 nodes. Both use only the rows, arity, width and budget. Direct reasoning from the pins also solves these examples.

For the latter case the [reduced signed printer](../experiments/choosing_several_right_sides_at_the_genuine_address.py) applied five measurements to the recovered 66-bit word. The prediction was 6. It verified both actual words on 1,236,892 relabeled names and 5,118,482 clauses. Conditioning a uniform loop parity to separate the predicted difference gave one on the genuine pair versus $`9/16`$ averaged over all 32 substitutions. This loop statistic uses the generation map, and the matrix search runs on the old rows before printing. It gives no standalone recovery of the old layout from arbitrary anonymous ternaries.

[`CorrectingTheHiddenDiagonal.predict`](../lean/CorrectingTheHiddenDiagonal.lean) verifies the finite fit and identity (2) given the two spans and the entry hypotheses. From the signed archive, run `lean -t 0 CorrectingTheHiddenDiagonal.lean` under Lean 4.19.0 with Mathlib `c44e0c8ee` and its dependencies on the search path. The check used `propext`, `Classical.choice` and `Quot.sound`. The Python archive replay matched byte for byte. The rank reduction, pivot count, branching and clocks are arguments above. General order acquisition and the unrestricted genuine gap remain open.
