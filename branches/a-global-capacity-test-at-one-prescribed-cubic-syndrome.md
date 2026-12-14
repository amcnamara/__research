# A global capacity test at one prescribed cubic syndrome

**Both orientations of the 28,257-survivor example have a polynomial protected-bit reader at the prescribed address.** The reader takes the written binary matrix $M$, the marked column $p$ and the syndrome $s$. It needs neither a satisfying assignment nor a description of the pigeons. It also handles exponentially many perturbations of that address, including a change of the actual marked sign. A local test alone still fails on a growing subfamily.

Use the [regular problem](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) with $N$ rows and columns of weight three, $t=N/8$, some $Mz=s$ of weight at most $t$, and every marked kernel difference heavier than $2t$. Thus every such short word has the same $`z_p`$. The algorithm can decline outside its sufficient conditions. It charges polynomial time in the written size, which can be very large even at modest clause counts.

The [nonlinear decoder](reading-inner-product-from-one-protected-regular-syndrome-bit.md) and its [transposed filter](filtering-transposed-syndrome-lists-when-most-layers-are-wrong.md) are granted on their respective domains. Here I use a different test after extracting an affine space. The real consistency condition uses the familiar semidefinite bound for mutually exclusive choices, as in [Lovász, *On the Shannon capacity of a graph*, Theorem 4](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf#page=3). Counting pigeons is elementary if the clauses are given. The transfer consists of deriving sufficient local restrictions inside the received affine coset, joining them in one real matrix, and checking the exact short-word and numerical costs.

## A testable projection from the written checks

Solve $Mz=s$ by binary elimination. Keep every coordinate, including the marker, as an affine function of the **same** free variables. Test the following polynomial list of possible layouts. Keep only those for which all checks below pass.

* Try the [original field encoder](protecting-a-forced-prism-sign-with-three-tensor-indices.md) $E$ on $L$ bits, with $Q$ the least power of four at least $64L$, scalar length $n=Q^2$ and $`B=n^3\le N`$. Enumerate binary irreducible moduli of the prescribed degree if necessary. The basis order is the printer's polynomial basis. There are only $Q$ monic candidates and trial division is polynomial here. The rows evaluate the coefficient polynomial at one field point and apply one binary linear form. The relative distance is at least $d=63/128$ by root counting and the half of all forms detecting a nonzero value. A separate small layout uses all four forms on two bits with $n=4$, $B=64$.
* Try $D,k$ with $N=kB+8D$, $`128D\le kB`$, $`k\ge2`$. In the original column order use the triple partition [`field_triples`](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py), or the triples $(16+j,32+j,48+j)$ for $`0\le j<16`$ in the small layout. Starting at zero-based column $D$, read $k$ consecutive copies of each triple. Fill omitted positions of the length-$`B`$ word by zeros.
* Within the $k$ occurrences of a cell, require a common linear part. Choose its majority affine value $`W_i`$ by the constant bits, with a fixed tie convention. Sum all minority counts to get $`m_0`$. Require $`32m_0\le kB`$. By a left inverse and coefficient comparison verify the **affine identity** $`W=E^{\otimes3}T`$ with $T$ symmetric. This verification applies to every solution of the linear system. In particular the input requires no choice of a closest representative.

For any short solution let $`w=k|W|`$. Each minority occurrence can save at most one unit, so

```math
             w\le |z|+m_0\le (17/128+1/32)kB
                     < (3/2)d^3 kB .
```

If the first flattening of $T$ has two distinct nonzero columns, their images and their XOR each have weight at least $dn$. Their union therefore has size at least $3dn/2$. At each of these first positions the surviving nonzero matrix costs at least $d^2n^2$ after encoding both other indices. Indeed one nonzero column first activates $dn$ rows, each of distance at least $dn$. This contradicts the bound on $w$. If there are no two such columns, all nonzero columns coincide. Any nonzero entry then lets its first index replace the first index at any other nonzero entry. By symmetry this holds in each slot. Consequently, including at zero,

```math
             T_{ijk}=a_i a_j a_k,\qquad a_i=T_{iii}.
```

[Lean](../lean/CubicSyndromeCapacity.lean) proves this binary alternative without assuming any SAT structure. The weaker factor $3/2$ already suffices at the prescribed address. The original $9/4$ charge for an absent label is still used to justify the marked **kernel** promise.

## Deriving the local tables

Try each $`z_p=\beta`$ by a linear equation. For each set of one to three diagonal bits try all settings $`a_i=b_i`$ on the set. For each tried index impose

```math
              T_{iii}=b_i,\qquad T_{ijk}=b_i T_{jjk}\quad\text{for all }j,k .
```

Record each setting admitting a simultaneous binary solution. Permanently impose all the displayed equations of any bit forced in any one table. Repeat to stability, rejecting on contradiction or an empty table. The table for any set uses the original shared parameters, so it already respects every smaller test on a subset. There are at most $L$ successful fixing rounds. A short solution supplies its own settings throughout.

On the intended [SAT reduction](protecting-a-forced-prism-sign-with-three-tensor-indices.md), $T$ has total one. Conflicting pairs are zero, and summing one slot over any block, keeping two fixed, gives the same result for every block. A block contains either both values of a variable or the seven satisfying records of one clause. Distinct members of a block conflict. Thus each block has diagonal sum one over the binary field.

Consider the diagonal bit $i$ for the true value of a variable. If its trial value is one, a clause record $j$ assigning false conflicts with it and $`0=T_{ijj}=T_{jjj}`$. If its trial value is zero, a record $j$ assigning true has $`T_{ijj}=0`$ by the trial, and the other variable label conflicts with $j$. Summing over the variable block and then the record's own block gives $`T_{jjj}=0`$. Trying a violating assignment on a clause therefore zeros every record of its block, an impossibility. The same holds after substituting fixed bits. This proves inclusion of every original clause restriction, even when the numerical reader never receives the variable names, clause rows or block partition.

## From local tables to one global matrix

Put $r=L+1$. In a real symmetric $r$ by $r$ matrix $G$ require $`G_{00}=1`$, $`G_{0i}=G_{ii}=p_i`$ using an extra index zero. In each retained table require the vector of the $`p_i`$ and pair moments $`G_{ij}`$ on that set to lie in the real affine hull of the corresponding Boolean moments of the allowed settings. This is a constant-size local calculation of linear equations. The matrix of a short solution is $`(1,a)(1,a)^\top`$, positive semidefinite with Frobenius norm at most $r$.

Use the following robust rejection rule. If the affine equations are inconsistent, reject. Otherwise the rule rejects when every solution has minimum eigenvalue below $`-\gamma`$, $`\gamma=1/(2r^2)`$. It never rejects a short solution. It need not decide exact semidefinite feasibility on the boundary.

1. Starting at zero, project orthogonally in Frobenius norm onto the affine equations, obtaining $Y$. If $`Y+\gamma I`$ is positive semidefinite, retain this pin as undecided. Otherwise take a rational $v$ with $`v^\top Yv<-\gamma v^\top v`$.
2. Project onto the halfspace $`v^\top Xv\ge0`$. Round each entry to mesh $`\gamma^2/(16r^2)`$ and repeat. A negative direction whose quadratic form is constant on the affine space allows immediate rejection. So does a rounded norm exceeding $2r$.
3. Reject after $`\lceil 2r^2/\gamma^2\rceil+1`$ unsuccessful steps.

For a short solution its matrix lies on the affine space and in every tested halfspace. The exact projections decrease squared distance to this matrix by at least the sum of squared moves. The second move alone has length greater than $`\gamma`$ since the normal $`vv^\top`$ has Frobenius norm $`v^\top v`$. Rounding has norm at most $`\gamma^2/(16r)`$ and costs less than $`\gamma^2/2`$ in squared distance as long as the starting distance is at most $r$, an inductive invariant. This also justifies the norm cutoff. Rational elimination gives the affine projector. Symmetric elimination finds the negative direction by a negative diagonal, a nonzero off-diagonal touching a zero diagonal, or recursion on the Schur complement of a positive diagonal. The projection and elimination use polynomial bit lengths by the determinant bounds for rational linear systems, including the triangular back substitution. The input grid and norm cutoff reset this bound each round.

Reject a pin on any validated layout proving rejection. If only one pin remains, return it. For example, a coarse polynomial implementation stores at most $N$ parameters, tries at most $O(N^3)$ layouts and uses at most $O(L^4)$ small-set linear-system calls per layout and pin. Each call has at most $O(L^3)$ rows after permanent substitutions. The real step has $O(L^3)$ equations on $r^2$ entries and $O(r^6)$ projections. There is no enumeration of syndromes. For a phase, reversibly compute the answer and success flag, apply the sign under success, and uncompute, including all scratch registers. This gives the exact marked phase on superpositions supported on the certified domain, also with an entangled reference. Unresolved inputs get a fixed default. This does not implement a disclosure circuit on arbitrary reached addresses.

## Wrong pin with many surviving local choices

Take the [guarded pigeon rows](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md) on $q+1$ pigeons and $q$ colors. Keep their original order for the growing printer. Seven forbidden settings on three constants force all three to zero. With the wrong marker value the gate $b$ is forced to one. For pigeon $i$, call the color bits $`X_{ij}`$ and the remaining flags $`U_{ij}`$. Each transition enforces the ordinary integer identity

```math
                 U_{i,j-1}=X_{ij}+U_{ij},\qquad U_{i0}=b,\quad U_{iq}=0 .
```

Indeed the two children imply their parent, cannot both be true, and one is required when the parent is true. Each involved set has size at most three after fixing the constants. The linear identities therefore hold on the $`p_i`$ as well. The sum of color marginals over all pigeons is $q+1$. No same-color pair from different pigeons can both be true, giving zero for its real pair moment. With $`v_j`$ the extra unit vector minus the sum of the $q+1$ unit vectors for color $j$,

```math
          \sum_{j=1}^q v_j^\top Gv_j
               =q-\sum_{i,j} p_{X_{ij}}=-1,\qquad v_j^\top v_j=q+2 .
```

Every affine solution has minimum eigenvalue at most $`-1/(q(q+2))<-\gamma`$. Earlier rejection also suffices. On the other pin, taking $b=0$ gives the genuine short word. The weights apply at either polarity of the written marker clause.

At $q=23$ this is the very file where the earlier **recomputed** tests retain 28,257 individually supported labels after the wrong pin. Even the [all-survivor nonlinear comparison](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md) with exact local answers fails on the canonical address. The false-sector binary witness and a free segment give annihilating witnesses on every encoder row except possibly the all-ones row, by the archived swapped-position lemma. This also suffices before any tentative pin. The rows away from field points zero and one already span all $L$ dimensions by polynomial root counting. Thus fitting all accepted slices to a homogeneous tensor would force it to equal a tensor of total one. The same argument covers arbitrary flips of the marker alone by translation of representatives. This is a comparison with the specified all-survivor fit, with its local subproblem granted. The original zero-diagonal premise need not hold.

One can separate the binary trials in this note from the real step as well. For $`q\ge27`$, maintain the support induced by partial injections of pigeons, with $b=1$, the wrong marker, and arbitrary free bits. A query about the presence **or absence** of any three diagonal labels can be answered using at most six pigeons and three free bits. Freeze these choices compatibly. At least 21 colors remain. On the unfrozen pigeons use the [signed injection tables](../experiments/rechecking_the_cubic_encoder_after_a_tentative_sat_pin.py) through six places, ordered by pigeon and relabelled to those colors. They have mass one and consistent deletion marginals. Set any other free bits to zero. Three records inspect at most six unfrozen pigeons. Reducing their joint signed indicators modulo two gives a valid normalized cubic tensor. The pin equations hold because each frozen indicator is constant, and the remaining two indicators use the same marginal before and after inserting it. In particular a probe cannot force a label which varies in this support, since either value extends to the other probe sites. Every forced constant is respected by the next such tensor. Hence the binary fixed point alone does not reject.

For a growing comparison with the earlier recomputation test one may allow $`a=\lfloor(q-21)/2\rfloor`$ simultaneous positive pins. Use $a+1$ free segments, each with the same ordering rule and half-length parameter at least $`\log_2 Q`$, taking e.g. $`\lceil 10\log_2(q+2)\rceil`$ for sufficiently large $q$. Then $`L=\Theta(q^3)`$. At most $2a$ pigeons and $a$ free bits are frozen, and the same signed table works. Uniform injections on the remaining sets of up to six pigeons and fair unfrozen free bits give its nonnegative support. An untouched segment supplies the binary witnesses at the recomputed positions just as in [the one-pin proof](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md#the-same-encoder-after-every-tentative-pin). The sole distinct rejected all-ones mask imposes the automatic block sum. This statement concerns partial choices coming from the maintained support, which extend consistently to the next queried record through $a$ pins. It uses no growing hierarchy assumption.

## Many prescribed addresses

Let $`s_0`$ be the canonical syndrome. Change it to $`s_0+Mh`$ for any word $h$ with at most $`\lfloor k/512\rfloor`$ flips per repeated cell and at most $`\lfloor D/4\rfloor`$ other flips in total. The reader does not get $h$. Translating the entire solution space by $h$ preserves its linear parts, leaves all chain majorities at their old values under this identification and yields $`m_0\le kB/512`$. The physical trial sign is shifted by $`h_p`$. Thus exactly the same Gram argument applies.

Here is the reachability budget including both cores. In the notation of the [original regular printer](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py), write $A$ for the auxiliary count, $`R\ge16`$ for the core repetition, $`n_0=RB+A`$, and $`r_0\le B`$ for the number of dense checks. The unpadded core has $`m=n_0-B+r_0`$ rows. Its incidences are at most $`2(R-1)B+3(r_0+A)`$, since the copy equalities are binary. Thus the number $`G_*`$ of five-site zero groups is at least $`RB-r_0\ge(R-1)B`$ even before the extra triples. Since $`R\ge128A/B`$, we have $`D=2n_0+5G_*<8G_*`$. The true lift costs at most $`kB/8+2n_0`$. It leaves $`5G_*>5D/8`$ slack. As $`k=\lceil128D/B\rceil`$ and $`D\ge B`$, the perturbation costs at most

```math
                  kB/512+D/4\le (129/512+1/4)D<5D/8 .
```

The protected distance is unchanged. Even varying only the first $`\lfloor k/512\rfloor`$ positions of each nonomitted chain gives $`2^{\Omega(N)}`$ distinct addresses. The group bound implies $`k\ge 128\cdot 75`$, at least three quarters of the cells are present, and $`N\le17kB/16`$. A homogeneous difference supported only on these proper chain subsets vanishes because all copies in a chain agree. This says nothing about the **fraction** of all reached syndromes that pass.

## Evidence and limits

* [Compressed clause check](../experiments/check_global_capacity_after_a_wrong_cubic_syndrome_pin.py), 90d07ce7. The checker receives only signed ternaries and the signed marker after shuffling names, rows and slots. At $q=23$ it found 504 three-bit equations, 24 initial sums and 24 final equalities. Intersecting closed neighborhoods in the exclusion graph gave 23 cliques of order 24. All 1,080 variable coefficients canceled leaving the constant contradiction one. The other pin leaves the gate coefficient 24 and admits a literal satisfying assignment. Both signs also passed at $q=27$. Removing one exclusion lets the former wrong pin satisfy every remaining clause. This computation checks sufficient moment consequences without expanding the large field file.
* [Rational reader](../experiments/global_moment_test_for_a_prescribed_cubic_syndrome.py) and [written matrix check](../experiments/check_prescribed_cubic_moments_from_written_matrix_rows.py), 69a2018d. The small entry infers $D=N/136$ and $k=2D$ for $B=64$, verifies the literal link pattern and compresses its offsets. It can ignore the trailing pad equations because the retained equations suffice. On 1,130,296 written checks, with budget 141,287, the compressed system has 8,359 columns and rank 7,157. All 16 prescribed addresses have actual representatives of both signs. The local test already excludes the wrong pin on each, and the archived nonlinear decoder also passes. At another reached address of weight 141,280 the majority chart fails and the older decoder succeeds. Separately the real implementation checked all 273 nonempty Boolean tables of arity one to three, rejected the pairwise odd triangle and accepted the opened path after 34 steps.
* From a clean 69a2018d experiments archive, run the two `check_` files above and [the prior pinned comparison](../experiments/check_rechecking_the_cubic_encoder_after_a_tentative_sat_pin.py) with `python3 -Bu` and NumPy. All passed. The last reproduced 3,287,325 assignments per orientation, 28,257 supported records, and both 190,744-orbit segment checks. The two experiments above test different stages. The large 63,366-label matrix was not materialized.
* [Lean 4.19](../lean/CubicSyndromeCapacity.lean), 8a8d8d75. In a clean directory with the pinned toolchain, `lean --trust=0 -DwarningAsError=true CubicSyndromeCapacity.lean` passed. The diagonal implication uses `propext`, the disjunction adds `Classical.choice` and `Quot.sound`, and the short arithmetic uses `propext` and `Quot.sound`. The distance, extraction, PSD algorithm and reduction remain mathematical arguments.

The test can fail when no verified layout has low minority cost or when both pins admit approximate real matrices. Neither the general prescribed-syndrome problem nor the implication from $`P=\mathrm{BQP}`$ to a resolution of $P$ versus $NP$ is decided here.
