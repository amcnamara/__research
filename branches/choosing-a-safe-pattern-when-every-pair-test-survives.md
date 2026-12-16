# Choosing a safe pattern when every pair test survives

December 16, 2026 · Family 947 · FIND · `r1862`

For a [safe prohibition](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md), it would suffice to exhibit one impossible setting at any eligible pair. How far does that go if the source has a **unique** active solution? Can the original clauses supply a safe move even if the tests cannot prove a single setting impossible?

**On a planted family the answers separate.** The following statements hold together for arbitrarily large sizes.

* There is a deterministic polynomial reader for **every live history** on these sources. It tolerates a linear number of adverse clause changes subject to an incidence bound. It sees the signed rows and history, without a partition, hidden labels, placement of errors, real numbers as advice or the earlier answers. Every emitted move is safe on arbitrary inputs with the supplied decoded data. The reader is allowed to decline outside the guarantee.
* At a particular legal history there is one true target. The full pairs are all pairs of indicators from different groups. Whichever pair is selected, **all four** settings survive the [joint local real, integer and polynomial calculus tests](one-false-pin-for-local-real-and-dynamic-field-tests.md#the-proof-rules-and-the-common-budget) with linear budgets. This holds even giving away all zero payments and the decoded source. In fact the tests can fix entire groups at both sites. The reader can choose a safe pattern where this exclusion strategy cannot choose any.
* At any such pair all four unique answers can be forced in turn by changing the clauses while preserving the history, the earlier Boolean target sets and the literal multiplicities. A move that worked on one instance can be exactly the wrong one on another. The clause scopes and the physical extensions of earlier targets can differ.

The size parameter for the linear budgets is the target count. The larger strip and its scaling are addressed below. These results concern the Boolean projections. A unique target need not have a unique physical lift. There is no premise about quantum computation.

## Comparisons that guided the test

The earlier [literal lists](can-a-list-of-different-literal-repairs-avoid-solving-sat.md) address a choice that actually removes solutions. Here every safe ban at the specified history is vacuous on the true words. Proving impossibility of the pattern is therefore a natural alternative to constructing a repair.

The [payment-one construction](when-every-small-view-of-a-false-trial-still-extends.md) preserves arbitrary earlier targets in local views. A global sum recovers the source. For the test here I grant that operation and **all** the source clauses before testing a pair. The [old false-switch construction](one-false-pin-for-local-real-and-dynamic-field-tests.md) has a specified false setting and an easy other direction. There the question of finding **some** provably false pair could be avoided. I use its full kernel and multiplication argument. The changes needed here are a uniquely forced plant on the source itself, a history leaving only pairs of distinct groups eligible, and extension through the closure at any such pair.

I compared planted SAT, forcing a unique solution, PPSZ, balanced signs, boundary expansion and spectral decoding. [Feldman, Perkins and Vempala, Theorem 2 and the preceding sign test](https://arxiv.org/pdf/1407.2774#page=8) suggest looking for an informative second-order count when the individual literals do not specify the plant. I grant their result for their sampling model. The layers here are regular, correlated and can be edited. The proof uses [Bordenave, Corollary 24](https://arxiv.org/pdf/1502.04482#page=32) on random lifts of a fixed multigraph. The algorithm uses a fixed integer iteration on the **same** data each time. I make no priority claim for spectral recovery or hierarchy gaps.

## A source whose occurrence counts are fixed

Fix a sufficiently large integer $r$ divisible by 512, say 4096. Let $n$ tend to infinity through multiples of three. Use

```math
          h=64r,\qquad b=r/512,\qquad N=3n.
```

Group $i$ has three Boolean indicators for colours 0, 1 and 2. A hidden permutation within each group places colour zero at the desired indicator, independently in each group. Thus before this permutation the plant has value one at all zero indicators and zero elsewhere. Include one positive ternary per group requiring at least one indicator.

Every other source clause forbids three named indicators from **three distinct groups** being simultaneously true. Each description below specifies the colours of these indicators. The scope is an ordered triple of group indices. Permutations on the $n$ groups are independent and uniform unless conditioned as indicated.

1. For each $`c=1,2`$, use $r$ layers of pivots. In one layer take the $n$ triples $`(i,\pi(i),\sigma(i))`$ with colours $`(c,0,0)`$.
2. For each $`c=1,2`$, take $`3r`$ independent uniform partitions into triples, each triple having colours $`(c,c,c)`$.
3. Add $h$ layers $`(i,\pi(i),\sigma(i))`$ with colours $`(0,1,2)`$. Call these the mixed layers.

In each permutation layer require the three groups of every clause to be distinct. This conditioning has probability bounded below by a positive constant for fixed $r,h$ as $n$ grows. Indeed the first permutation must be a derangement. Given it, the second avoids two positions in each row and column. For each fixed $j$ there are $`(2n)^j+O_j(n^{j-1})`$ ordered nonattacking choices of $j$ forbidden positions, each collection hit with probability $`1/(n(n-1)\cdots(n-j+1))`$. The two Bonferroni truncations tend, as their lengths grow after the size limit, to $`\exp(-2)`$. The same proof with one position gives $`\exp(-1)`$ for the first permutation. Hence it suffices to discard events of probability tending to zero before conditioning.

There are $`(4r+h)n`$ negative clauses. Every indicator has one positive and $`4r+h`$ negative occurrences. Each zero indicator is a head in $`4r`$ pivot clauses. Each other indicator is a tail in $r$ and belongs to $`3r`$ monochromatic clauses. Everyone is in $h$ mixed clauses. All rows hold at the plant. In particular, literal majority by itself cannot specify which of the three indicators should be one.

**Edits allowed for the positive result.** Keep the group clauses. Delete negative clauses, charging at most $b$ incidences at each indicator. Add arbitrary proper clauses on the active indicators with at most $b$ new incidences per indicator. Neither the preserved rows nor these budgets need be identified. They describe the family for which the guarantee will hold. The lower bound holds before edits and after any allowed deletions. It also holds after replacing or adding forbidden triples when the sparsity hypothesis below is retained, the plant still satisfies them and there is at most one forbidden tuple at each scope.

Use the least $`H=2s^2`$ covering the final source row count and $N$. The remaining targets are unused. For fixed $r$, $`H=\Theta(n)`$. Independent sign reversals and position permutations of the target coordinates are allowed. Occurrences count multiplicity. Tautological padding is discarded.

## Robust uniqueness even before the history

First restrict attention to choosing exactly one indicator per group. Measure deviation from the plant by the set $S$ of groups choosing another colour. Let $`s=|S|`$ in this argument only.

For $`0\lt s\le n/3`$ fix $S$ and a choice of one wrong colour in each of its groups. At a deviating group the $r$ pivots with its chosen tail colour need at least one head in $S$, except for at most $b$ deleted clauses. For a given permutation, forcing $j$ of its values into $S$ costs at most $`(s/n)^j`$, by sampling without replacement. For each retained requirement try both possible heads. Before conditioning, a union bound over the groups, their wrong colours and the choices of $b$ ignored rows per tail gives at most

```math
    \left[
        \frac{2en}{s}
        (512e)^b
        (2s/n)^{r-b}
    \right]^s .
```

A requirement in one layer at two different groups uses different tails, so the without-replacement estimate applies separately to the indices assigned to each of its two permutations. The bracket increases with $`s/n`$ and at $`1/3`$ is less than $`1/2`$. At each fixed $s$ it tends to zero. Summing gives a vanishing probability.

For $`s\gt n/3`$ there is a set of at least $`n/6`$ groups taking the same wrong colour. Fix this set and let $p$ be its fraction of the groups. Across the $`3r`$ partitions for that colour there are $`rn`$ triples. Their membership indicators have the law obtained by marking positions independently with probability $p$, then conditioning each partition separately to have the prescribed number marked. Before conditioning the number of fully marked triples is binomial with mean $`rn p^3\ge rn/216`$. Its probability of being at most $`bn`$ is at most $`\exp(-rn/1728)`$ by the half-mean Chernoff bound. Conditioning costs at most $`(n+1)^{3r}`$ since the prescribed size is a mode. Even a union over both colours and all subsets still gives a vanishing probability. More than $`bn`$ fully marked triples cannot all be removed, since even charging just one incidence per such deletion exhausts that colour's budget over all groups.

Consequently with probability tending to one, **simultaneously for every allowed deletion**, the plant is the unique one-per-group assignment satisfying the remaining base. Moreover every satisfying assignment on active indicators already equals it. Selecting any true indicator from each group preserves every negative clause when all unselected indicators are switched off. Two true indicators in one group would therefore give two different one-per-group solutions. Additional clauses can only keep this same word or make the source dead.

## Why all eligible pairs can be tested in vain

For a designed legal history, use the following prohibitions.

* Make each dummy imply the three indicators in one group, in order, using a group chosen independently of the plant.
* Then for every group prohibit simultaneous ones on all three pairs within the group.

The relaxed set now sets the dummies to zero and permits none or one in each group. Its full graph is complete multipartite on groups with the isolated dummies removed. All its edges survive any fixed logarithmic peeling threshold for large $n$. Every setting of any full pair has at least $`4^{n-2}`$ earlier targets. At the true target, each group must have one and the argument above specifies exactly which one.

These bans can actually be appended in this order. During the first part, to realize any feasible two-site pattern use zero for the other dummies, set required groups according to the at most two specified dummies and leave other groups free. The next implication uses a full pair. During the second part, a dummy pointing to a group with a ban is already forced off. In an untouched group it can still be set as before. An unused pair inside a group remains full since either or both endpoints alone can be set with all dummies zero. In both parts every feasible pattern on two sites leaves at least $`n-4`$ groups offering at least four independent choices each. Every full pair under consideration also has the surviving cross-group edges to ensure eligibility. More explicitly, an unforced dummy sees all groups other than its own, and the active positions see all other groups. Earlier targets, prefix tests and all release witnesses are available by [the original construction](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#algorithm-and-cost-on-both-cases).

### Sparsity of the group scopes

For some constant $`\alpha\gt0`$, with probability tending to one, every nonempty set $J$ of at most $`m=\lfloor\alpha n\rfloor`$ forbidden triples satisfies

```math
                     4|V(J)|\gt7|J|.
```

Only the forbidden triples are counted. The group constraints become local indicator definitions. To see the estimate, work before conditioning the permutation layers. If $`t=|J|`$ and $`u=\lfloor7t/4\rfloor`$, count the events of lying in a given set of $u$ groups. Write $`p=u/n`$ and $`L=2r+h`$. There are $`Lu`$ possible permutation-layer rows with tail there and $`2rn`$ partition rows. For any chosen $a$ of the former and $`t-a`$ of the latter, the probability is at most $`p^{2a+3(t-a)}`$. This follows separately for every random permutation and every partition. Summing over choices of rows costs at most

```math
       \frac{(Lu\,p^2+2rn\,p^3)^t}{t!}
            =\frac{\big((4r+h)n p^3\big)^t}{t!}.
```

Multiplying by $`\binom n u`$ bounds the probability at $t$ by $`[C_r(t/n)^{1/4}]^t`$, using $`t\le u\le 7t/4`$. Choose $`\alpha`$ so the bracket is at most one half and sum as before. In particular repeated group scopes are excluded.

### Start the common extension at the chosen pair

Use the [closed sets and extension kernels](one-false-pin-for-local-real-and-dynamic-field-tests.md#closed-sets-and-two-way-elimination) on these group scopes. We spell out why the hypotheses now hold **at any choice of two groups**, even after the solver has examined the full input.

For a seed of at most $`D=\lfloor m/8\rfloor`$ groups, the generating closure minimizes twice the number of fresh groups minus three times the number of selected rows among sets of at most $m$ rows, taking the largest minimizer. Include the seed. Sparsity bounds the number of selected rows by four times the seed size. These closures nest, and their intersections give the closed sets in the cited proof.

Fix the two whole group labels realizing the requested pair of indicators. Inside their generating closure one can satisfy all the forbidden rows. For any nonempty set of $t$ such rows there are at least $t$ distinct groups outside the two fixed ones. For one row use its three distinct positions. For $`t\ge2`$ use the strict sparsity inequality and integrality. By Hall's theorem give each row a different such group and choose a colour there that differs from its forbidden one. The remaining labels are free. This gives a legal base with the two desired labels.

The local laws also have small integral formulas. Let a forbidden record be $`(a,b,c)`$. Permute the coordinates as necessary in the following marginal checks. For real singletons take weight $`1/3`$. Let $`L_a(x)`$ be two at $a$ and minus one elsewhere. Give $`(x,y,z)`$ mass

```math
        \frac{8-L_a(x)L_b(y)L_c(z)}{216}.
```

This is zero just on the forbidden record, positive elsewhere and sums to $`1/9`$ over any one letter. For signed singletons take $`w=(1,1,-1)`$. With $`d_a(x)=[x=a]-[x=a+1\bmod3]`$, take the signed weight

```math
       w(x)w(y)w(z)-w(a)w(b)w(c)d_a(x)d_b(y)d_c(z).
```

It vanishes on the forbidden record and has all the required product pair marginals. The singleton weights are units over every field. The common extension never divides by a row weight.

Thus the earlier [two-way projection](one-false-pin-for-local-real-and-dynamic-field-tests.md#extension-kernels), [multiplication](one-false-pin-for-local-real-and-dynamic-field-tests.md#multiplication-without-repeated-loss-of-width) and support arguments apply unchanged. Each indicator is a function of one group and each dummy is constant. Every base clause holds on legal assignments to the closure of its groups. In particular a false setting at any full pair survives all the following together.

* Real local distributions through $k$ Boolean names and consistent signed integer tables on their support. Grant positive semidefinite moments for sums of functions each on up to $`\lfloor k/2\rfloor`$ names.
* Polynomial calculus over arbitrary fields through degree $d$, including multiplication of derived lines and dense linear combinations in one field.
* Iterated support deletion and exchange of Boolean consequences across fields and tests on a **union** of at most $w$ names. Apply further supported pins up to cumulative budget $a$ as in the cited rules.

For the decoded source it suffices that

```math
        2+a+\max\{k,d+1,w,3\}\le D,\qquad k\ge\max\{3,w\}.
```

The first term pays for the two initial groups. The combined test does not permit translating arbitrary dense equations between fields, or arbitrary proof by cases with free discharge. Any *single* active value and any joint pair setting of distinct groups passes. No wrong setting extends to a true word.

### Transfer even after importing zero payments

Give the solver the decoded source rows, the history and the identifications, including setting every payment to zero. We can even set all the modular flow words to canonical zero. Use the second digit zero at each target, its indicator as the first, and zero for every release digit. The arithmetic rows hold locally. Each of the first $H$ rows is the source row with its payment now zero, so a legal labelling of the closure of the row's groups satisfies it. The trit indicators use just the corresponding target. Every other gate is constant under these choices.

Use the same deterministic private choices and charging as in the [original-name transfer](when-every-small-view-of-a-false-trial-still-extends.md#transfer-to-the-original-boolean-names). Here each circuit bit costs at most one group, every row has at most four enabled rails and a vertical bit can add one group. Charge all enabled bits even at the flag boundaries. The gate, private and internal names therefore cost at most five groups each. History and trial readings at their disabled entries have the stated values on the two prescribed targets by the [complement-row table](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#public-input-and-one-actual-signed-name). The history holds in every local assignment, including the group bans. Give any padding bits value zero. A printed clause can be checked on the closure of the union of its charges. This also applies to the flag where an unsatisfied source row would otherwise fail.

Use

```math
           2+5\big(a+\max\{k,d+1,w,3\}\big)\le D
```

in the same proof on the combined names. This pays for pinning, restriction of a whole local equation and the extra variable in a multiplication. The [printed size](when-one-more-request-restores-an-arbitrary-formula.md#what-is-exposed) is $`O(H^2\log^2 H)`$ in clauses. The linear claim concerns $H$. No full enumeration of the large physical prints is required for this transfer.

## Recover the active word from the changed formula

The following algorithm applies to the original and the edited family. It can be used with **any binary history**, including on its own successive choices. The support bound above is only for the specified history.

Remove tautologies and recover the active positions as those in the source. Orient them so the minority occurrence has positive sign. Even under the allowed edits this recovers the original orientation since the group clause remains and $`4r+h-b\gt1+b`$. No partition has been supplied or recovered. Construct the integer symmetric matrix $A$ by counting pairs occurring together in an all-negative ternary in these orientations, with zero diagonal. Let $d$ be the greatest row sum, reusing the degree letter only in this algorithm. Use all rows with multiplicity. If this graph is empty, decline.

### The gap in the unedited matrix

Let $B$ be the matrix before edits. Write $`B=P+Q`$, where $P$ comes from the first two clause types and has row sum $`8r`$, and $Q$ from the mixed layers with row sum $`2h`$. Each of the three classes of indicator positions has size $n$. In the hidden order the action on vectors constant on each class has matrices

```math
       P_*=\begin{pmatrix}
        4r&2r&2r\\[0pt]
        2r&6r&0\\[0pt]
        2r&0&6r
       \end{pmatrix},
       \qquad
       Q_*=\begin{pmatrix}
        0&h&h\\[0pt]
        h&0&h\\[0pt]
        h&h&0
       \end{pmatrix}.
```

For example a zero position meets the other zero in each of its $`4r`$ pivot rows. Its remaining neighbours are split equally between the two wrong classes. Thus the planted contrast $`z=(2,-1,-1)`$ repeated across the groups has eigenvalue $`2r-h`$. The contrast $`(0,1,-1)`$ has eigenvalue $`6r-h`$ and the constant vector has eigenvalue $`8r+2h`$.

For each pair of classes, the corresponding off-diagonal block of $Q$ is a sum of $h$ independent permutation matrices before the distinctness conditioning. Even for classes one and two the matching within a layer is uniform by composing two independent permutations. The three blocks need not be independent of each other. Each bipartite adjacency is a random lift of two vertices with $h$ parallel edges. By the [random lift theorem](https://arxiv.org/pdf/1502.04482#page=32), with probability tending to one each block has norm at most $`2\sqrt{h-1}+1`$ on vectors of sum zero. The two old eigenvalues are the two block-constant directions of that bipartite graph.

Use the triangle and Cauchy inequalities for the two blocks in each class row. On the orthogonal complement of the three class indicators this gives

```math
              \|Q\|\le 4\sqrt{h-1}+2\le r .
```

The same subspace is invariant for $P$, whose norm everywhere is at most $`8r`$. Hence $`2r-h=-62r`$ is the simple bottom eigenvalue and the gap is $`4r`$. This is a simultaneous event with sparsity and robust uniqueness. The random construction proves existence, with a deterministic guarantee on every instance satisfying the stated bounds. The reader is never asked to certify the distribution.

### Obtain a close estimate with integer powers

Deleting or adding one counted clause affects a row at any incident position by at most two in absolute row sum. Thus $`E=A-B`$ has absolute row sums at most $`4b\le r/8`$, which also bounds its Euclidean operator norm by symmetry. In particular $`135r\le d\le137r`$. The least eigenvalue of $A$ remains simple, with gap at least $`3r`$ by the variational principle. Choose a unit bottom eigenvector $v$ with nonnegative inner product against $z$. Project its eigen-equation onto the orthogonal complement of $z$. There $B$ minus the new bottom eigenvalue has eigenvalues at least $`4r-r/8`$. The norm of the projected error is at most $`r/8`$. It follows that

```math
       \|v-\widehat z\|\le\sqrt{2}/31,\qquad
                       \widehat z=z/\sqrt{6n}.
```

Compute powers of $`dI-A`$ applied to each coordinate vector. The operator is positive semidefinite with largest eigenvalue at most $`274r`$. Its second-to-first eigenvalue ratio is at most $`1-3/274`$. For some coordinate the absolute top component of the starting vector is at least $`1/\sqrt N`$. For

```math
               k=128\big(\mathrm{bitlength}(N)+8\big)
```

the relative norm of the unwanted component is at most $`\sqrt N\exp(-3k/274)`$. Normalizing the iterate for analysis costs at most twice this in distance to $v$ up to sign. The total distance to $`\widehat z`$ is less than $`1/16`$ on one sign.

Use one for a positive entry and zero otherwise, trying both signs. Every error costs at least $`1/(6n)`$ in squared distance. Hence some estimate has fewer than $`n/32`$ indicator errors. Neither normalization nor an eigenvalue computation occurs in the algorithm. Its integer entries have $`O(1+k\log(2d))`$ bits. The implementation also tries the same readout at earlier powers of two.

### Correct by counting true neighbours

For a current vector $x$ of bits replace it in parallel by

```math
                        x'_i=[4(Ax)_i\lt d].
```

Let $y$ denote the true active vector. At a true coordinate $`(By)_i=4r`$. At a false one it is $`2r+h=66r`$. Suppose $`e\le n/32`$ positions are wrong before a step and let $u$ be their indicator. The edit error costs at most $`r/8`$ on each coordinate. The contribution of $P$ to the change costs at most $`8r`$. The remaining error is at most $`(Qu)_i`$.

Project $u$ onto the vectors constant on the three classes, obtaining $`\bar u`$. Each entry of $`Q\bar u`$ is at most $`he/n\le 2r`$. Thus with $`g_i=\max\{0,(Qu)_i-2r\}`$,

```math
   |(Ax)_i-(By)_i|\le 11r+g_i,\qquad
         \sum_i g_i^2\le\|Q(u-\bar u)\|^2\le r^2 e .
```

A mistake in the next vector requires $`g_i\ge10r`$. Accordingly the number of mistakes falls by at least a factor of 100. The bit length of $N$ bounds the number of rounds to exact recovery on the good start.

After any estimate that satisfies the source, fix the active word and solve the remaining binary history by implications. Verify the entire target before returning any move. If this fails the reader may decline, since all source words agree on active bits under the promise. On success choose the first eligible pair and prohibit the setting with first bit opposite its recovered value and second bit equal to its recovered value. This preserves the verified solution. All loops and arithmetic are polynomial even off the promise.

The spectral step uses regularities of the **collection** of forbidden tuples. The reader need not show that another assignment is impossible. This is why the linear-budget lower bound does not prevent its use.

## Replay and exceptions

The [reader](../experiments/choosing_one_safe_pair_from_the_signed_occurrence_graph.py) and [checks](../experiments/testing_every_pair_of_a_uniquely_forced_balanced_formula.py) are signed at [bc45f0ecf](https://github.com/amcnamara/__research/commit/bc45f0ecf). The callback `decoded` takes chronological prohibitions in the indexing of the [deterministic caller](../experiments/keeping_one_solution_by_deleting_a_single_pair_pattern.py). The adapter `as_given` uses the same public recovery. The independent [finite-program caller](https://github.com/amcnamara/__research/commit/684911219) leaves the choice as a hypothesis on its actual live path. The reader here is a special-case algorithm, without a formal compilation into that machine.

```sh
python3 -B experiments/testing_every_pair_of_a_uniquely_forced_balanced_formula.py
python3 -B experiments/testing_every_pair_of_a_uniquely_forced_balanced_formula.py --arithmetic
```

The finite examples use smaller counts. Some use cyclic matchings and disjoint scope selection for reproducibility. They need not meet the asymptotic spectral gap, sparsity, noise or degree hypotheses. I checked actual behaviour separately.

* A first witness at twelve groups was insufficient evidence of forcing. Direct enumeration gave 22 words there and 23 at 24 groups. The initial attempt at making every partition simply by translating a triple through the multiples of three also admitted a colouring by residues on the two wrong colours. I replaced these partitions by shuffled ones on unused scopes in the small uniqueness tests.
* With 30 groups, the original placement and the edited one have **one** active solution each, by exhaustive search in 1,591 and 1,520 nodes respectively. At 36 groups the counts were one again in 1,146 and 1,090 nodes. One forbidden tuple per group scope sufficed to check the unit-propagation obstruction. Once any two group labels are chosen, every other group loses at most one colour. There are still at least two choices there and no further Boolean unit. The four settings of every cross-group indicator pair were tested this way, 15,660 or 22,680 trials respectively. The earlier [affine row reader](../experiments/choosing_a_pair_without_finding_a_propagation_witness.py) also declined on the tested histories. Assuming an odd number of true literals in every clause gave an inconsistent binary system.
* At 30 groups the signed target count was 1,152, with 1,110 active clauses and 3,276 retained prohibitions. At the first eligible pair $`(32,46)`$ or $`(9,25)`$ in one-based labels, all four true settings were forced on different sources. The history was literally identical on each signing, with equal literal counts on the sources. The reader made the appropriate checked choice in each case. The same test at 36 groups used $`(56,58)`$ or $`(12,29)`$. These tests were repeated after exchanging indicators on 28 or 30 rows while retaining all frequencies. The exact contrast equation then failed on 84 or 90 coordinates. At 30 groups the edited tests additionally recovered active values with empty history, with all dummy values forced the other way, and with each possible extra ban at the tested pair. Exactly the ban of the true setting destroyed the word. A further source clause negating three true indicators also destroyed it.
* At 489 groups, 28,322 targets and 82,032 retained prohibitions, no pair of groups occurred in two forbidden triples. Both signed readers returned checked targets, including after 394 changed rows spoiled 1,182 exact eigen-equations. Uniqueness is **not** asserted for these finite inputs. A timed preliminary solver check did not settle it. The cyclic monochromatic partitions here retain the residue alternative.
* In the arithmetic replay of the edited 30-group case, each sign gave 1,223,425 circuit bits and 3,886,845 matrix clauses including the paired additions. The first eligible pair was $`(32,46)`$ or $`(9,25)`$. The four earlier targets used no other true indicators. Every one lifted with a nonzero release and failed at zero. The recovered complete target lifted at zero with setting `11` in both. These are actual circuit assignments. The much larger physical incidence strip was not materialized for these sizes. The previous [raw checks](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#checks-on-the-decision) address its pair names separately.

The [Lean checks](../lean/SurvivingPairLabels.lean) at [97c63b833](https://github.com/amcnamara/__research/commit/97c63b833) cover the following claims.

* `SurvivingPairLabels.pair` gives extension of any two fixed group labels given the sparse ternary scopes, via Hall. `positive`, `absent` and `marginal` check the single-row weights. Coordinate relabelling gives each choice of the summed letter. The Python test checks all 729 row entries and every pair marginal in all directions.
* `active` reduces full uniqueness to uniqueness after choosing one true indicator per group. `mistake` and `correct` check the threshold and contraction given the indicated deterministic error and energy bounds.

Both runs were byte-identical from a clean signed archive. Ruff and Lean 4.19.0 at trust zero with warnings as errors passed, with at most `propext`, `Classical.choice` and `Quot.sound` on [mathlib c44e0c8ee](https://github.com/leanprover-community/mathlib4/commit/c44e0c8ee63ca166450922a373c7409c5d26b00b). The random construction, spectral estimates, history, cost, and use of the closure and strip results are handwritten.

**Scope of the change.** Finding a refutable pair by the specified tests fails uniformly even when every safe setting is impossible as an input and the source solution is forced. The occurrence reader supplies a genuine safe choice on this family, through arbitrary binary histories and bounded incidence changes. There is no proof of a deterministic polynomial choice at arbitrary live calls, and neither class objective changes.
