# Keeping a live prefix by testing the unfinished clauses

December 16, 2026 · FIND · family 947 · r1870

The [earlier compiled readers](how-one-earlier-signed-bit-can-choose-the-next-prohibition.md#uniform-attempts-on-unknown-clauses) lose every solution on a connected list of triples. I can preserve a solution on that entire family by running a linear calculation on the original clause indicators. It also covers arbitrary parity systems in any variable order. The calculation requires no names of checks or separating polynomials. It uses polynomial access to the actual signed packet. **It fails on other proper triples.** The first lost solution in one such test occurs at the third prohibition. FIND remains open.

## From a signed packet to the next reply

Use [the checked caller](what-a-single-safe-pair-reply-suffices-to-compute.md) from empty history with list cap one and peeling threshold zero. The only inputs to the [reader](../experiments/choosing_the_next_pair_from_unfinished_signed_clauses.py) are the public width, turn and reads of the prescribed signed packet. Write $`n,m,L`$ for the original variable, clause and literal counts. As before

```math
t=n+m+L+3,\qquad H=512t^2,\qquad D=t^2+t .
```

Recover $t$ from $H$. Use this path of sites, starting at zero in each indicated range of indices.

```math
D,0,D+1,1,\ldots,2D-1,D-1,2D,2D+1,\ldots,H-1 .
```

All labels $y$ off the first $D$ sites by **name** are zero. For edge $`i\to j`$ in path order forbid $`(1-y_i,y_j)`$, returning the pair and bits in increasing site order. Take $`y_0=0`$ also. Thus the first two replies, starting at turn zero, are always

```math
(0,D,0,1),\qquad(0,D+1,1,0).
```

On relevant turns from two through $`2D-1`$ read the previous printed data again. The last signed example still exists. The final two sites form a full pair and have never been touched. Use the [end address for literal membership](how-one-earlier-signed-bit-can-choose-the-next-prohibition.md#which-bit) at packed row $j$, signed literal $a$, and turn $u$. In the notation of [`End`](../experiments/reading_one_bit_from_the_current_signed_pair_bank.py), the address from the end is

```math
\begin{aligned}
r &= 2(H+|a|-1)+N[a\lt0],\\[2pt]
p &= 108(3kj+5+18r+1)+63,\\[2pt]
q &= 2(W+2u-p).
\end{aligned}
```

Here $`k,N,W`$ are fixed by the width. The queried value is precisely the indicator of $a$ in this packed row. Use the [source computation](../lean/ReadingOneSignedTrial.lean) and [bank suffix](../lean/SuffixOfTheSignedBank.lean).

Recover the raw clauses as follows, preserving order and repetitions. A first row containing both $1$ and $-1$ is the complementary filler, so the body is empty and $`n=t-3`$. Otherwise row zero is a negative unit with absolute index $`n+1`$. Search up to $t$. Read both signs of the first $n$ names in the first $`2t`$ rows, stopping at the filler. Each clause starts with two rows blank on these names. Its packed triples each have exactly one primary literal. Successive pairs of blanks handle empty clauses too. No other row can look like the filler. This recovers even the placement of the flags.

Run the test below on those clauses, checking any proposed answer against them. For a verified answer make a packed word $w$ with the [prefix OR flags](../lean/SafeFindPack.lean). Fill unused sites below $D$ with zeros and use

```math
y_i=w_i\oplus w_0\quad(0\le i\lt D).
```

The same prescription on every recomputation agrees with the first two replies. On failure use all zero labels. From turn $`2D`$ on there are only constant commands. The reader saves no private state between turns.

Every reply joins two flexible components of the relaxation and hence is legal, regardless of the clauses. At the end a word avoids the bans exactly when its differences with the labels are nondecreasing in path order. There is no full pair. For a verified $w$, extend with constant difference $`w_0`$ through every buffer and unused site. All prefixes preserve that solution. Even the fallback has a precise test, namely whether any one of these thresholds works. By [`Plan.called`, `Plan.exposure` and `Plan.settles`](../lean/ExecutingThePrescribedPairHistory.lean) the actual calls continue after a first loss and on dead inputs too. Every such execution takes $`H-1`$ replies. The final check by the caller is still required.


## What the linear calculation keeps

Fix a variable order, a field and a positive integer $d$. The programs use fields with two or three elements. At a cut after $i$ bits, $`v_j`$ is one if clause $j$ has no true assigned literal. The initial vector consists of ones. Use coordinates

```math
\rho_i(x)_A=\prod_{j\in A}v_j(x),\qquad |A|\le d,\qquad
M=\sum_{a=0}^{\min(d,m)}\binom ma .
```

Include the empty product. For the next variable and value $b$, let $`D_b`$ zero every coordinate touching any clause paid by the new literal. Let $`Q_b`$ select coordinates touching any clause which ends now and is not paid by that literal. Test these **before** applying $`D_b`$. Thus a failed closing clause is caught even on a product with a newly satisfied one. Empty clauses can return failure immediately.

There is a useful optional operation on a subspace $S$. Let $\pi$ project to degrees strictly below $d$, and let $`C_j`$ give the same coordinates with $j$ adjoined to each index set. Repeatedly replace $S$ by

```math
S\cap\bigcap_j C_j^{-1}(\pi S)
```

until stationary. Denote the result by $`B(S)`$. This gives the greatest stable subspace inside $S$, by monotonicity. A genuine evaluation vector present at any stage survives, since $`C_j\rho=v_j\pi\rho`$. Taking $B$ to be the identity also gives a sound, weaker test. The degree-one optimization checks only whether projection on the constant is nonzero. If zero, the contractions force the whole vector to vanish.

Run [the following passes](../experiments/sifting_live_prefixes_with_products_of_unfinished_clauses.py), with the cut index implicit on the two diagonal maps.

```math
\begin{aligned}
F_0&=\mathop{\mathrm{span}}\nolimits\{\mathbf 1\},\\[2pt]
F_{i+1}&=\sum_{b=0,1}D_b B(F_i\cap\ker Q_b),\\[2pt]
K_n&=F_n,\\[2pt]
U_{i,b}&=B(F_i\cap\ker Q_b\cap D_b^{-1} K_{i+1}),\\[2pt]
K_i&=U_{i,0}+U_{i,1}.
\end{aligned}
```

These are sums of subspaces. A child passes when the parent's vector belongs to $`U_{i,b}`$. Forward induction and then backward induction show that all prefixes and all next choices of each solution pass. Every $`F_i`$ lies in the span of the vectors of arbitrary prefixes of length $i$. At the end only the constant coordinate can be nonzero, since every clause closed somewhere.

There are two ways to use the passes.

* Try the first passing child and check the final word. Use this alone when passage implies extendibility.
* Keep actual prefixes, in lexical order, branching each through both passing choices. Insert their evaluation vectors in an initially empty basis at the next cut, keeping the first prefix for each rank increase. Use at most $M$ words. Run also in reverse order. At each cut try every retained prefix with every retained suffix. Disjoint unpaid singleton sets are exactly the condition for the concatenation to satisfy the clauses. If the empty prefix misses $`K_0`$, the corresponding list can start empty.

For this second rule I grant [Wahlström, arXiv 2306.03605v2, Lemma 4](https://arxiv.org/pdf/2306.03605#page=13), ordered representative sets for sieving polynomials. A linear functional taking a nonzero value on a candidate and vanishing on all earlier candidates forces insertion. The test needs no coefficients of the functional. For instance it suffices that along one solution, at each cut, a polynomial of degree at most $d$ in the mask bits distinguishes its prefix from all earlier passing prefixes. Induct from the root. A dictionary at one cut alone gives no guarantee about which candidates will be available at the next.

Each saturation takes at most $`M+1`$ rounds, each using $`O(m+1)`$ Gaussian eliminations on arrays with $`O(M)`$ rows and columns. Thus $`O((n+1)(m+1)M^4)`$ field operations suffice for the passes and basis updates. Joining costs $`O((n+1)tM^2)`$ more elementary tests with direct clause checks. These generous bounds also pay for building the maps. Decoding needs $`O(t(n+1))`$ bit requests per relevant turn. As in the [cost of scanning the tapes](how-one-earlier-signed-bit-can-choose-the-next-prohibition.md#cost-including-producing-the-schedule), even a separate scan per address and sequential access to every stored array use polynomial time for fixed field and cap. The [clocked caller](../lean/SafeFindBinary.lean) charges every preparation. On malformed widths, turns or decodings return a fixed default, limiting all work by a polynomial clock in packet length before parsing. Uniform finite-machine realization of these particular routines is a written simulation, outside the checked caller.


## A sufficient condition without supplied equations

For every prefix $x$ that has no completion suppose there exists a polynomial $P$ in the **full clause violation indicators**, of degree at most $d$ and with zero constant term, having the following two properties.

1. For **each** prefix of that length, evaluating $P$ gives the same answer on all completions of the bits, whether satisfying or not.
2. For $x$ this answer is nonzero.

Then a greedy walk suffices. A different $P$ may be used at every bad prefix. The reader does not obtain any of them.

To see this, multilinearize on Boolean masks and write $f$ for the resulting linear functional on terminal coordinates. For a suffix $z$ write $`D_z`$ for the product of its updates. Then $`f D_z`$ is independent of $z$ on the span of **all** prefix evaluations, by the first property. Under this hypothesis it vanishes on $`K_i`$. At the end this follows from the zero constant and the closing tests. For the backward step take $`u\in U_{i,b}`$. Evaluate with $b$ first, which does not change the answer. The image $`D_b u`$ is in $`K_{i+1}`$, and the independence hypothesis holds at that next cut because for each prefix at that cut we can prepend its last bit to both suffixes at the preceding cut. Extend this equality to the whole span by linearity. Apply induction there, and add the two branch conclusions. Thus no dead prefix can occur in $`K_i`$.

[`Unfinished.survives`, `exactChild` and `selects`](../lean/KeepingAPrefixThroughEveryLinearSplit.lean) check this argument for arbitrary linear updates, with hypotheses on the inclusion of allowed vectors in the prefix span, their next images, the terminal space, admission of genuine children and existence of tests. The subspace implementation, signed access and costs are separate. This result also works with no saturation.

**Hidden affine equations.** Over $`\mathbb F_2`$ suppose the common zeros of affine forms in the span of the nonempty products of violations through degree $d$ are exactly the solutions. A dead prefix makes this linear system inconsistent on the remaining bits. Row reduction gives a combination cancelling every remaining variable and evaluating to one on the fixed prefix. This is the required $P$. In particular a parity check printed as one clause per forbidden tuple has its affine error equal to the sum of those violation indicators. Exactly one fires on an error. Splitting any such clause on another bit into its two complementary extensions preserves this sum. Extra clauses following from the equations, duplicate rows and arbitrary interleavings need not be identified. Ordinary Gaussian elimination is already a bypass when the checks are known.

**The older connected loss.** In [that input](../experiments/hiding_the_forced_prefix_in_connected_ternary_clauses.py) the first quartet in a group gives by summation the error bit of the forced polarity of $`y_i`$. The second gives $`x_i+y_i`$ over the binary field. Thus either wrong primary value at these sites has a degree-one test, even when the other variable lies in the future. The only remaining constraints are all positive triples on the $z$ sites. A third zero has an already closed violation, another degree-one test. Every other partial assignment respecting the forced values extends by setting the remaining $z$ sites to one and taking the unused sites arbitrarily. This works in any order at every size.

On exactly the six previous tests from 12 through 32 groups [the new decoder](../experiments/recovering_the_forced_prefix_in_the_current_signed_call.py) chose the forced values and set precisely the first two $z$ sites to zero. At 32 groups the width is $`225684492800`$. The tested calls each decode $`6702694`$ addressed bits. Repeating on every relevant turn would request $`5909242744370372`$ bits, even before paying for the scans. The test replayed the early and late addresses and verified the packed witness. It did not perform that many recomputations.

## How much the passes themselves can miss

At $`d=m+1`$ the dictionary covers every mask monomial and $\pi$ keeps all of them. In the basis of all Boolean evaluation vectors each contraction is diagonal, with eigenvalue equal to the corresponding bit. The basis assertion follows by expanding point indicators. A stable subspace is spanned by the individual evaluations it contains, since products of these diagonal operators and their complements cut out a single point. Thus the passes track exactly the possible masks and those with a completion. This upper bound can be exponential.

On the seven triples

```math
123,\ 145,\ 167,\ 246,\ 257,\ 347,\ 356
```

print both signs, all literals in a row having the same sign. Omit the negative row on $123$. The five solutions have the first three bits one and at most one further one. At cap two the saturated branches gave exactly the extendible prefixes in every one of the $5040$ orders. At cap one none of the orders was exact and the forward basis failed to reach a word on $2064$. Without saturation, cap two was exact on only $144$ orders although the forward basis reached a word on all of them. Even all $`2^{13}`$ products with no saturation still let the first bit zero pass in order $`1,2,4,3,6,7,5`$. A linear preimage may contain a difference of parents with a common dead child. If both signs on the first triple are omitted, cap two with saturation is exact on $1584$ orders. Loss of exactness alone does not establish loss of a witness.

The positive result for one missing row composes. Projection to any fixed subset of clauses takes each computed space into the corresponding local space. This follows inductively for the forward and backward formulas. In the saturation step, each retained contraction uses only a retained index and commutes with projection. Thus the projected stable subspace is contained in the greatest local stable one. Irrelevant variable steps are harmless. Consequently take arbitrarily many copies with private first triples and arbitrary sharing among the other four positions across copies. Use distinct variables within each copy, permitting consistent variable complements. The forced values agree and the remaining restrictions are all downward closed in the common coordinates. Any prefix passing the global tests extends by using the forced values and the common zero on every remaining shared position. No copy list is input to the calculation.


## A loss in the signed history

In [the proper triple test](../experiments/losing_the_last_signed_solution_at_both_ends_of_a_clause_list.py) take four pigeons, three holes and one positive triple per pigeon. Each binary collision prohibition is expanded with both signs of one common fresh variable. Make one exception. For the first two pigeons in the first hole, replace that binary by its disjunction with each of seven marked literals separately. Four marks come first, three last. The marks in order require $`1,0,1,1,1,1,1`$. Between them put the indicators of the first two pigeons, the extra variable and the remaining indicators, in that order.

There are 20 variables and 45 proper triples. Every solution uses the exceptional collision, so all marks are forced. The other two pigeons use the other two holes bijectively. No extra placements are possible. This gives four words including the extra bit. A separate check enumerates the $`2^{13}`$ unmarked settings and solves all remaining units.

In each field at cap two with saturation, all eight patterns pass at the first three positions from either end. The first seven in lexical order are independent and the last is lost. Indeed each mark has a separate singleton reading and no clause touches two marks. Their evaluations span precisely the squarefree degrees through two. The same argument on the first four retains only words with at most two ones. Thus the required $1011$ is missing on the left and $111$ on the right. At every join at least one of those entire blocks has been processed. The reader finds no solution.

At $`H=21099008`$, $`D=41412`$, both fields give exactly these three commands.

```math
(0,41412,0,1),\quad (0,41413,1,0),\quad (1,41413,0,1).
```

The first site has to be one. The second command forces buffer $41413$ to one, leaving a solution. The third forbids precisely the required values since the second primary bit has to be zero. This is the first unsafe call. The eligibility of the pair never depended on the success of the search. With all marks but the first requiring zero the same schedule succeeds. Requiring both signs of the first mark instead of using the last leaves a dead input with the same width. Moving the unmarked sites first recovers actual words on both positive controls in both fields and leaves the dead one rejected. The exceptional collision also gives a direct elementary solution.

## Reproduction

Run from `experiments`.

```text
python3 sifting_live_prefixes_with_products_of_unfinished_clauses.py
python3 choosing_the_next_pair_from_unfinished_signed_clauses.py
python3 recovering_the_forced_prefix_in_the_current_signed_call.py
python3 losing_the_last_signed_solution_at_both_ends_of_a_clause_list.py
```

[The first regression](../experiments/sifting_live_prefixes_with_products_of_unfinished_clauses.py) also compares the passes with exhaustive verification on 560 arbitrary inputs. The [reader test](../experiments/choosing_the_next_pair_from_unfinished_signed_clauses.py) checks both fields on 210 more, including repetitions, tautologies and empty cases. It checks all path steps on its small controls, with the constant tail indicated by the formula for the edge. On larger controls it uses shared decodings and fresh scans at selected turns, and checks the threshold projections on all sites occurring in packed clauses. The connected test also covers 360 split parity systems. As in the [previous replay](how-one-earlier-signed-bit-can-choose-the-next-prohibition.md), the queried bits are interpreted by the checked layout. The huge inventory tapes are not materialized.

Use Lean 4.19 at trust zero with warnings as errors and the pinned Mathlib path on [`KeepingAPrefixThroughEveryLinearSplit.lean`](../lean/KeepingAPrefixThroughEveryLinearSplit.lean). The three printed declarations use `propext`, `Classical.choice` and `Quot.sound`. The application to polynomial coordinates and the finite comparisons are separate. This gives a sufficient condition on the raw clauses of the generated calls. The missing step is preserving one extension on **arbitrary** live inputs, including those with no short prefix test. Neither the examples nor the field comparison is a lower bound for such a reader.
