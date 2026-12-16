# Supporting SAT proofs when each modular test accepts many residues

The previous [modular count argument](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md) used equations. Allowing each row to accept an arbitrary **set** of values breaks the underlying probability bound, already with three edge bits per row. We change the distribution of satisfiable inputs. A product of many independently perturbed colour graphs then works even with no limit on the number of rows.

The essential step is to find a restricted domain on which **every** row is automatic, even on graph inputs of probability zero. Restricting just the likely graphs would miss the unsatisfiable inputs needed for the accepting proof.

## Model and result

The SAT catalogue has $`n=8\binom v3`$ permissions, with zero requiring a clause. Use [the graph programme](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#a-common-distribution-on-actual-sat-inputs) on these exact inputs with
```math
t=\lceil(\ln v)^8\rceil,\quad k=\lfloor t^{1/4}\rfloor,\quad q=k-1,\quad
m=\binom t2,\qquad B=8\left\lfloor\frac{v-6}{16tq}\right\rfloor.
```
There are $B$ graphs with $m$ possible edges each. A permission of $`\pi(z)`$ is constant or the complement of a single edge bit. Satisfiability means all graphs are $q$-colourable. In each block label the vertices independently and uniformly with $q$ colours, allowing unused colours. Independently for every pair toss a coin of success probability $`1-1/q`$. Put in the edge if its colours differ **and** the coin succeeds. Blocks are independent. Write $`X=\pi(Z)`$ for the resulting positive input.

Fix a finite abelian group $P$ of order $h$ with $`2\le h\le q/4`$. A condition $A$ is any conjunction of rows
```math
\sum_j u_j a_{ij}\in E_i,\qquad a_{ij}\in P,\quad E_i\subseteq P
```
on all raw permissions $u$. Arbitrary signed constants can be absorbed into the sets. Include every system of generalized modular tests with common modulus $h$. A tuple of counts with any joint acceptance test is a single row in the corresponding product group, charging its order. A signed clause of width less than $h$ can test whether the number of its true literals is nonzero modulo $h$.

Use $`H=A`$ or any $`H\subseteq A`$ with a polynomial nonzero certificate of degree at most $d$ at every point relative to $A$. This means that for each $`u\in H`$ some polynomial on the raw bits is nonzero at $u$ and vanishes on $`A\setminus H`$, over any field. For $`H=A`$ take $`d=0`$.

Let $M$ be any polynomial-size monotone circuit in the raw permissions. Suppose no satisfiable $x$ and unsatisfiable $y$ in $H$ have $`y\le x`$ and $`M(y)=1`$. Define
```math
K=40 qh^2\ln(8Bmh),\qquad R=K(1+2\ln h),\qquad
\delta=\frac{1}{4h q^{h-1}}.
```
For every positive integer $j$ with
```math
Rj\ln h\le B/8,\qquad (d+1)h(1+j\ln h)\le B/16,
```
at sufficiently large $v$ under the fixed size bound,
```math
\Pr[X\in H,\ M(X)=1]\le e^{-\delta j}.
```

For fixed $h$ and $`H=A`$, the exponent is $`\Omega_h(v/(\ln v)^{11+2h})`$. Even with $`h\le (1/2-\eta)\ln v/\ln\ln v`$ for fixed $`0\lt\eta\lt1/2`$, we can attain an exponent at least $`v^{2\eta-o(1)}`$. These hold for **one common distribution** across all the conditions.

### What it costs in the original circuit

* An exact SAT circuit that is an OR of branches $`A_i\land M_i`$ as above needs at least $`\exp(\delta j)`$ branches. Even a smaller erroneous cover of all positive inputs must have the ordered pair on some branch. The proof is a union bound using the same sample. It does not depend on the number of shared gates between branches.
* For a smaller cover built from residue counters in the [specified binary implementation](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md#from-decisions-back-to-actual-proofs), there is a proof at $x$ with **at most $`1+h(h+1)`$ actual negative supporters**. Use $y$ above the accepted row tests. The proof of a test at $x$ may use a different accepted residue from its proof at $y$. Inside the counter, two disjoint lists of $h$ deletions of full variable triples give the same interval argument. For a group of order $h$, one of the $`h+1`$ partial sums repeats. Signals decoding acceptance from the final residue are covered too. This gives support in the actual circuit, with shared names counted once.
* For any signed polynomial circuit $C$ covering SAT, take $`M=M_H`$ from [ordered transfer](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#why-a-negative-gives-a-proof). Unless some positive has a whole proof supported by actual negatives, the probability bound holds simultaneously for all such $H$. Any rule for choosing a successful $H$ always must use at least $`\delta j/\ln 2`$ bits of mutual information about $X$, by the same event under independent marginals. Arbitrary internal functions do not yet supply a cheaper rule. Neither [SIZE](../OBLIGATIONS.md) nor the conditional objective changes.

## Why the previous sample fails

Without edge deletions there is a single allowed condition and monotone circuit with **no** accepted negative and acceptance probability tending to one. Impose membership in the image of $`\pi`$ by equality tests on all constant and repeated coordinates. In each graph require every triple to have a number of edges different from one, a test modulo four. Nonadjacency, allowing equality, is then transitive. Hence the graphs are complete multipartite, with no initial bound on the number of parts.

Use the monotone circuit to check that every vertex has degree at most $`t-\lfloor t/(q+1)\rfloor-1`$. This only needs threshold tests on the complementary edge permissions and has polynomial size by counting prefixes. Thus each part has more than $`t/(q+1)`$ vertices. There can be at most $q$ parts. No accepted input is negative.

On the previous sample the triple rows always hold. The chance any one colour class falls to size at most $`t/(q+1)`$ is at most $`\exp(-t/(2q(q+1)^2))`$ by the binomial lower tail bound. Multiplying by $Bq$ still gives a vanishing bound. This example explains why allowing sets of residues is a real change from equality.

## Nearly uniform sums from a condition on every quotient

After substituting $`\pi`$, each row is a linear form on edges, with its constant absorbed into its accepted set. At an intermediate step we may have fixed whole graph blocks to samples and required some vector of rows to attain a specified vector of values. Let $G$ be the subgroup generated by the edge coefficients of the remaining vector. All targets in this proof are adjusted by the fixed contributions. Write $`G_i`$ for the subgroup from block $i$. There are at most $Bm$ generators of orders dividing $h$, so $`\ln |G|\le Bm\ln h`$.

Call the list regular at level $K$ if for every proper subgroup $`U\lt G`$
```math
\#\{i:G_i\not\subseteq U\}\ \ge\ K\ln [G:U].
```
The trivial group qualifies. Under this condition the sample on all remaining blocks, **before conditioning on any target**, hits each value of $G$ with probability between $`3/(4|G|)`$ and $`5/(4|G|)`$.

To prove it write $`b_\chi`$ for the number of blocks where a character $\chi$ is nontrivial on $`G_i`$. In each such block choose one edge whose coefficient $c$ has $`\chi(c)\ne1`$. Apply the [four-entry estimate](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md#large-selection) with the edge coins fixed and the selected coin successful. Other coins do not change the mixed difference. The selected coin succeeds with probability at least one half, independently of the labels. The absolute expectation is at most
```math
1-\frac{1-\Re\chi(c)}{80q}
\le \exp(-\theta),\qquad \theta=\frac{1}{10 qh^2},
```
since $`1-\cos(2\pi/h)\ge 8/h^2`$. Thus character orthogonality bounds the relative error at every target by $`W(\theta)-1`$, where
```math
W(s)=\sum_{\chi}\exp(-s b_\chi).
```

### Controlling the whole character sum

Independently sample each **block index** with probability $`1-e^{-s}`$. Let $U$ be the subgroup generated by the sampled $`G_i`$. Exactly $`Y=[G:U]`$ characters are trivial on $U$, so $`W(s)=\mathbb E Y`$. For a realization, adjoining block $i$ kills at least half these characters whenever $`G_i\not\subseteq U`$. Sum the decreases over the possible single additions. The loss is at least $`(K/2)Y\ln Y`$. Its expectation is exactly $`-W'(s)`$, since a surviving character counts once per block on which it is nontrivial. By convexity
```math
-W'(s)\ge(K/2)\,W(s)\ln W(s),\qquad
\ln W(s)\le\exp(-Ks/2)\ln |G|.
```
For the second inequality differentiate $`\exp(Ks/2)\ln W(s)`$. These two implications are checked in [Lean](../lean/ExposingCharactersThroughEveryQuotient.lean), given the realization losses and the derivative identity. At $`s=\theta`$ the upper bound on the logarithm is at most $`Bm\ln h/(8Bmh)^2`$, giving the stated relative error. Counting the nontrivial characters separately using only a minimum support would lose a factor growing with the number of accumulated equations.

### Removing sparse directions

For any list, if a subgroup violates regularity, fix all blocks moving that quotient. The generated group shrinks from $G$ to a subgroup of $U$. At level $K$ the number of fixed blocks costs at most $K$ times the drop of the natural logarithm of the group order. Iterate until regular. The decision which blocks to fix uses just the coefficients. We will specify separately whether to expose random values there or to choose a particular attainable assignment.

## Adding one more modular question

Suppose the old list is regular at the stronger level $R$, with image group $G$ and attainable target $b$. Append a single row with values in $P$. The new group $`G'\subseteq G\times P`$ projects onto $G$. We claim that **each new value attainable over the full binary edge cube at the old target** has conditional probability at least $\delta$ under the sample given $b$.

Apply sparse removal at level $K$ to the new group. Let $`G_0`$ be the group remaining, and $D$ the set of block indices removed for this calculation. We have
```math
|D|\le K\ln [G':G_0].
```
Projection of $`G_0`$ onto $G$ is still surjective. Otherwise let $U$ be the projection and put $`a=\ln [G:U]\ge\ln2`$. All old blocks moving this quotient are in $D$. Consequently
```math
Ra\le |D|\le K(a+\ln h),
```
contrary to $`R=K(1+2\ln h)`$. It follows that $`|G'/G_0|\le h`$.

### Any attainable coset remains visible

Consider the increments in $`G'/G_0`$ from the edge bits in $D$. Mark coefficients one at a time, starting with the subset-sum set $`S=\{0\}`$. If an unmarked coefficient $c$ gives $`S+c\not\subseteq S`$, mark it and replace $S$ by $`S\cup(S+c)`$. Each step increases the size, so at most $`h-1`$ edges are marked. At the end every unmarked increment is a period of $S$, since translating preserves its size. Thus **whatever the other bits are**, any attainable coset can be made by a choice of the marked bits.

With probability at least $`1-(h-1)/q\ge1/2`$, all the marked edges have unequal endpoint labels. Condition on these labels and on the contributions of the unmarked bits. The marked coins are still independent. Every prescribed pattern on them occurs with probability at least $`q^{-(h-1)}`$. Hence each attainable coset has probability at least $`1/(2q^{h-1})`$. This step needs the new independent deletions.

Given such a coset, the remaining blocks are independent of the removed ones and attain the necessary correction with probability at least $`3/(4|G_0|)`$. The original target has probability at most $`5/(4|G|)`$. For an attainable joint value, division gives conditional probability at least
```math
\frac{3|G|}{10 q^{h-1}|G_0|}\ \ge\ \frac{1}{4h q^{h-1}}.
```
The removal here was only a proof of this conditional estimate. We have not committed to any values for its removed blocks.

## Extracting enough equalities

Assume the probability in the assertion exceeds $`e^{-\delta j}`$. Start with no fixed blocks or equalities. At a step keep a list of attained row equalities regular at level $R$. Track the conditional probability of $`X\in H,\ M(X)=1`$ given the fixed blocks and the equalities.

If some original row can fail on **any** binary assignment of the remaining edge bits satisfying the equalities, then the previous estimate gives failure probability at least $\delta$. The tracked event implies that row. Add one allowed value of the row as an equality, choosing a value that increases the conditional probability by a factor at least $`1/(1-\delta)`$. This is possible by averaging over the allowed values of positive conditional probability. The condition need not have the same relative frequency inside every new fibre.

Restore regularity at level $R$ on this enlarged list. This time fix actual sampled graphs in the removed blocks, choosing by averaging conditional on all current equalities so that the tracked probability does not decrease. There is a choice with attainable residual target. The remaining law is the independent product conditioned solely on the residual equalities. We do not require that our choices have high unconditional probability.

The process stops before $j$ additions, since $`j`$ gains would raise the conditional probability above one. Each added row increases the logarithm of the group order by at most $`\ln h`$, so all removals together fix at most $`Rj\ln h\le B/8`$ blocks. At termination **all** original allowed-set conditions hold throughout the residual equality fibre on the full binary edge cube.

Drop the conditioning on the residual target but keep the chosen blocks fixed. Regularity gives target probability at least $`3/(4h^j)`$. Hence under the remaining product the probability of hitting the target and the tracked event is greater than
```math
\frac34 h^{-j}e^{-\delta j}.
```
This lower bound pays for the equalities. There is no union bound over transcripts.

### Inserting the forbidden graphs

The group generated by the residual columns has exponent at most $h$ and size at most $`h^j`$. The [classical bound on zero sums](https://arxiv.org/pdf/2610.15102v1#page=2), equation (1.2), gives Davenport constant at most $`h(1+j\ln h)`$, also for the trivial group. Set $L$ to that constant multiplied by $`d+1`$, using the actual integer Davenport constant. Thus $`L\le B/16`$.

Apply [the two uses of disjoint zero sums](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md#preserving-both-conditions) on the unfixed blocks. On the residual fibre all of $A$ holds, so the polynomial certificates are valid both on deletions and on clique insertions. Retain fewer than $L$ blocks in addition to the fixed ones to reach a satisfiable $x$ in $H$ at the target. For each proposed retained index set, expose only those labels and coins. Any $L$ of the empty blocks supplied with pure $k$-cliques contain a nonempty subcollection whose insertion stays at the target and in $H$. Its negative input is at most $x$ and must have $M$ zero. By monotonicity the dual circuit on the remaining edge bits accepts all these simultaneous clique tests.

The [product estimate](why-a-polynomial-test-can-require-several-cliques-at-once.md#a-product-bound-allowing-simultaneous-cliques) still holds. Include the independent coins as part of each block when restoring the density of rejection. Each failed petal still has a missing edge with a fresh endpoint. Under the unconditioned product, given the core labels, the probability for each specified missing edge is now at most $`2/q`$. The edges are distinct between petals and use disjoint fresh endpoints. The cost per compression becomes
```math
\left(8\binom{\ell}{2}/q\right)^p\le 2^{-p},
\qquad \ell=\lfloor\sqrt q/4\rfloor.
```
A retained term fails on the conditional law with probability at most $`8\binom{\ell}{2}/q\le1/4`$, enough for the same contradiction. The positive test with pure cliques is unchanged. The rejection probability on $s$ unexposed blocks is therefore at most $`4^{-(s-L+1)}`$.

There are at least $`13B/16`$ unexposed blocks. Taking a union over at most $`2^B`$ retained index sets bounds the probability by $`2^{-B/2}`$. This contradicts the preceding lower bound since $`j\ln h\le B/(8R)`$ and $`\delta\lt\ln h`$. This completes the argument.

## Prior comparison and finite checks

[Chattopadhyay and Lovett, Theorem 3 and Lemma 9 in the full version](https://www.tcs.tifr.res.in/~arkadev/linear_composite_1-4-11_full.pdf#page=3) handle arbitrary fixed abelian groups in correlation bounds against a coprime count. Their simplification includes an exponentially sparse alternative under **uniform Boolean bits**. Here the edge bits even within one block depend on the labels. At the end all binary edges, including impossible colour samples, must obey the conditions. [Gowers and Karam, version one, Theorem 1.2](https://arxiv.org/pdf/2306.00747v1#page=3) gives internal approximation by boundedly many conditions on a product of a fixed subset of a prime field at fixed error. We need one exact restriction for a chosen subevent with error exponentially small in a growing parameter. The result here is not an internal approximation of the whole set by one short conjunction. Searches on linear systems over finite abelian groups, generalized modular circuits, internal approximation and restricted sumsets left priority for the present transfer open.

The [check](../experiments/deleting_independent_edges_before_asking_a_modular_question.py) gives two controls.

* Three colours on 90 vertices use 25,953,120 permissions, 117,480 triple tests and a minimum part size of 23. The old law passes with probability about 0.868. The new one passes with probability less than $`2^{-141}`$. Exact counts sum over the possible coarsenings of the original nonempty colour classes. A successful deletion can merge classes but cannot split one. All graph masks on five vertices and every deletion at every labelling verify the counting rule there. Reading back the signed clauses, Z3 checks the balanced three-part example and one deletion as positive, and a four-part example and an isolated four-clique as negative. Only the first passes both tests.
* Over residues modulo six, 48 blocks each contribute $`(a,a+2b)`$ from independent edge indicators on disjoint vertex pairs. One additional block contributes $`(0,3c)`$. With three colours each indicator has probability $`4/9`$. Exactly one nontrivial character sees only one block. Dropping it reduces the image order from 36 to 18 but keeps the full first projection. The program verifies the masses on both groups exactly and finds every conditional atom above one tenth. This is a finite check of the quotient calculation, without claiming the asymptotic sufficient threshold at 48 blocks.

Trust-zero Lean 4.19.0 reports only `propext`, `Classical.choice` and `Quot.sound` for the two analytic steps. The quotient construction, character estimates, sampling and circuit arguments remain handwritten.

```sh
set -eu -o pipefail
export PATH=$HOME/.elan/bin:$PATH ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
export LEAN_PATH=$(python3 - <<'PY'
from pathlib import Path
import subprocess
base=Path("../math").resolve()
deps=subprocess.check_output(["lake","env","printenv","LEAN_PATH"], cwd=base,text=True).strip().split(":")
print(":".join([str(base/p) for p in deps]))
PY
)
test "$(git -C ../math/.lake/packages/mathlib rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean --version
here=$(mktemp -d)
git archive 8fda377df93823b3992bd1a5b3078ad696a7f1d7 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in ExposingCharactersThroughEveryQuotient
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in deleting_independent_edges_before_asking_a_modular_question
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
