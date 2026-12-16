# Why a polynomial test can require several cliques at once

A parity of clique indicators can exclude **every single** clique we tried to insert in a graph programme. It admits simultaneous insertions. To exploit this, we need an error bound for monotone circuits accepting a clique on *each* of many graphs, even with no guarantee of acceptance on a single graph. This gives a stronger test for the [whole supported proof](which-shared-gates-meet-every-accepting-proof.md) in a shared circuit. It still leaves open the cost of finding such a proof without a restriction on how the conditions are described.

## What the circuit may use

Use the [independent graph inputs](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#a-common-distribution-on-actual-sat-inputs) on the original $`n=8\binom v3`$ signed SAT permissions. Recall the parameters
```math
t=\lceil(\ln v)^8\rceil,\quad k=\lfloor t^{1/4}\rfloor,\quad q=k-1,\quad
m=\binom t2,\qquad B=8\left\lfloor\frac{v-6}{16tq}\right\rfloor.
```
For $B$ disjoint graphs on $t$ vertices write $`\pi(z)`$ for the SAT permissions imposing $q$-colourability of every graph. Each edge adds the conflicts of all equal endpoint colours. Every permission is constant or one complemented edge bit. Thus $`\pi`$ reverses order. Let $`X=\pi(Z)`$ with $Z$ obtained from independent uniform vertex labels in $`\{1,\ldots,q\}`$, putting an edge exactly at unequal labels. Every sample is satisfiable.

Let $H$ be any subset of a binary affine subspace $A$ of the raw permissions. At every $`u\in H`$ suppose there is a polynomial $`p_u`$ of degree at most $`d\le B/64`$ on those permissions, with
```math
p_u(u)\ne 0,\qquad p_u(w)=0\quad(w\in A\setminus H).
```
Use a field of characteristic two. **If $A$ is the entire cube, any field works.** There is no limit on the number of polynomials and no need to compute them. For example on $A$ one can take a union of arbitrarily many nonzero sets of such polynomials, or use a product certifying failure of up to $d$ other binary affine tests by choosing one violated equation per test and multiplying the corresponding bits. The latter example uses the full budget if there are $d$ failures.

Let $M$ be any polynomial-size monotone circuit on the raw permissions. Suppose there are **no** satisfiable $x$ and unsatisfiable $`y\le x`$ in $H$ with $`M(y)=1`$. Then for all sufficiently large $v$
```math
\Pr[X\in H,\ M(X)=1]\ \le
\begin{cases}
\exp(-\Omega(B)), & A\text{ is the entire cube},\\[0pt]
\exp(-\Omega(B/(mq^2))), & \text{in general}.
\end{cases}
```
The first exponent has order $`v/(\ln v)^{10}`$, the second $`v/(\ln v)^{30}`$. This permits overlapping conditions and a separate monotone circuit per condition. It also applies to the [monotone circuit obtained by replacing supported names](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit) in an arbitrary signed circuit $C$. If no satisfiable input has a supported proof in $C$, the no-pair hypothesis holds for each such $`M_H`$ by [ordered transfer](../lean/UsingConstantSupportedGatesOnOneCell.lean). Thus the corresponding information lower bounds continue to hold for these larger sets $H$.

The support conclusion for an arbitrary circuit is about the original gates via $`M_H`$. An arbitrary implementation of a polynomial zero test need not exhibit any particular supported trace from its output value alone.

## A product bound allowing simultaneous cliques

Take $s$ graph blocks and a monotone circuit $F$ of size polynomial in $v$ on their edge bits. Assume $`0\le d\lt s`$. Whenever **any** $`d+1`$ blocks each contain a pure $k$-clique, with all other edges absent, $F$ returns one. Then
```math
\Pr[F(Z)=0]\le 4^{-(s-d)}.
```
This includes the case where every one-block test was inconclusive.

### Conditioning on rejection

Suppose rejection has larger probability. While some specification of the labels of $j$ remaining blocks has probability under rejection greater than $`4^j`$ times its product probability, fix those $j$ blocks to that specification. By conditional probability the rejection fraction among the remaining assignments increases by a factor greater than $`4^j`$. Fewer than $`s-d`$ blocks can be fixed. Thus more than $d$ remain, and under the resulting conditional rejection law every event on any $j$ remaining blocks has probability at most $`4^j`$ times its unconditional product probability. Sum the point bounds. This conclusion requires no independence after conditioning.

The [Lean argument](../lean/RestoringTheDensityOfRejectedColourings.lean) maximizes the same density ratio penalized by four for each fixed block. Substituting the fixed edge bits preserves the clique acceptance condition by monotonicity. Use the remaining blocks for both distributions below.

### The cost of a failed petal

Use clique terms labelled by sets of vertices with their block indices. A term asks for the clique edges *within* each block on its marked vertices. It ignores cross-block pairs. Delete any block singleton from the representation, including in a sunflower core, as it imposes no condition.

Take $`\ell=\lfloor\sqrt q/4\rfloor`$ and $`p=\lceil40\ell\ln t\rceil`$. Follow the [single-graph approximation](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#one-graph) using at most
```math
D=1+\sum_{i=2}^{\ell}i!(p-1)^i\ \le\ t^{(1/4+o(1))\ell}
```
terms per gate. At AND take unions of the two marked sets, dropping those larger than $`\ell`$. At OR take the union of families. Compress sunflowers with $p$ equal-size members to their core, normalizing singletons as above. The sunflower count depends on the total order of the terms, with no factor for the number of blocks.

For the positive test use independent uniform pure $k$-cliques on **all** remaining blocks. The circuit accepts. Since there are no block singletons, truth of both incoming terms requires every marked vertex to be in the sampled clique of its block. Oversized unions therefore cost at most $`D^2(k/t)^{\ell+1}`$ in false negatives per gate. No positive error is paid for compression.

For the negative test use the conditioned rejection law. False positives can only be introduced by compression. If a core holds and none of its petals completes a true term, each petal witnesses a same-label pair **within one block**, with at least one petal vertex. There are at most $`\binom\ell2`$ choices per petal. For a specified list of $p$ pairs, expose the core labels under the unconditional law. Each pair then requires a coincidence of probability $`1/q`$ using a fresh vertex. Petals are disjoint. The unconditional probability of all coincidences is $`q^{-p}`$. The coincidences concern at most $p$ blocks, even if the original terms met many more. Discard the other conditions and use the marginal bound. A single compression costs at most
```math
\left(\frac{4\binom\ell2}{q}\right)^p\le 2^{-p}.
```
This is the reason for specifying one failed pair rather than charging the support of the entire term.

There are at most $`2D+D^2`$ compressions per gate. Both summed errors tend to zero, even up to size $`t^{\ell/8}`$, which exceeds every polynomial in $v$ eventually. As before, an error at the output requires a local error somewhere, so each shared gate is charged once. The positive test forces a term at the output. Each retained term fails under the rejection law with probability at most $`4\binom\ell2/q\le1/8`$, by the one-block bound on each possible collision. This contradicts the false-positive estimate because the actual circuit always rejects there.

## Getting into the product bound

On a Boolean cube of $a$ bits, any nonzero polynomial function of degree at most $d$ is nonzero on at least $`2^{\max(0,a-d)}`$ points. In its multilinear form, split off the first bit. If the difference between the two slices vanishes, double the count from one slice. Otherwise the difference has degree at most $`d-1`$ and wherever it is nonzero at least one slice is nonzero. This proves the bound by induction. We use both the probability $`2^{-d}`$ and the presence of a second point when $`a=d+1`$. [KeepingASecondNonzeroEvaluation](../lean/KeepingASecondNonzeroEvaluation.lean) verifies both implications with the degree condition expressed through successive differences.

### Linear corrections

Pull $A$ back to $`LZ=b`$. If inconsistent the bound is immediate. Use the [private block equations](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#large-rank-is-already-rare) if the rank is at least $`B/32`$. The probability of entering $A$ is then at most $`\exp(-B/(32mq^2))`$.

Otherwise expose up to $`B/8`$ blocks until their present edges span every column on every unseen block. At each step choose an unseen block containing an unspanned column and specify such an edge before revealing the labels. If present, it raises the rank. Failure requires at least $`B/16`$ misses, and has probability at most $`2^{B/8}q^{-B/16}`$. Take $E$ to be all present edges of this first exposure. Denote by $`L(E)`$ the column sum. Work only with histories admitting a continuation in $A$, so $b$ is spanned. Choose a binary linear right inverse $R$ of $L$ on the attained span, with values supported on $E$, using a basis of present columns.

For any unseen graph list $z$, set the first exposed edges to the binary vector
```math
a(z)=E+R(b+L(E)+Lz).
```
This is always a subset of $E$. The corrected list is in the preimage of $A$. On an original sample meeting $A$ the correction vanishes, giving $`a(z)=E`$. In particular the affine map passes through the original sample, which an arbitrary choice of representatives might fail to do.

### Thinning to a positive reference input

Keep each unseen block independently with probability one half and empty the rest. Write $`z_J`$ for the retained edges, where $J$ indexes retained blocks. Correct the first exposure to $`a(z_J)`$. If originally $`X\in H`$, take the polynomial for that very point. On the retention bits, the corrected permissions are affine over characteristic two. When $A$ is the entire cube no corrections are needed and the permissions are constant, a retention bit or its complement over any field. Thus the composed polynomial has degree at most $d$ and is nonzero at full retention. With probability at least $`2^{-d}`$ we obtain
```math
x=\pi(a(z_J)\cup z_J)\in H.
```
The corrected input is satisfiable because it only removes edges of colourable graphs.

For the upper estimate, first expose the retention mask and the labels of the retained blocks after the first round. Test the last displayed membership using just that information. **Do not condition on the membership of the original full sample.** There are at least $`7B/8`$ retention coins. With probability at least $`1-\exp(-9B/128)`$ at least $`B/4`$ are dropped, by the elementary lower tail bound for fair coins. Indeed the mean number dropped exceeds $`B/4`$ by at least $`3B/16`$.

### Recovering a negative in the same set

On the dropped blocks run a second exposure from scratch for at most $`B/8`$ steps. It has the same failure bound. Let $D$ be its present edges, with a linear right inverse $S$ supported there. At least $`B/8`$ blocks remain unseen. Fix the entire history so far with $`x\in H`$ and successful counts. The labels on these last blocks are still independent and uniform.

Choose any $`d+1`$ of these blocks and a pure $k$-clique on each. Let $`K(w)`$ select the cliques indicated by the $`d+1`$ bits $w$. The correction now **adds** edges to the fixed reference list. Use
```math
y(w)=\pi\bigl(a(z_J)\cup z_J\cup S(LK(w))\cup K(w)\bigr).
```
All four sets are disjoint. The syndrome is $b$ and the permissions are affine in $w$ over the permitted field. At zero the input is $x$. Use the polynomial **for this new point**, with no obligation to reuse the one that justified thinning. Some nonzero $w$ keeps the polynomial nonzero. This gives $`y(w)\in H`$, unsatisfiable and at most $x$.

By the no-pair hypothesis $`M(y(w))=0`$. Adding all exposed edges of $`E,D`$ and using all $`d+1`$ cliques only decreases permissions. The dual monotone circuit on the unseen graphs
```math
F(z)=1-M\bigl(\pi(E\cup z_J\cup D\cup z)\bigr)
```
must therefore accept every such choice of simultaneous cliques. The product bound shows that $`M(X)=1`$ has conditional probability at most $`4^{-(B/8-d)}`$.

Combining the lower and upper estimates for the thinning event gives, at low rank,
```math
\Pr[X\in H,\ M(X)=1]\le
2^d\left(2\cdot 2^{B/8}q^{-B/16}+
\exp(-9B/128)+4^{-(B/8-d)}\right).
```
The first exposure failure is safely included inside the parentheses. With $`d\le B/64`$ this is exponentially small in $B$. Only the large-rank case loses the factor $`mq^2`$.

## Query cost of selecting a supported computation

Here is one consequence of the arbitrary-field case. A procedure queries the raw SAT bits $Q$ times by the usual quantum bit oracle, using arbitrary input-independent transformations between queries. Allow one final postselection flag followed by an arbitrary finite-outcome measurement choosing a classical label $j$. Require a nonzero flag probability on the sample inputs where conditional success is specified. There is no lower bound on that probability. The label may choose a different polynomial-size monotone circuit $`M_j`$ on **all original bits**, even bits the procedure never queried.

Write $`H_j`$ for the inputs permitting that flag and label with nonzero probability. Two applications of the same bound are useful.

* In the original proof question the goal is to select a label with $`M_{H_j}(X)=1`$, using the supported replacements in the fixed signed circuit. Assume that the original circuit has no supported proof at any satisfiable input.
* In a one-sided decision procedure the goal is $`M_j(X)=1`$. Require that no unsatisfiable input ever permits a label accepting it. This imposes the no-pair hypothesis for each label. It is stronger than a bounded error guarantee.

If the mean conditional success on the sample is bounded below by a positive constant, either task under its respective hypothesis requires
```math
Q=\Omega(B/\ln\ln v).
```
There is no bound on the number of labels. The guarantee concerns the cost of selecting which monotone computation to use. The selected computation itself is not charged for input queries.

To prove this, use unnormalized state vectors up to the flag projection, purifying auxiliary randomness and postponing measurements. Each amplitude is a complex multilinear polynomial of degree at most $Q$ on the Boolean cube, by induction on queries. For any permitted flag and label, some component after applying the square root of its measurement effect is nonzero. This is a polynomial witnessing membership in $`H_j`$ and vanishing outside it. If $`Q\le B/64`$, each label can therefore succeed on at most an $`\exp(-\Omega(B))`$ fraction of the sample inputs.

The states after the flag, restricted to graph inputs, lie in a common subspace of dimension at most
```math
D_Q=\sum_{i=0}^Q\binom{Bm}{i}.
```
Expand in the edge monomials after substituting the permissions. The coefficient vectors span all states, including the normalized nonzero ones. Compress the final measurement to this subspace. Each conditional outcome probability is bounded by the trace of its positive effect, and the traces sum to at most $`D_Q`$. Summing the success bounds weighted by these traces gives at most $`D_Q\exp(-\Omega(B))`$. For $`1\le Q\le cB/\ln\ln v`$, the logarithm of $`D_Q`$ is at most $`Q\ln(eBm/Q)`$, below the needed exponent for sufficiently small fixed $c$. Here $`m=O((\ln v)^{16})`$. Zero queries give dimension one. This proves the bound. It gives no conclusion about arbitrary polynomial-time computation, quantum or classical, or the external equality premise.

## Prior methods and checks

We grant the density restoration method in [Göös, Pitassi and Watson, `3.3 and Lemma 5](https://www.cs.memphis.edu/~twwtson1/papers/bpp.pdf#page=6), the preceding monotone approximation argument, the elementary minimum support of a Boolean cube polynomial, and the quantum polynomial and dimension methods. Compare [de Wolf, Theorem 2.3](https://homepages.cwi.nl/~rdewolf/publ/qc/nqj_final.pdf#page=7) on nondeterministic query complexity and [Farhi, Goldstone, Gutmann and Sipser, version 2, equations 7–10](https://arxiv.org/pdf/quant-ph/9901012v2#page=3) on distinguishing functions. We apply a trace bound to *overlapping* sets of successful answers even after normalizing on a rare flag. Searches included monotone direct product amplification, sunflower lifting, deficit and min-entropy partitions, nondeterministic polynomial degree, and postselection with monotone circuits. Priority for the combined argument remains open.

The [signed controls](../experiments/keeping_a_polynomial_condition_after_inserting_several_cliques.py) first aggregate all 6,561 cylinders on eight pairs of eleven-valued labels by their equality pattern. Fixing two pairs to agree raises the rejection fraction from $`771561/214358881`$ to $`771561/1771561`$. Every scored projection is checked.

On 132 SAT variables and 2,997,280 permissions use eleven four-vertex graph blocks. A rank-three condition is joined by a degree-seven binary polynomial. Multiply a marked deletion in the first correction set by one plus the parity of the eight full four-clique indicators in the final blocks. Each indicator uses one representative raw deletion per edge. The correction to the first block affects the mark. Of 1,024 retention masks, 512 succeed. The original sample and reference point with 284 and 92 required clauses are satisfiable. After the second correction all 255 nonempty clique masks give genuine unsatisfiable inputs, checked by Z3 4.15.4. Of these, 127 pass and 128 fail the extra condition. Every single insertion fails and every pair passes. This finite example tests the simultaneous choice, without claiming the asymptotic bound applies at this scale.

Both Lean modules replay at trust zero under Lean 4.19.0, reporting only `propext`, `Classical.choice` and `Quot.sound`. They cover the density selection and support induction, not the full product theorem, the circuit reduction, or the quantum argument.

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
git archive 168175853fe8fb60e842a3c091c67377fb3825da lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in RestoringTheDensityOfRejectedColourings KeepingASecondNonzeroEvaluation
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in keeping_a_polynomial_condition_after_inserting_several_cliques
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
