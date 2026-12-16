# When a modular count and a polynomial use different arithmetic

A quadratic test over five elements and a counter modulo six on the same SAT permissions can require **eighteen simultaneous graph changes**. The number is exact for the changes below. A single change, or even a single batch returning the counter to zero, gives the wrong decision. The [earlier method of two linear corrections](why-a-polynomial-test-can-require-several-cliques-at-once.md) uses the same characteristic for the correction and the polynomial.

Here we can use **any number of modular equalities**, including equations modulo a composite, together with a different polynomial at every successful point over any field. We also improve the information bound in the original binary case. The proof applies to the [actual supported signals](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit) of an arbitrary circuit. It does not show that every circuit has a sufficiently cheap choice.

## The test and the resulting bound

Use the same distribution $`X=\pi(Z)`$ on $`n=8\binom v3`$ permissions. Independently in each of $B$ blocks, label $t$ vertices uniformly with $q$ colours. Put in exactly those edges whose ends have different labels. Each permission is constant or the complement of one edge bit. Recall
```math
t=\lceil(\ln v)^8\rceil,\quad k=\lfloor t^{1/4}\rfloor,\quad q=k-1,\quad
B=8\left\lfloor\frac{v-6}{16tq}\right\rfloor.
```
Every sample is satisfiable, as is any list obtained by emptying blocks. Adding a $k$-clique to an empty block gives a genuine unsatisfiable input with smaller permissions.

Let $A$ on the original permissions $u$ be one aggregate equality
```math
\sum_j u_j a_j=b
```
in a finite abelian group of exponent at most $h$, with $`h\ge2`$. For example use a vector of arbitrarily many residues modulo six. Choose $`H\subseteq A`$. For every $`u\in H`$ require a polynomial $`p_u`$ of degree at most $d$ that is nonzero at $u$ and vanishes on $`A\setminus H`$. Even the field may depend on $u$. Take $`d+1\le B/16`$.

Let $M$ be any polynomial-size monotone circuit on the raw permissions. Suppose there is **no** pair of points $`x,y\in H`$ such that $x$ is satisfiable, $y$ is unsatisfiable, $`y\le x`$ and $`M(y)=1`$. Then, at all sufficiently large $v$ for the fixed size bound,
```math
\Pr[X\in H,\ M(X)=1]\le\exp\left(-\frac{B}{3200h(d+1)q}\right).
```
We use [Han and Zhang, Theorem 1.1, version one](https://arxiv.org/pdf/2610.15102v1#page=2) for the constant and the dependence on growing $h$. Using just the classical van Emde Boas and Kruyswijk bound displayed as (1.2) there gives the same conclusion with an extra factor $`1+\ln h`$ in the denominator. The main loss from the modulus occurs in the small subgroup step.

For an arbitrary signed shared circuit $C$ accepting all satisfiable inputs, use the monotone circuit $`M_H`$ that declares an original signal true for free when its **pruned** function is true throughout $H$, replaces remaining complemented inputs by zero and otherwise keeps the circuit. By [ordered transfer](../lean/UsingConstantSupportedGatesOnOneCell.lean), the pair would give an accepting proof at $x$ supported at every visited signal by actual negatives. In the absence of any such proof, the estimate holds simultaneously for every allowed $H$ with $`M=M_H`$. Choosing a successful condition for $X$ therefore requires
```math
\Omega\left(\frac{v}{h(d+1)(\ln v)^{12}}\right)
```
bits of mutual information, by the [two-marginal argument](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit). This charges the choice, even with unlimited preprocessing and arbitrarily overlapping conditions.

## One selected edge in each of several blocks

Substitute $`\pi`$ into the aggregate and absorb constants. Write $`c_e`$ for the resulting coefficient of edge $e$. Choose an inclusion-maximal sequence $`c_1,\ldots,c_r`$ from **distinct** blocks having no relation
```math
\sum_i\epsilon_i c_i=0,\qquad \epsilon_i\in\{-1,0,1\}
```
except the zero choice. This is dissociation with a restriction on the sources. It is enough to make a maximal choice. There is no optimization premise.

### Large selection

For a group character $`\chi`$ and one selected edge with coefficient $c$, condition on all vertex labels in its block except at its two endpoints. The aggregate in that block is a function of the form
```math
U(a)+V(b)+c[a\ne b].
```
For three distinct labels $`i,j,l`$, look at the four entries with rows $`i,j`$ and columns $`i,l`$. All four phases $`z_{00},z_{01},z_{10},z_{11}`$ have modulus one and
```math
z_{00}z_{11}/(z_{01}z_{10})=\chi(-c).
```
If $\mu$ is their mean, then $`16(1-|\mu|^2)`$ is the sum of the six squared distances. By the triangle inequality
```math
2(1-\Re\chi(c))=\left|z_{00}z_{11}-z_{01}z_{10}\right|^2
\le 2\left(|z_{00}-z_{10}|^2+|z_{11}-z_{01}|^2\right).
```
Thus $`1-|\mu|\ge (1-\Re\chi(c))/32`$. Pack $`\lfloor q/3\rfloor\ge q/5`$ rectangles by disjoint label triples. Averaging, including the unrestricted other entries and the previously fixed labels, bounds the absolute character expectation of this block by
```math
1-\alpha+\alpha\Re\chi(c),\qquad \alpha=1/(40q).
```
This bound holds even when the other edge coefficients generate the whole group.

Use independence across blocks and character orthogonality. The probability of any given total is at most the uniform average over all characters of
```math
\prod_{i=1}^r\left(1-\alpha+\frac{\alpha}{2}(\chi(c_i)+\chi(-c_i))\right).
```
Indeed the characters detecting equality to the given total have unit phases after translation, and the unselected blocks cost at most one. In this product only the constant choice can have nonzero average, by dissociation. The bound is $`(1-\alpha)^r`$ and proves the claim if $`r\ge B/(80h(d+1))`$. The dependence on $q$ cannot simply be removed from this estimate. With one independent coordinate per selected edge, all other coefficients zero, all those edges are present with probability $`(1-1/q)^r`$.

### Small selection

Otherwise fix the labels in those $r$ blocks. Do not condition on $H$. Every coefficient on every remaining block lies in the subgroup $G$ generated by the selected sequence. In fact it is a sum with coefficients $`0,\pm1`$, by maximality. The residual target may lie outside $G$, in which case there is nothing to prove.

Let $`D(G)`$ be the least positive integer such that every sequence of that length in $G$ contains a nonempty subsequence of sum zero, allowing repetitions. For the trivial group take $`D(G)=1`$. Otherwise, writing $e$ for its exponent, we have $`|G|\le e^r`$, so the cited estimate gives
```math
D(G)\lt 4.86e\frac{\ln|G|}{\ln e}\le 5hr.
```
In both cases $`L=(d+1)D(G)\le B/16`$.

## Preserving both conditions

Suppose we start in $H$ and specify $L$ possible changes, one per distinct remaining block. Partition the changes into $`d+1`$ batches of size $`D(G)`$. In each batch keep a nonempty sublist whose aggregate change vanishes. Toggle each kept sublist by one common bit. The aggregate is always correct. Each permission is constant, one toggle or its complement. Hence the certificate at the starting point becomes a polynomial of degree at most $d$ on $`d+1`$ bits over its own field. It is nonzero with no changes. By the [second evaluation lemma](../lean/KeepingASecondNonzeroEvaluation.lean), some nonempty choice of toggles keeps it nonzero. Thus a nonempty subset of the designated changes preserves $H$. The [Lean combination](../lean/SeveralZeroSumsAtDifferentCharacteristics.lean) takes the zero-sum bound and low degree on these disjoint switches as hypotheses.

Use this twice, in opposite directions.

1. For any sample in $H$, take a minimum list $J$ of remaining blocks to retain, emptying all others and keeping the $r$ fixed blocks. The resulting $x$ is in $H$. If $`|J|\ge L`$, the preceding argument at $x$ gives a further nonempty deletion, impossible. Hence $`|J|\lt L`$.
2. For the probability bound take a union over **all** such index sets, without conditioning on which one was selected. For each fixed $J$ expose only the labels on $J$ in addition to the initial $r$. Test $`x\in H`$ with the remaining blocks empty. If it passes, choose **any** $L$ of those empty blocks and any pure $k$-clique on each. Applying the argument to insertions gives a nonempty subset that keeps $H$. The resulting $y$ is unsatisfiable and $`y\le x`$, so $`M(y)=0`$.

Thus the dual monotone circuit $`F=1-M\circ\pi`$ with the first $`r+|J|`$ blocks fixed accepts the full insertion on the $L$ blocks by monotonicity. It is a monotone circuit in the remaining edges by De Morgan duality. With $`s=B-r-|J|\ge 7B/8`$, the [simultaneous clique bound](why-a-polynomial-test-can-require-several-cliques-at-once.md#a-product-bound-allowing-simultaneous-cliques) gives probability at most $`4^{-(s-L+1)}`$ of $`M(X)=1`$. The union costs at most $`2^B`$, so the total is at most $`2^{-5B/8}`$. This proves the estimate. In particular, even for the entire sample of graph labels there was no need to compute the correcting sublist.

### Improvement for binary equations

For the earlier binary aggregate and polynomials over characteristic two of degree $`d\le B/64`$, the loss of $`d+1`$ in the exponent can be avoided. Take the same maximal sequence. At $`r\ge B/64`$, use the character bound. Otherwise, after fixing those blocks, the remaining binary rank is at most $`r\lt B/64`$. Apply the [two linear corrections](why-a-polynomial-test-can-require-several-cliques-at-once.md#linear-corrections) there with the fixed blocks held constant. The original two budgets of $`B/8`$ observations still suffice. Even after the first budget there are at least $`B-B/64-B/8`$ retention coins, with mean deletions exceeding $`B/4`$ by at least $`B/6`$. The lower tail costs at most $`\exp(-B/18)`$. Dividing by the successful thinning probability $`2^{-d}`$ still leaves exponential decay in $B$. The second budget and the last $`B/8`$ fresh blocks are unchanged. This gives the information lower bound $`\Omega(v/(\ln v)^{12})`$ throughout that case, in place of the earlier power thirty.

## From decisions back to actual proofs

Consider a circuit formed by OR of branches, each an AND of arbitrary congruences modulo $h$ and a polynomial-size monotone circuit on the original inputs. Allow shared gates. The **decision** bound holds under this semantic description. With $`d=0`$, exact SAT requires at least $`\exp(B/(3200hq))`$ branches. Indeed no branch can accept any negative, and the branches must cover the positive distribution. A smaller cover, even an erroneous one, must have the ordered pair on one branch.

For the **proof** conclusion specify the implementation. Use binary ANDs to combine the equations. For each equation read one original permission at a time into a residue counter. At each step all its internal signals, including the intermediate binary gates and any duals, are functions of the preceding residue and the current permission. This includes the ordinary table of reachable residues with one multiplexer per new residue. No uncharged high fan-in gate is required.

At the common $x$ and $y$ supplied by the bound, use $y$ to support the selected branch, equation outputs, their conjunctions, the route up through OR and an accepting proof in the monotone circuit. This last proof also works at $x$. For the individual counter internals take proofs at $x$. If $`2h\le\binom v3`$, reserve two disjoint lists of $h$ distinct variable triples each. A deletion at a triple makes all eight of its permissions zero, always giving a genuine negative. For each visited counter signal choose the list avoiding its current permission. The $h$ deletions contribute $h$ changes to the preceding residue. Two of the $`h+1`$ partial sums agree. Deleting the intervening interval preserves both arguments of the signal. The same works for raw leaves, using an interval avoiding that leaf. Thus a **single pool of at most $`1+h(h+1)`$ negatives** supports the whole proof, regardless of row count. When two continuations meet at a shared gate take any one true continuation already supported there.

This last claim does not apply to arbitrary implementations of the same Boolean functions. Nor do the equalities alone stand for arbitrary sets of allowed residues. For example [Chattopadhyay and Wigderson, Lemma 2](https://www.math.ias.edu/files/Chatt_Linear.pdf#page=4) permits such sets for fixed square-free moduli with at most two prime factors in a correlation bound against **another modular count**, under uniform bits. Our samples have dependent permission bits and our comparator includes an arbitrary polynomial monotone circuit. Searches for generalized linear systems, modular circuit bounds, dissociated sets, Littlewood–Offord estimates and Davenport constants did not settle priority for this SAT transfer. The Fourier averaging is the elementary expansion of a product over a dissociated set.

There is a sharp reason to charge $h$. If $`h\gt n`$, every Hamming weight gives a separate congruence. On the layer of weight $w$, the complement of permission $i$ is the monotone test that at least $w$ of the other bits are one. Polynomial monotone threshold circuits then suffice to implement any polynomial signed Boolean circuit on each layer. Thus simply dropping the modulus cost here would require a general circuit lower bound.

## Checks on the original permissions

[The experiment](../experiments/meeting_a_modular_condition_and_a_polynomial_test_at_once.py) uses 35 blocks with four vertices and three colours, plus seven spare triples. This gives **113,578,080** permission inputs. Each block records one distinguished edge by a signed permission. Start with 17 tripartite graphs containing the distinguished edge and 18 empty graphs. For the aggregate count the present distinguished edges and require residue five modulo six. For the quadratic over five elements use
```math
(w-1)(w-2)\ne0,
```
where $w$ counts distinguished bits changed from the starting input. Both counts also take the selected bits of the spare triples, unchanged on the graph tests.

Removing any nonempty sublist of the first 17 graphs fails. The multiples six and twelve have residues one and two modulo five. Inserting a four-clique on any nonempty proper sublist of the 18 empty blocks fails for the same reason. All 18 together pass. This attains the simultaneous change bound for the specified blocks in both directions, since the cyclic group has Davenport constant six by partial sums and the sequence of five ones. It is not a minimum over arbitrary edits of permissions.

The test groups all $`2^{17}`$ and $`2^{18}`$ sublists by size. Reading the clauses back gives 446 required at the start and 1,094 at the end. Z3 checks the positive, the final negative, all 18 single insertions and the extra negatives. A signed circuit takes the counter branch together with a monotone requirement of the spare bits and adds its dual as the other branch of a tautology. Charging both polarities gives 2,794 binary gates. Of 2,771 names reachable from the root, 222 are visited even when following all true OR alternatives at the positive. Three negatives in the specified pool suffice for these, and no two in that pool do.

The same command checks the squared character estimate in integer arithmetic on every coefficient vector modulo six on four vertices. The largest atom among nonzero vectors is $`63/81`$. In a four-block example each block alone generates the entire group of four residues, so no private quotient survives the other blocks. Four marked edges still supply the coordinate vectors. The largest joint atom has mass $`203472/43046721`$.

Lean 4.19.0 at trust zero reports only `propext`, `Classical.choice` and `Quot.sound`. It verifies the low-degree second point and the simultaneous group changes given the sequence bound. The Davenport estimate, the Fourier and circuit arguments and the product bound remain outside Lean.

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
git archive 20e43781e654ba8f18a7359d36f3d9d67e6d59b3 lean experiments | tar xf - -C "$here"
cd "$here/lean"
export LEAN_PATH="$PWD:$LEAN_PATH"
for module in KeepingASecondNonzeroEvaluation SeveralZeroSumsAtDifferentCharacteristics
do
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
cd ../experiments
for program in meeting_a_modular_condition_and_a_polynomial_test_at_once
do
  /opt/homebrew/bin/python3 -B "$program.py"
done
```
