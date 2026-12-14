# One late parity of the cube with only local answers

[Messages after the question](the-entropy-of-the-messages-after-a-cubic-challenge.md) change the dependence on bias. A small coherent return branch attains the quadratic order for marginal entropy.

A fresh classical mask can replace the entire cubic output in a tape information test. Suppose the retained field input has min entropy $h$, the retention rate is $p$ and the correlation of the replies with the requested parity is $`\beta\gt0`$. For open flags, no communication and rank allowance $R$, the sum $`\Delta`$ of the input squared Schmidt tails satisfies

```math
 \Delta/p\ \ge\ \beta\big[h-O(\log(mR/(p\beta)))\big]-O(1).
```

Here $m$ counts sites. There is a version below with prechallenge communication, the actual occupied subspaces of quantum sends and guarded flags. The leading coefficient one is sharp. The measurement that answers one mask need never produce all output bits. In fact one family answers every mask exactly while any simultaneous local exclusive-or of answer strings has exponentially small success.

## What happens before and after the challenge

Start with a pure state on $`m\ge2`$ ordered sites, each with its local work. For every cut $j$ sum the squared Schmidt coefficients beyond the first $`R\ge1`$, giving $`\tau_j`$, and put $`\Delta=\sum_{j=1}^{m-1}\tau_j`$. All prior shared resources are included. Allow the physical [coherent continuation before a filter](what-crosses-a-cut-before-the-cubic-tape-is-read.md#model-and-price). Classical records, local flags and work have a common physical realization. In particular a record that will interfere again is still quantum.

Measure a binary flag $`Z_i`$ at each site. Form an input in $`K=\mathbb F_{2^b}`$ by the public rule

```math
 X_i=Z_i\left(d_i+\sum_{\ell\gt i}G_{i\ell}X_\ell\right),\qquad
 x=c+\sum_i k_i X_i .
```

The inner flag equation is binary. In the open case $`X_i=Z_i`$. The verifier knows these flags. It can keep an outcome $`\omega`$ with any probability $`f(\omega)\in[0,1]`$ fixed on the classical data, including correlated choices based on the whole flag string. Write $`v_\omega`$ for the unnormalized remaining work vector, purifying local discards. Thus $`p=\sum_\omega f(\omega)\|v_\omega\|^2`$, and $h$ uses the conditional law of $x$ given retention. Selection is diagonal on these records. It does not replace the work or reveal the flags to other sites.

After retention the verifier broadcasts an independent uniform binary linear functional $a$ on $K$. Each site receives the same mask and answers one bit using its own prechallenge information and quantum work. There are **no further messages**. The exclusive-or should equal $`a(x^3)`$. Write $`O_{a,\omega}`$ for the tensor product of the local signed answer observables, each a Hermitian contraction, and

```math
 C_\omega=\mathbb E_a(-1)^{a(x^3)}O_{a,\omega},\qquad
 p\beta=\sum_\omega f(\omega)
             \langle v_\omega,C_\omega v_\omega\rangle .
```

Thus success given retention is $`(1+\beta)/2`$. The stronger choice replacing each inner product by its absolute value also works. Use this latter choice in the proof. If only the signed bias is wanted, one may thin the absolute weights by a common factor to total $`p\beta`$.

[Adcock and Cleve, STACS Theorem 6](https://cs.uwaterloo.ca/~cleve/pubs/goldreich_levin_stacs.pdf#page=6) uses coherent inner-product queries, their inverses and equality queries. The [earlier parity extraction](reading-witnesses-from-random-guard-parity-tests.md) also runs a coherent comparison and its inverse. None of this access is required here. Distributing a coherent superposition of masks across cuts would itself need accounting. Grant [Tsirelson’s comparison in Cleve et al., v2 Theorem 4](https://arxiv.org/pdf/quant-ph/0404076v2#page=15) for bipartite exclusive-or games, and [Linden et al., v1 equations (1)–(2)](https://arxiv.org/pdf/quant-ph/0610097v1#page=1) for the nonlocal computation setting with uniform input shares. In this test the shares can be dependent and the residual quantum work can depend on both flags. The cut estimates handle these dependencies.

## A finite price

At each cut charge the earlier classical crossing record $`C_j^{\rm cl}`$, including routing. At record $u$, let $`q_j(u)`$ bound the sum of log dimensions of crossing quantum messages. Alternatively take log ranks of causally selected projectors on these wires and add the sum $B$ of their true unconditional discarded probabilities over all cuts and sends. Use the [actual-message hypotheses](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md#true-incoming-marginals) for this option. Without projection $`B=0`$.

Fix $`0\lt\zeta\lt1`$. If at cut $j$ the crossing guard vector $`t_j=G_{\le j,\gt j}X_{\gt j}`$ has at most $`D_j`$ possible values, use

```math
 r_{ju}=R\,2^{q_j(u)},\qquad
 \epsilon_{ju}=\frac{\zeta^4}{3(D_jr_{ju})^4}.
```

Use unit list weights and $`\epsilon=1`$ at empty cuts. Define $`\nu`$ on retained histories by weights $`f(\omega)|\langle v_\omega,C_\omega v_\omega\rangle|`$ normalized by their sum. Then $`H_\nu(x)\ge h+\log_2\beta`$, since each retained point gains a factor at most $`1/\beta`$.

There are endpoint cuts $`0\le I\lt J\le m`$ and a record $`P=(I,J,C_I^{\rm cl},C_J^{\rm cl},t_J)`$ for which

```math
\begin{aligned}
 \frac{\Delta+B}{p}
 &\ge\beta\left[
 H_\nu(x)-I_\nu(x;P)-1-
 \mathbb E_\nu\log_2\frac1{\epsilon_I\epsilon_J}\right]\\[0pt]
 &\quad -(m-1)\left(2\sqrt{\zeta/p}+\zeta/p\right).
 \qquad (1)
\end{aligned}
```

Here $`\epsilon_I,\epsilon_J`$ use the respective records. With open flags and no crossing messages the mutual information is at most $`\log_2\binom{m+1}2`$. Set $`\zeta=p/m^2`$ to obtain the initial bound. Classical information is charged under the law responsible for the correlation. A rare successful transcript can be expensive even if its unconditional information is low.

## A cut with light partial totals

Truncate the initial state at cut $j$ to rank $R$, with no normalization. Use the continuation and the chosen wire projections. At record $u$, grant the [rank calculation](what-crosses-a-cut-before-the-cubic-tape-is-read.md#proof-across-transcripts) and the [true send estimate](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md#true-incoming-marginals). The resulting vector $g$ including both sides' records and work has rank at most $`r_{ju}`$. Its blocks $`g_{j\omega}`$ are in the original work coordinates. The estimates give

```math
 \sum_\omega\|g_{j\omega}\|^2\le1,\qquad
 \sum_{j,\omega}\|v_\omega-g_{j\omega}\|^2\le\Delta+B .
```

Use the decomposition $`g=\sum_i \sigma_i l_i\otimes r_i`$ into orthonormal families with $`\sigma_i\ge0`$, and $`S=\sum_i\sigma_i`$. For left and right classical strings $`s,t`$ define weights

```math
 \alpha_s=S^{-1}\sum_i\sigma_i\|l_i(s)\|^2,\qquad
 \gamma_t=S^{-1}\sum_i\sigma_i\|r_i(t)\|^2 .
```

Each is a probability measure. For $`S=0`$ take zero weights. For a given permission $`t_j`$ list all prefix totals of weight greater than $`\epsilon_{ju}`$ under $`\alpha`$. Use the same $`\alpha`$ for every permission. List the suffix totals of weight greater than $`\epsilon_{ju}`$ under $`\gamma`$, ignoring permissions when forming that list. A miss means the actual prefix and suffix both fall outside their lists. Keep crossing records fixed in these weights. These tests apply to the true histories as well, including those of zero weight in the truncation.

Fix a permission and write $`a_s,b_t`$ for the partial field totals so $`x=a_s+b_t`$, including the constant on the left. Limit the right columns to the given permission. For any real weights $`|F_{st}|\le1`$ supported on misses in this slice and independent of the mask, set

```math
 M_\lambda(s,t)=\sqrt{\alpha_s\gamma_t}\,
 F_{st}(-1)^{\lambda((a_s+b_t)^3)} .
```

Expanding the fourth moment and averaging over uniform $`\lambda`$ keeps only rectangles with vanishing four-corner sum of cubes. This equals

```math
 (a_s+a_{s'})(b_t+b_{t'})(a_s+a_{s'}+b_t+b_{t'}).
```

Discard the bounded filter factors and push the two restricted measures to their partial totals. Both have mass at most one and atoms at most $`\epsilon_{ju}`$. Equal left totals cost at most $`\epsilon_{ju}`$. At distinct left totals and one fixed right value there are only two possible other right values. Thus

```math
 \mathbb E_\lambda\|M_\lambda\|_{\rm op}
 \le\left(\mathbb E_\lambda{\rm Tr}
 \big((M_\lambda M_\lambda^*)^2\big)\right)^{1/4}
 \le(3\epsilon_{ju})^{1/4}.
 \qquad (2)
```

[LateCubicParity.options and rectangle](../lean/LateCubicParity.lean) verify the field identity implication and the weighted bound, including subprobabilities.

For any local contractions $`A_s,B_t`$, the matrix of expectations in the blocks $`g(s,t)`$ factors as $`S^2\alpha_s\gamma_t`$ times inner products of vectors of norms at most one. Indeed the left array has entries

```math
 \sqrt{\sigma_i\sigma_k}\,
 \langle l_i(s),A_s l_k(s)\rangle .
```

Its squared norm is at most $`(S\alpha_s)^2`$, by Cauchy–Schwarz. Use the analogous right array and conjugate one side when expressing the sum as an inner product. Zero weights have zero contribution. The filtered signed sum at each mask therefore has magnitude at most $`S^2\|M_\lambda\|_{\rm op}`$, by applying the scalar matrix to these vectors weighted by $`\sqrt{\alpha_s}`$ and $`\sqrt{\gamma_t}`$. This even allows joint processing within either half. It requires the operator on each side to depend only on that side's data at fixed crossing record and challenge.

## Why only the double error pays

Apply (2) first to $`C_\omega`$, then to $`C_\omega^*C_\omega`$. For the second, expand with two independent masks $`a,a'`$. Their sum is uniform and the products of local contractions are still local contractions, even when the observables fail to commute. The norm comparison is pointwise in both masks before averaging over their sum. No experiment needs two measurements of the same state.

Use $`S^2\le r_{ju}\|g\|^2`$, sum over permissions, then over records. At cut $j$, for arbitrary fixed signs or real scalars $`|s_\omega|\le1`$, on the misses we get

```math
\begin{aligned}
 \left|\sum_{\rm miss} f(\omega)s_\omega
 \langle g_{j\omega},C_\omega g_{j\omega}\rangle\right|&\le\zeta,\\[0pt]
 \sum_{\rm miss} f(\omega)
 \|C_\omega g_{j\omega}\|^2&\le\zeta .
\end{aligned}
```

Write $`e=v-g`$ on each block. The identity

```math
 \langle v,Cv\rangle
 =\langle e,Ce\rangle+
 2\,{\rm Re}\langle v,Cg\rangle-\langle g,Cg\rangle
```

and Cauchy–Schwarz show that the absolute correlation mass on misses at this cut is at most

```math
 \sum_\omega\|v_\omega-g_{j\omega}\|^2+2\sqrt{p\zeta}+\zeta .
```

Choose the signs from the true block expectations after averaging over challenges. This choice is fixed in both moment calculations. Summing now pays $`\Delta+B`$ once. Estimating the mixed term using only the norm of the discarded vector would lose the linear dependence on $`\beta`$.

## Counting across the gap

Take the first positive cut $J$ with listed suffix and the last earlier cut $I$ with listed prefix. At the two ends the empty prefix and the empty suffix are always listed, each with weight one. The $`J-I-1`$ internal cuts are misses. At fixed $P$, choose one listed suffix total at $J$. For every distinct possible $x$ choose one realizing history and assign it to all prefix rows yielding its earlier listed total at its earlier permission. Each such label receives weight at least $`\epsilon_I`$ under the same earlier row measure. At a fixed row the $`J-I`$ gap bits and the later permission determine the earlier permission and the prefix flags by substitution. With the chosen suffix total there are at most $`2^{J-I}`$ distinct inputs. This is the [common prefix argument](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action) with an unrestricted field input in place of the graph label.

Summing over rows and at most $`1/\epsilon_J`$ suffix totals gives support at most $`2^{J-I}/(\epsilon_I\epsilon_J)`$. Bound conditional entropy by the mean log support, then use the expected number of misses under $`\nu`$. This proves (1).

## Perfect late answers and poor simultaneous readout

Take $`m=b+2`$. Use $b$ internal sites for the bits of uniform $x$ in a coherent superposition, and two additional endpoint sites. Let $`n=\lceil b/2\rceil`$, $`d=2^n`$. Write $`y=x^3`$ as binary strings $`u,v`$ of length $n$, padding the high end with one zero if needed. At those endpoints put

```math
 |\Phi_y\rangle=d^{-1/2}\sum_{i\in\mathbb F_2^n}
 (-1)^{v\cdot i}|i,i+u\rangle .
```

All flags are open. The two endpoint flags have zero input coefficient. For a given polynomial basis the state can be prepared by reversible field arithmetic on a uniform input, controlled displacements of maximally entangled pairs and erasure of the intermediate cube. This describes a charged input state. Each answer uses at most a linear number of single-qubit Pauli measurements and local parity operations. For a mask $`(r,s)`$ padded in the same order use the Hermitian Pauli $`P=i^{|r\wedge s|}X^s Z^r`$, where $i$ in the phase denotes the imaginary unit and the exponent counts shared ones. Measure $`P^{\mathsf T}`$ on the left and $P$ on the right. Their product on this state is $`(-1)^{r\cdot u+s\cdot v}`$, by commuting through the displacement of the right half. Internal answers are zero. Dephasing the endpoint words in the computational basis reduces this strategy's bias to $`2^{-\lfloor b/2\rfloor}`$. Only masks with no shift retain a diagonal term.

Now require each site to issue a whole string at once with no challenge, with the verifier taking the bitwise exclusive-or. On these same measured flags and work, allow public coins and local ancillas, with no additional shared entanglement. The chance of recovering $`x^3`$ is at most

```math
 \sqrt{3d/2^b}.
 \qquad (3)
```

Condition on the coins, including independent tapes for all internal sites. Their joint contribution is an affine function of $x$ since each sees one bit. The two endpoint sites would have to guess $`F(x)=x^3+Lx+c`$ using a separable measurement on the Bell state.

Grant [Nathanson, v2 Lemma 8](https://arxiv.org/pdf/quant-ph/0411110v2#page=7) for local discrimination of equiprobable maximally entangled words. There is an additional grouping here. For any positive separable effect $`E_z`$, its probability on any maximally entangled word is at most $`w_z=\min(1,{\rm Tr}(E_z)/d)`$ by the product-vector overlap and addition. Thus $`\sum_z w_z\le d`$. Put $`m_z=|F^{-1}(z)|`$. For each nonzero difference $u$, the equation $`F(x+u)=F(x)`$ is quadratic with leading coefficient $u$ and has at most two roots. Including equal pairs, $`\sum_z m_z^2\le3\cdot2^b-2`$. Cauchy–Schwarz on $`2^{-b}\sum_z m_z w_z`$ gives (3). This separation concerns local answer strings with the stated exclusive-or. The verifier, seeing all the input flags, could compute the cube itself.

## Sharpness and the time of selection

Activate the Bell construction with probability $`p\beta`$ in a coherent superposition with a product alternative. Give every site a local orthogonal tag for the two branches. Use a spare binary flag at the first endpoint for retention. It is one surely on the active branch, and one with probability $`p(1-\beta)/(1-p\beta)`$ on the product branch when present. Internal input bits on that branch are again uniform independent. Retain just when this flag is one. In the product alternative one site answers using a fresh fair coin and all others answer zero. Tag-controlled measurements yield exactly bias $`\beta`$ and $`h=b`$. The initial product alternative has squared overlap $`1-p\beta`$ with the input, so the rank-one tail on every cut is at most $`p\beta`$. Consequently $`\Delta/p\le(b+1)\beta`$, matching (1) to leading order at fixed positive bias and inverse-polynomial retention.

If selection can see the challenge, a product input suffices. Use a fair spare flag as the proposed answer and take the exclusive-or with zeros from all other sites. Keep exactly the runs where this flag equals the requested parity. Then $`p=1/2`$, bias is one and the public input and mask remain independent uniform even after selection. Here $`F_{st}`$ in (2) would vary with the mask. Testing only the marginals of the question and input misses this failure.

## Checks

[The replay](../experiments/a_late_cubic_parity_and_an_early_correlated_filter.py) tests the correlated filter $`f(i,j)=(1+((i+3j+ij)\bmod7))/7`$ on two uniformly indexed field alphabets. Its matrix has rank seven at widths three and five. After clearing the denominator and summing with counting measure on the four indices, the average fourth moments are $`491828`$ and $`36210301`$, exactly matching the surviving rectangles. A separate two-half test with complex work and all ordered mask pairs gives $`p=0.575010509`$, absolute correlation mass $`0.052798851`$, and at rank two the squared challenge norm $`0.073200148`$ and discarded mass $`0.030303030`$. The small cases check identities and norm bounds.

All $`279616`$ Bell input and mask pairs at widths three, five, seven and nine give correct late answers. The simultaneous bound at width nine is below $`0.434`$. At width three the largest squared-fiber sum over all $`512`$ linear corrections is $`20`$. At $`b=4097`$, $`R=1`$, $`p=1/36`$ and $`\beta=2/5`$, use $`\zeta=p/m^2`$ and $`\epsilon=2^{-122}`$ on every internal cut. This smaller list threshold still gives the two moment bounds. Equation (1) gives $`\Delta/p\gt1527`$, compared with the construction's $`1639.2`$.

Lean 4.19 checks the rectangle step at trust zero with the standard axioms. The operator, entropy and readout arguments remain mathematical proofs. The result prices a distributed response to a fresh question. It does not impose such an output requirement on a general witness search.
