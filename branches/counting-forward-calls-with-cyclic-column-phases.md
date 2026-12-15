# Counting forward calls with cyclic column phases

**Result.** Let $d$ be a power of two, $`d\ge2`$, and $`m\ge1`$ a known integer. The oracle on the $d$ labels acts in place by

```math
 |i\rangle\ \longmapsto\ z_i|\pi(i)\rangle,\qquad z_i^m=1 .
```

The permutation and individual phases are hidden and fixed throughout. The task is to output $`j=\pi^{-1}(0)`$. The probability attainable using $Q$ controlled forward calls is of order

```math
 \min\!\left\{1,\frac{1+Q+Q^2/m}{d}\right\}.
 \qquad (1)
```

This holds in the worst case and for the mean with a uniform permutation and independent uniform $m$-th roots. The constants are absolute. Constant success costs order $`\min(d,\sqrt{md})`$. The result also prices one fresh signed verification after $Q$ training calls, **given the output image of the mark**. The final forward call is separate. No inverse or extra oracle labels are allowed. There is unrestricted auxiliary space. An explicit gate description giving the mark by equality test has no such lower bound.

[Holman, Ramachandran and Yirka, Theorem 2 and pages 4–5](https://arxiv.org/pdf/2504.03620v1#page=3) give a square-root algorithm without phases. Their shift can leave unknown phases on the unmarked branch. Applying the oracle $m$ times on copies of the same input and clearing $m-1$ equal outputs by XOR gives a plain in-place permutation. This would pay $m$ per step. Instead use a batch of order $m$, cancel the phase on a unique success and supply one **additional unsuccessful** output on that branch. The lower bound needs to control the interference when visit counts first return to zero modulo $m$.

## What the hint gives

Grant the [signed monitor](training-without-inverting-a-mixer-that-relabels-its-work.md#what-the-signed-monitor-enforces). The word is uniform with a phase determined by its ordered failure mask. The known word unitaries $A,B$ act at the marked and all other work inputs, respectively, followed by the in-place map. The image of the mark is given and relabeled to zero. Applying $B$ before the map and $`AB^\dagger`$ at output zero implements the signed oracle. Removing those known word gates implements the bare map. This uses a single forward call in either reduction, also with control.

Any permitted terminal attempt can succeed only on the marked work component. On all other labels, the two input aliases with equal reports cancel at the original signed verifier. Measuring the trained work before the final call therefore gives a guess at least as good. Conversely the known report phase $`\mathrm i^{t\oplus\sigma}`$ verifies with certainty at the marked input on either sign and with zero probability elsewhere. The verifier sums all outgoing work values. Hence a trained guess achieves its actual probability of correctness in one fresh trial. Charge every aborted branch as failure, or grant a dummy guess in an upper bound.

For $`Q\lt m`$ the exact optimum is $`\min(1,(Q+1)/d)`$ by the [unvisited-count argument](training-without-inverting-a-mixer-that-relabels-its-work.md#holding-the-marked-image-fixed). Indeed different visit counts cannot yet coincide modulo $m$. For all $Q$ this probability remains achievable by testing distinct labels in a randomly shifted cyclic ordering with a last untested guess.

## Replenish a batch with a miss

Write $p=1/d$, $q=1-p$, $`w=|j\rangle`$, and let $h$ be the uniform input. Write $`h=\sqrt p\,w+\sqrt q\,f`$. Use batch size $b$ and $`u=\sqrt{bp}`$. As in the [single-inverse construction](counting-scarce-inverse-calls-in-a-signed-work-search.md#reversing-one-trial-in-a-batch), keep a live blank and a nonblank register. This time there is no blank attenuation. Before any query apply the following contraction.

```math
 \begin{aligned}
 |\bot\rangle&\longmapsto h^{\otimes b},\\[0pt]
 v&\longmapsto b^{-1/2}\sum_{k=1}^b
 h^{\otimes(k-1)}\otimes (I-|h\rangle\langle h|)v\otimes h^{\otimes(b-k)} .
 \end{aligned}
```

The coherent tests for $h$ distinguish the all-parallel branch and the position of a single perpendicular entry. They erase the input type and position after the indicated projection, retaining only a success flag. Use powers of two for $b$ to prepare the uniform position exactly.

For each resulting address keep a basis copy and call the forward oracle once. Flag output zero. Reject more than one hit without measuring whether the remaining cases are zero or one. A single normalized miss is the fixed garbage state

```math
 F=(d-1)^{-1/2}\sum_{i\ne j} z_i |i,\pi(i)\rangle .
```

On no hit retain all $b$ misses and return blank. On a unique hit move that input copy to the live register and remove its known output zero. Its phase $`z_j`$ is still present. The saved position is uniform by symmetry of both input columns, with the other $b-1$ systems left in order. Erase the position in the uniform basis. Make $m-1$ controlled forward calls on fresh copies of the live label. Each output is known to be zero. This multiplies the phase by $`z_j^{m-1}`$, cancelling it exactly. Finally make a fresh copied uniform test on this branch, rejecting a hit. This fills the last garbage position with $F$ at amplitude cost $`\sqrt q`$. Both histories now leave the same tensor $`F^{\otimes b}`$. It may be discarded. The live register itself records the hit flag. At most $b+m$ slots were used.

On blank and $w$ the unnormalized live amplitudes therefore evolve by

```math
 \binom{x'}{y'}=q^{b/2}
 \begin{pmatrix}1&-u\\ u&1-u^2\end{pmatrix}
 \binom{x}{y}.
 \qquad (2)
```

Indeed $`(I-|h\rangle\langle h|)w=qw-\sqrt{pq}f`$. At a single hit from the second column, the case where the perpendicular entry hits contributes $q$ and each of the other $b-1$ positions contributes $-p$, after removing the common factor. This gives $1-bp$. The miss column and both blank coefficients follow by taking zero or one marked component from the product. The uniform hit position cannot be measured before the two contributing histories interfere.

Take $b$ the largest power of two at most $m$. When $`Q\lt2m`$ or $`u\gt1/16`$, the classical shifted strategy alone suffices up to constants. In the latter case $`m\gt d/256`$, so if $`Q\ge2m`$ that strategy already has constant success. Otherwise run

```math
 L=\left\lfloor\min\{Q/(2m),1/(16u)\}\right\rfloor
```

rounds from $(1,0)$. As long as $`\ell u\le1/16`$, $`x_\ell\ge1-2\ell u`$ and $`y_\ell\ge\ell u/2`$. Indeed the attenuation in (2) is at least $`q^b\ge1-u^2`$. Each live amplitude has magnitude at most one by contraction. While $`x\ge7/8`$ and $`y\ge0`$ the first coordinate loses at most $2u$ and the second increases by at least $u/2$. This proves the induction. The raw probability of a final nonblank result is at least $`L^2 b/(4d)`$, with the correct label on every such result. The floor costs at most a factor two since the minimum is at least one. This proves the lower estimate on attainable probability in (1). The remaining gates and memory are polynomial in $Q$, $`\log d`$, $`\log(m+1)`$ and the size of the signed trial.

## A comparison using two swaps from a common permutation

For the converse purify the training with controlled bypasses. Use the [frequency register construction](counting-scarce-inverse-calls-in-a-signed-work-search.md#a-bound-from-zero-frequency) with a change. Keep a residue $`c_i\in\mathbb Z/m\mathbb Z`$ for each input, initially zero. On active address $i$ raise $`c_i`$ by one modulo $m$, and move $i$ to $`\pi(i)`$. This is the Fourier representation of the uniform independent phase table held fixed for every call. Tracing out the register gives exactly the average over those tables. Histories reaching the same residues are added as amplitudes. Known operations never touch this register.

Sample a uniform center permutation $`\rho`$ and two independent uniform output labels $a,b$, allowing equality and zero. Write $`(0\,0)`$ for the identity. Compare

```math
 \pi=(0\,a)\rho,\qquad \pi'=(0\,b)\rho,\qquad
 j=\rho^{-1}(a),\qquad j'=\rho^{-1}(b),\qquad k=\rho^{-1}(0).
```

Each permutation is uniform. Given $`\pi'`$, the index $j$ is uniform since it is uniform even given $`\rho,b`$. The reverse holds as well. Given $`\pi`$, the label $a$ is still uniform and $`k=\pi^{-1}(a)`$ is uniform. Likewise for $`\pi'`$ and $b$. Each of $a,b$ is marginally uniform given either permutation.

Let $P$ project onto $`c_j=c_{j'}=0`$. Write $v,v'$ for the full residue-register computations under $`\pi,\pi'`$. With expectation over the common center and both swaps define

```math
 D=\max_{\rm times}\left(1-\Re\,\mathbb E\langle Pv,Pv'\rangle\right).
```

The deficit begins at zero and known gates leave it unchanged. At any time twice the deficit is the expected sum of $`\|Pv-Pv'\|^2`$ and the two squared norms outside $P$. By symmetry the expected mass on $`c_j\ne0`$ in $v$ is at most $D$. Also $`\mathbb E\|v-v'\|^2\le4D`$, by bounding the squared difference outside $P$ by twice the sum there. Therefore any address register on the first side has expected mass at $j$ at most

```math
 2/d+8D .
 \qquad (3)
```

For the second side its mass at that same address is at most $1/d$ by independence, then use the squared triangle bound. This applies to active queries and to the final guess.

### The part of a slot that can lower overlap

Let $`M_t`$ be the expected active input mass on address $j$ and residue $`c_j=0`$ before slot $t$, and $`M=\sum_t M_t`$. We prove

```math
 D\le 2\sqrt{M Q/d}+3Q/d .
 \qquad (4)
```

Only inputs in $`\{j,j',k\}`$ can contribute to a change. All other inputs are mapped identically, do not shift either projected residue, and occupy common outputs outside $`\{0,a,b\}`$. Bypasses also cancel. Decompose the inner product by the common input address before the call and by the common output address after the call.

* Before the call, the expected absolute contribution on input $j$ is at most $`\sqrt{M_t/d}`$ by Cauchy–Schwarz. The second side costs at most $1/d$ there and $P$ only reduces the first cost. Input $j'$ costs the same. Input $k$ costs at most $1/d$ since it is uniform given either permutation.
* After the call, outputs $a,b$ other than zero each cost at most $1/d$, by the same uniformity. In these estimates on absolute values use the union of distinct addresses. An upper bound may count coincidences several times.
* At output **zero** take the signed contribution. For a computation with permutation $`\eta`$ let $`R(\eta)`$ be its active output-zero vector just after the call, restricted **only** to $`c_{\eta^{-1}(0)}=0`$. In the inner product the two restrictions multiply to $P$, also when the marks agree. Given $`\rho`$, the mean contribution is exactly

```math
 \mathbb E_{a,b}\langle R((0\,a)\rho),R((0\,b)\rho)\rangle
 =\left\|\mathbb E_a R((0\,a)\rho)\right\|^2\ge0 .
```

This term cannot lower the expected real overlap even when two marked histories return to zero together. No projection at $k$ was inserted. Summing to the maximizing time and using Cauchy–Schwarz over slots proves (4).

Comparing just one neighboring transposition would not justify the last sign. The [star transposition spectrum, Arfaee and Nestoridi, Lemma 3.1](https://arxiv.org/pdf/2504.07918#page=7) allows negative eigenvalues. One concrete query example uses $m=3$ and three copies of the normalized antisymmetric state on $d$ address registers, each holding one of the $d$ basis labels. Call the forward map once per register. The resulting scalar is the cube of its determinant, hence the permutation sign. All frequencies are zero modulo three. The very last address is zero with probability $1/d$, so the mean arrival overlap with a single distinct transposition is $-1/d$. The pair from one center gives $`(1-2/d)^2/d`$. This example uses $3d$ calls and tests the sign step only.

### What it costs to leave zero repeatedly

For $`m\ge2`$ give the marked residue potential zero at zero and $m-c$ at each representative $`1\le c\lt m`$. It rises by $m-1$ at a marked call from zero and falls by one on every other marked call. Indeed the projected address branches have orthogonal outputs, and within one address the translation of residues is a bijection. Thus these are expectation identities even with interference inside each residue vector. The expected potential is between zero and $`(m-1)D`$ at every time. Its total decrease is at most $QD$ by the nonzero mass bound. Hence

```math
 M\le D\left(1+\frac{Q}{m-1}\right).
```

For $m=1$ use (3) directly, giving $`M\le Q(2/d+8D)`$. Set $`g=Q/d`$, $`x=D+g`$, $`A=(3+8Q/m)g`$. In either case $`Mg\le Ax`$. By (4),

```math
 x\le 2\sqrt{Ax}+4g\le x/2+2A+4g .
```

Thus $`D\le20g+32Qg/m`$. Apply (3) to the reported guess and cap its probability by one. This proves the converse in (1), first in the stated mean and then for a worst-case guarantee.

## Checks and scope

[The signed experiment](../experiments/counting_forward_calls_with_cyclic_column_phases.py) checked all input positions for 84 batches on the two literal sign orientations, including 72 with a positive multiple-hit loss. It contracted the retained copies, images and miss amplitudes for both live inputs and checked the raw final word at one, two and five rounds. The controlled lower-bound comparison matched direct enumeration of all phase tables on sizes three and four for orders one, two, three and five. It checked 11,388 paired slots with bypasses. Size three is a separate finite algebra test. [Lean](../lean/CyclicColumnPhases.lean) checks the conditional arrival square, telescoping inequality, scalar deficit estimate and one-step rotation bounds.

The experiment checked 2,255 schedules. For example with $d=16384$, $m=b=64$, sixteen rounds cost 2,048 forward slots. Equation (2) gives raw success $0.66596$ and discarded mass $0.03259$, with the rest blank. This longer schedule is numerical and goes beyond the short induction used to prove the order. It does not build the full tensor on that many addresses.

The hint is the receiving **image** of the special address. No further images are supplied. Individual phases need only satisfy the given exponent for the upper algorithm. The hard distribution uses the full uniform group of $m$-th roots, including roots of smaller order. Reading an explicit equality gate identifies the address outright, and the signed clauses alone identify the word. The result does not constrain those public operations or decide SAT.
