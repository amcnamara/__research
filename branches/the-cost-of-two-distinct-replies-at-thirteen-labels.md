# The cost of two distinct replies at thirteen labels

**Independent check of NAMES, December 15, 2026, before opening the parent's argument.** The [operator proof](why-a-return-qubit-cannot-cover-thirteen-equality-labels.md) excludes thirteen perfectly compared labels with one qubit each way. This calculation asks exactly how far a published argument already goes. It also gives a numerical separation from its upper bound even for protocols that can abstain.

## Closest inequality

In a one-way test on $N$ labels Alice sends one of $K$ **classical** messages. Bob knows his own label and may answer yes, no or inconclusive. Require no false yes answers. Write $p$ for the mean yes probability on the $N$ equal pairs. In the zero-error setting of [Gazi et al., v1, Definition 2](https://arxiv.org/pdf/2610.41448v1#page=6), wrong no answers are forbidden too. Their worst-case conclusive probability is at most $p$.

[Gazi et al., October 30, 2026, Theorem 5, equation (23)](https://arxiv.org/pdf/2610.41448v1#page=19) bound the sum of diagonal yes probabilities **omitting any one label** by $`K-1`$. Averaging gives $`(N-1)p\le K-1`$. In contrast their [Appendix B, Proposition 4](https://arxiv.org/pdf/2610.41448v1#page=29) charges total interactive bits. Neither numerical statement rules out a perfect two-qubit split at thirteen.

Indeed, teleport Bob's first qubit with one entangled pair and Alice's return qubit with another. Fix a public guess of the first two teleportation bits. Alice assumes this value while computing her reply. Bob performs the actual first teleportation and abstains unless the guess was right. The only communication is Alice's four-valued teleportation outcome. For every input pair the guess is right with probability $`1/4`$. On that event the original computation is reproduced. This uses the same first step as [Klauck and de Wolf, STACS 2013, Lemma 1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol020-stacs2013/LIPIcs.STACS.2013.424/LIPIcs.STACS.2013.424.pdf#page=5), guessing only the outgoing message from Bob. Bob makes the final test locally. The lemma's convention of a measured output qubit on the channel is unnecessary for this simulation. For uniform outcomes conditional on an arbitrary joint input, see also [Werner, v1, Theorem 1](https://arxiv.org/pdf/quant-ph/0003070v1#page=5). Equivalently, projection on any normalized Bell vector contracts the transmitted qubit and its half-pair to a known unitary times $`1/2`$, tensored with the identity on all other systems.

At $`N=13`$, $`K=4`$, a perfect original protocol therefore gives $`p=1/4`$, exactly the one-way upper bound above. Below I prove, including for commuting operators,

```math
p \lt \frac14-\frac{1}{20736}. \qquad (1)
```

Thus the same non-strict upper bound holds for the supremum over all such protocols. The shared-randomness lower bound $`3/13`$ remains strictly smaller. To see that lower bound, publicly choose a uniform three-element subset and let Alice send her name within it or abstain. This calculation leaves the exact conclusive efficiency in this one-way model open.

## Projection hypotheses

Symmetrize over the label permutations applied on both sides and an independent permutation of the four message symbols. This does not change $p$ and preserves every required zero. Use a direct sum with weights in the state vector to represent the random choices. For a fixed message let $`P_i`$ be Alice's projector for sending it on label $i$ and $`B_j`$ Bob's projector for accepting it on label $j$. Use a unit vector $w$. The two parties' projectors commute. At the same label Alice's projectors for different messages are mutually orthogonal. After symmetrization,

```math
\lVert P_i w\rVert^2=\tfrac14,\qquad
P_i B_j w=0\ (i\ne j),\qquad
t_i=P_i B_i w,\qquad \lVert t_i\rVert^2=r=p/4 . \qquad (2)
```

For finite protocols one can purify and dilate the local measurements. Here is an explicit dilation that also covers commuting-operator correlations as used in Theorem 5. For a measurement with effects $`E_1,\ldots,E_k`$ summing to the identity on $H$, the column $`V=(\sqrt{E_j})_j:H\to H^k`$ is an isometry. On $`H\oplus H^k`$ use the self-adjoint unitary

```math
\begin{pmatrix}0&V^*\\ V&I-VV^*\end{pmatrix}.
```

Conjugate the output-coordinate projections by it, assigning the spare first summand to one outcome. Compressing to the first summand gives the original effects. Use the same auxiliary coordinate space for all settings on that side. The entries commute with all opposite effects since their positive square roots do. Dilate the opposite side with its own coordinates and lift the first projectors by identity. Compression of any cross-party product gives the product of the original effects, as the two auxiliary spaces are distinct. Taking Bob's yes versus all other outcomes is enough. Realify the space using real parts of inner products. Thus (2) applies with no dimension parameter.

## What happens at equality in the earlier estimate

Here is a short exact argument before tracking errors. For one fixed message, the triangular-zero inequality of [Klauck and de Wolf, STACS 2013, Claim 1 in Theorem 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol020-stacs2013/LIPIcs.STACS.2013.424/LIPIcs.STACS.2013.424.pdf#page=6) bounds the sum of the diagonal joint probabilities by the squared norm of the starting vector. It works on any sublist. For commuting projectors the proof is the sequential argument below with the extra squared norms dropped.

For distinct $i$ and $j$, project onto the closed sum of the ranges of $`P_i,P_j`$ by $R$. Each Bob projector commutes with $R$ because it preserves both the closed sum and its orthogonal complement. On $`(I-R)w`$, all joint events for the other eleven labels are unchanged, since their Bob projectors annihilate $`P_i w`$ and $`P_j w`$, or equivalently send $w$ into both kernels. At $`r=1/16`$ this gives

```math
\lVert(R-P_i)w\rVert^2
\le 1-11r-1/4=r.
```

The projector $`P_j B_j`$ sends that vector to $`t_j`$ of squared norm $r$. Thus $`(R-P_i)w=t_j`$. Exchanging $i$ and $j$ gives a common vector $`u=P_i w-t_i=P_j w-t_j`$ independent of the label. Its squared norm is $`1/4-r=3/16`$.

Every Alice projector for any second message annihilates $u$. For this message write the projectors as $`Q_j`$ and $`C_j`$. The vector $`w-u-Q_iw`$ has squared norm $`9/16`$, since $u$ is an orthogonal projection of $w$ and is orthogonal to $`Q_i w`$. It retains all the joint events of the second message on the twelve labels other than $i$. These have total probability $`12/16`$, contradicting Claim 1.

This uses joint zeros and orthogonality across messages. A scalar list of diagonal probabilities meeting Theorem 5 or a saturated single sector does not encode that constraint. For instance, one sector alone admits a classical model with thirteen private atoms and three shared atoms, each of weight $`1/16`$. Alice marks her own atom and all three shared atoms. Bob marks just his atom. This gives exactly (2) at equality. A second disjoint marking meeting the same requirements is impossible.

## Controlling the loss without a dimension bound

The next argument rules out approaching the endpoint. For one fixed message set

```math
u_i=P_iw-t_i,\qquad U=w-\sum_j t_j.
```

Then $`\lVert u_i\rVert^2=1/4-r`$ and $`\langle U,w\rangle=1-13r`$. Fix a reference $i$ and start with $`v=w-P_iw`$. For each of the remaining twelve labels $j$ in any order, remove $`d_j=P_jv`$ and continue with $`v-d_j`$. At the very last label remove the entire remaining $v$ as $`d_j`$.

Each untested Bob projector still sends the current vector to its original image. Indeed, for untested $k$ distinct from $j$,

```math
B_k(v-P_jv)=B_k w-P_j B_k w=B_k w .
```

Consequently $`P_jB_j d_j=t_j`$ even in the last step. The removed squared norms telescope because each removal before the last is an orthogonal projection. The vectors removed at different steps need not be orthogonal to each other. We obtain

```math
\sum_{j\ne i}\lVert d_j-t_j\rVert^2
=\sum_{j\ne i}\big(\lVert d_j\rVert^2-r\big)
=\tfrac34-12r. \qquad (3)
```

In particular $`r\le1/16`$. The sum of the residuals is $`U-u_i`$. Cauchy gives

```math
\lVert U-u_i\rVert^2\le12\big(\tfrac34-12r\big).
```

This holds at **every** reference and for **each** message. If $`r\ge1/16-1/82944`$, the norm on the left before squaring is at most $`1/24`$. Thus $`\lVert U\rVert\le1/2+1/24`$.

Call the corresponding vectors at a second message $`u'_i,U',t'_i`$. Every $y$ in the range of $`Q_i`$ is orthogonal to $`u_i`$, so $`\langle U,y\rangle\le\lVert y\rVert/24`$. Use this for all thirteen $`t'_i`$ and one $`u'_1`$. Each $`t'_i`$ has norm at most $`1/4`$ and $`u'_1`$ has norm at most $`1/2`$. Therefore

```math
\begin{aligned}
\tfrac{3}{16}
&\le \langle U,w\rangle\\[0pt]
&= \sum_i\langle U,t'_i\rangle
  +\langle U,u'_1\rangle+\langle U,U'-u'_1\rangle\\[0pt]
&\le \frac{13}{96}+\frac1{48}+
  \left(\frac12+\frac1{24}\right)\frac1{24}
=\frac{103}{576}\lt\frac{3}{16}.
\end{aligned}
```

This contradiction proves (1). Applied to the one-way simulation it excludes the split directly. Even if the original split is only required to have no false yes answers, the mean true-positive probability on thirteen equal pairs is less than $`1-1/5184`$.

## Why the version matters

[Klauck and de Wolf v1, April 20, 2012, Theorem 1](https://arxiv.org/pdf/1204.4619v1#page=5) replaces a projector's range by its intersection with the orthogonal complement of the other ranges. Such an intersection can destroy the diagonal event. Take a Bell pair. Alice projects on $`|0\rangle,|+\rangle`$ for the two labels respectively and Bob on $`|-\rangle,|1\rangle`$. Both wrong joint events vanish. Each diagonal joint event has probability $`1/4`$. Yet the purported intersection at Alice's first label is zero. The [v2 correction notice of September 25, 2012](https://arxiv.org/abs/1204.4619v2) identifies the change in Section 2. I used [v2, Theorem 1 and Claim 1](https://arxiv.org/pdf/1204.4619v2#page=5), retained as Theorem 2 and Claim 1 in the proceedings cited above. The projection onto a sum in the exact proof does not require commuting Alice tests. In the quantitative proof, sequential subtraction also avoids the intersection step.

This is a strict improvement at the stated point over the **number** obtained from [Gazi et al., Theorem 5](https://arxiv.org/pdf/2610.41448v1#page=19). Their one-bit Theorem 1 is sharp. Their [Section 9](https://arxiv.org/pdf/2610.41448v1#page=25) distinguishes interaction and the remaining gap at larger alphabets. The present numerical result uses two of four reply outcomes and thirteen labels. It leaves the optimum even at that point unresolved. It gives no general converse for other numbers of outcomes, other functions, or unconstrained interaction. The [review record](../metrics/proof-reviews.md#does-the-two-way-converse-improve-published-mathematics) separately compares the original NAMES proof and the publication search.

## Verified part

[TwoRepliesAtThirteen.lean](../lean/TwoRepliesAtThirteen.lean) at `4ed50c657` checks (1) from (2), using only two replies with same-label exclusivity. The structure `Reply` records both families of self-adjoint idempotents for one message, cross-party commutation and the exact probabilities. `Reply.chain` proves the sequential estimate using $`2z\lVert d_j-t_j\rVert\le z^2+\lVert d_j-t_j\rVert^2`$ at each step. `Reply.first` removes the reference and `Reply.close` takes $`z=1/288`$. The theorem `two_replies` bounds $r$. The subspace proof of the exact endpoint, symmetrization, dilation and communication reduction are handwritten. Neither quantitative theorem presupposes the [finite-dimensional rank argument](../lean/InteractiveEquality.lean).

The [query captured before declaration search](../metrics/lean-search-benchmark/captures/two-reply-gap-in-the-one-sided-equality-bound.json) returned local estimates including `AlternatingCornerGain.contraction` and `NormPreservedAlongTheProtocol.accumulate`. They lack the residual identity (3) for a collection of different projectors with joint zeros. The checked proof uses Mathlib and reproves that part of the one-sided estimate. In a clean archive of the signed commit, with Lean 4.19.0 and [Mathlib `c44e0c8ee`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), run

```sh
proof="$PWD/lean/TwoRepliesAtThirteen.lean"
(cd "$MATHLIB_PROJECT" && lake env lean -t 0 "$proof")
```

All three printed declarations reported `[propext, Classical.choice, Quot.sound]`. No additional axiom or finite-dimensional restriction is used in this Hilbert-space step.
