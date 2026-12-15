# Removing entanglement from a near-perfect common list

December 15, 2026. Family 885. Working argument for `removing-maximal-entanglement-near-perfect-quantum-xor-bias`.

## The comparison

Take a two-party quantum XOR game with Hermitian matrix $M$ of trace norm at most one. Use the notation of [Regev and Vidick](https://arxiv.org/pdf/1207.4939#page=7). The unentangled bias $\omega$ is the maximum score $`\mathrm{Tr}(M(A\otimes B))`$ of local Hermitian contractions. The maximally entangled bias $`\omega^{me}`$ allows a shared maximally entangled pair of arbitrary finite size. The common-list relaxation $`\omega^{nc}`$ is the maximum absolute score on tensors $`T=\sum_i X_i\otimes Y_i`$ satisfying

```math
 \sum_i X_i^*X_i,\qquad \sum_i X_iX_i^*,\qquad
 \sum_i Y_i^*Y_i,\qquad \sum_i Y_iY_i^*
 \quad\le I
 \qquad (1)
```

on the respective question spaces. In particular the **same** two lists must have all four bounds. Use the original trace normalization even as the dimensions change.

**Claim.** For every $`\varepsilon\gt0`$ there is $`\delta\gt0`$ independent of dimension and list length such that

```math
 \omega^{nc}(M)\ge1-\delta\quad\Longrightarrow\quad
 \omega(M)\ge1-\varepsilon .
 \qquad (2)
```

We give a terminating search for a sufficient rational $\delta$ at rational $\varepsilon$. No useful rate for that search is claimed. The comparison and [Lemma 4.16](https://arxiv.org/pdf/1207.4939#page=21) of Regev and Vidick give

```math
 \omega\le\omega^{me}\le\omega^{nc}.
```

Consequently the three values tend to one together. At bias one a fixed finite game has an actual unentangled perfect strategy by compactness of the local contraction balls.

This treats the remaining unentangled comparison in [the near-one question, pp. 7–8](https://arxiv.org/pdf/1207.4939#page=7). In [the earlier argument](near-perfect-quantum-xor-games-from-two-matrix-bounds.md) an extra entangled pair supplies synchronized matrix letters. Here we construct **two individual matrices on the original spaces**. It is important to retain the correction at `4fc467249` to the direction of the maximally entangled upper comparison. [Regev and Vidick, Claim 4.7](https://arxiv.org/pdf/1207.4939#page=15) give the scalar eigenbasis comparison with complex strategies. We will use its near-perfect version directly. [Theorem 1.3(3) of the strategy rounding comparison](https://arxiv.org/pdf/2203.02525#page=3) starts with an existing strategy on classical questions. The hypotheses here allow quantum questions and start with matrix lists alone. Neither the two-list relaxation nor arbitrary shared entanglement can replace (1), as witnessed by [Regev and Vidick's Example 4.13 and Theorem 1.2](https://arxiv.org/pdf/1207.4939#page=19). We make no priority claim.

## An input and a target

The main assertion below holds for any two unit vectors $\psi,\phi$ on the two question spaces and a third untouched space, even when the third space is large. Assume

```math
 \mathrm{Re}\langle\phi,T\psi\rangle\ge1-\delta.
 \qquad (3)
```

We will obtain single contractions $X,Y$ for which $`\mathrm{Re}\langle\phi,(X\otimes Y)\psi\rangle`$ tends to one with $\delta$ tending to zero. The assertion is uniform over these data.

Complete each list in (1) to exact row and column sums, pairing each added entry with zero in the opposite list. As [in the common-list completion](near-perfect-quantum-xor-games-from-two-matrix-bounds.md#common-lists-and-their-self-adjoint-completion), the two deficits on a side have equal trace. In their respective eigenbases use matrix units weighted by square roots of products of the two eigenvalues divided by that trace, omitting the addition if it is zero.

Temporarily double each local space with two flags 0 and 1. Put

```math
 \xi=(|00\rangle\psi+|11\rangle\phi)/\sqrt2,\qquad
 A_i=\begin{pmatrix}0&X_i^*\\[0pt]X_i&0\end{pmatrix},\quad
 B_i=\begin{pmatrix}0&Y_i^*\\[0pt]Y_i&0\end{pmatrix}.
```

Write $p,q$ for Alice's flag projections on 0 and 1, and $p',q'$ for Bob's. Suppress identity factors when local actions occur on the joint vector. The two lists satisfy

```math
 \begin{aligned}
 \sum_i A_i^2&=I,\qquad \sum_i B_i^2=I,\\[0pt]
 pA_i&=A_i q,\qquad p' B_i=B_iq',\\[0pt]
 \sum_i\|(A_i-B_i)\xi\|^2
 &=2-2\mathrm{Re}\langle\phi,T\psi\rangle\le2\delta .
 \end{aligned}
 \qquad (4)
```

The last line follows by evaluating the off-diagonal blocks and their adjoints. The flags themselves agree exactly on $\xi$. These are auxiliary spaces in a proof, not entanglement supplied to the final strategy.

## Bounded letters without a dimension assumption

We need a bounded number of bounded matrices at each fixed accuracy. A single Gaussian or signed sum can have a large norm or a large kernel. For independent uniform signs $\sigma_i$ form $`H=\sum_i\sigma_i A_i`$, $`J=\sum_i\sigma_i B_i`$. On Alice's side

```math
 \mathbb E H^2=I,\qquad
 \mathbb E H^4=2I+\sum_{ij} A_i A_j A_i A_j-2\sum_i A_i^4
 \le3I .
 \qquad (5)
```

Indeed the two noncrossing pair sums give $I$ each, and the diagonal terms have been counted three times. For the crossing sum use Cauchy–Schwarz on the arrays $`(A_i A_j v)_{ij}`$ and $`(A_j A_i v)_{ij}`$, each with squared norm $`\|v\|^2`$. The same holds for $J$.

At each integer $r\ge2$ clip eigenvalues to $[-r,r]$, denoting the operation by $c_r$. Use the contractions $`a=c_r(H)/r`$, $`b=c_r(J)/r`$. They are self-adjoint and exchange the two flags by oddness. Since $H,J$ act on different systems they commute. The scalar Lipschitz bound in their joint eigenbasis gives

```math
 \mathbb E\|(a-b)\xi\|^2\le 2\delta/r^2 .
```

Also $`S=r^2a^2`$ satisfies $`0\le I-\mathbb ES\le 3I/r^2`$, $`\mathbb ES^2\le3I`$, by (5) and $`0\le t^2-c_r(t)^2\le t^4/r^2`$. For $m=r^4$ independent draws,

```math
 \mathbb E\left\|\left(I-\frac{r^2}{m}\sum_{j=1}^m a_j^2\right)\xi\right\|^2
 \le 9/r^4+3/m=12/r^4.
```

Center first. Cross terms between different draws then average to zero, with no matrix commutation needed. By averaging and Markov's inequality choose the $m$ draws so that

```math
 \left\|\left(I-\frac{r^2}{m}\sum_{j=1}^m a_{rj}^2\right)\xi\right\|^2
 \le 48/r^4,\qquad
 \sum_{j=1}^m\|(a_{rj}-b_{rj})\xi\|^2\le 8r^2\delta .
 \qquad (6)
```

Both bad events have probability at most $1/4$ and a zero mean causes no problem. Choose a separate batch for each $r$. The bounds concern the fixed vector $\xi$, without a net over all question vectors.

## Passing to a trace and matching the flags

Take any sequence with $\delta$ tending to zero. Work first on Alice's side with the letters $p$ and $`a_{rj}`$ and the states given by $\xi$. Extract a diagonal subsequence on which all word moments converge. Write $\tau$ for the resulting positive normalized functional on the formal algebra of words in these countably many self-adjoint generators.

It is a trace. To move the leftmost generator of a word to its right end inside the expectation, replace that generator on the bra by its paired Bob letter, commute past the other Alice letters, then replace it again on the ket. The error is at most twice its discrepancy in norm on $\xi$. That tends to zero for each fixed generator by (6). In particular no error bound uniform on words of increasing length is assumed.

In the Hilbert space of this trace, multiplication by each generator is bounded by one because $`\tau(w^*a^2w)\le\tau(w^*w)`$ for polynomials $w$ and each generator $a$. Form the von Neumann algebra $\mathcal M$ generated by the left multiplications. It carries the faithful normal tracial state given by the unit vector of the trace representation. For detail, right multiplication by each letter is also bounded by traciality, giving commuting operators with the same cyclic vector. This makes the vector separating for $\mathcal M$. The vector state is normal and its trace identity extends first in one argument then the other by weak density. Polynomial identities such as $`p^2=p`$ and $`p a_{rj}=a_{rj}q`$ hold as operator identities, by the identities on the original matrices, with $q=I-p$.

Let $z$ be **any** central projection in $\mathcal M$. For each odd letter $a=a_{rj}$,

```math
 \tau(zp a^2)=\tau(a zq a)=\tau(zq a^2).
 \qquad (7)
```

The first equality uses $pa=aq$ and centrality, the second traciality. This is why matching just the ordinary traces of the two flags would be too weak. Sum (7) with weights $r^2/m$. By (6) the resulting square sum tends to identity in trace two-norm as $r$ tends to infinity. Cauchy–Schwarz against $zp$ and $zq$ shows $`\tau(zp)=\tau(zq)`$ for every such $z$.

By [Peterson, Theorem 5.1.10](https://math.vanderbilt.edu/peters10/teaching/spring2020/OperatorAlgebras.pdf#page=86), there is a central projection $z$ on which $p$ is subequivalent to $q$, with the reverse subequivalence on its complement. On each part the remaining projection has trace zero by (7) and the limit, hence vanishes by faithfulness. Adding the two partial isometries in the appropriate orientations gives $`v=qvp`$ with

```math
 v^*v=p,\qquad vv^*=q.
```

In particular for any $`\gamma>0`$ there is an ordinary polynomial $W=qwp$ in finitely many generators, with rational complex coefficients, such that

```math
 \tau\big((p-W^*W)^2\big)\lt\gamma .
 \qquad (8)
```

Indeed by [Kaplansky density, Theorem 3.6.4(ii)](https://math.vanderbilt.edu/peters10/teaching/spring2020/OperatorAlgebras.pdf#page=49), there are bounded polynomial approximations to $v$ in strong topology, hence in trace two-norm. Compress to the corner and approximate the coefficients. On bounded sets $`W\mapsto W^*W`$ is continuous in trace two-norm by traciality and the product inequality. This proves (8).

## Returning to physical local matrices

Choose such a fixed polynomial. Evaluate on Alice in the written order to give $W_A$. On Bob use the **opposite multiplication**, reversing every word including its flags with unchanged coefficients, giving $`W_B=p' W_B q'`$. To move a word on the ket from Alice to Bob, first move the rightmost letter on $\xi$, commute it to the left, then repeat with the shorter word. The error in norm is at most the sum of the individual discrepancies. This works also for the adjoint polynomials. For each fixed polynomial the two discrepancy norms therefore vanish along the subsequence.

Restore contraction bounds by

```math
 F(D)=2D(I+D^*D)^{-1}=2(I+DD^*)^{-1}D .
```

Both expressions are useful because multiplication reverses. On a singular value $s$ the new value is $`2s/(1+s^2)`$, at most one. Moreover

```math
 0\le 1-\left(\frac{2s}{1+s^2}\right)^2
 =\frac{(1-s^2)^2}{(1+s^2)^2}
 \le (1-s^2)^2 .
```

Thus, with $A=F(W_A)$ and $B=F(W_B)$,

```math
 \|A\xi\|^2\ge \tfrac12-\langle\xi,(p-W_A^*W_A)^2\xi\rangle,
 \qquad \|(A-B)\xi\|=o(1).
 \qquad (9)
```

The inequality uses singular values only on the input flag $p$. Its trace defect tends to the quantity in (8). For the norm limit both raw matrices have norm bounded by a constant depending only on the polynomial, such as the sum of absolute coefficients after expanding the flags. Approximate $`1/(1+s^2)`$ on that bounded interval by a real polynomial in $s^2$. Reversing the resulting words for the first expression of $F$ gives the second expression on Bob. First pass to the subsequence for this fixed polynomial, then send the uniform approximation error to zero.

Let $X$ be the 1,0 block of $A$ and $Y$ the **adjoint** of the 0,1 block of $B$. Then

```math
 \mathrm{Re}\langle\phi,(X\otimes Y)\psi\rangle
 =2\mathrm{Re}\langle B\xi,A\xi\rangle
 \ge 2\|A\xi\|^2-2\|(A-B)\xi\|.
 \qquad (10)
```

These contractions act on the original question spaces alone. Equations (8)–(10) give limiting lower bound $`1-2\gamma`$ for the best overlap along the subsequence. A sequence with a fixed gap for all contractions is therefore impossible. This proves the dimension-free implication under (3).

## Hermitian signs for the original game

Let $`b=\|M\|_1`$ and normalize to $M/b$ when $`b>0`$. Both biases scale by $b$. The normalized common-list bias is at least the original one and $b$ is at least the original bias by the row times column norm bound. For trace norm one let $\psi$ purify $`|M|`$, put $`\phi=\mathrm{sign}(M)\psi`$, using any unitary sign at zero, and take a common-list tensor with nonnegative real optimal score. One can rotate an overall phase to do this. Then (3) holds. We obtain local contractions with real score approaching one. By singular value decomposition each square contraction is a convex combination of unitaries, since each singular value is a mean of signs. Select one product of unitaries $U,V$ with at least the same real score.

Diagonalize $U,V$ locally, writing eigenvalues $`e^{i\alpha},e^{i\beta}`$ in a given product entry. Use that entry's diagonal weights of the two positive parts $M_+, M_-$ as masses on signs $s=+1,-1$ respectively. They sum to a probability distribution across entries and signs. The score is the mean of $`s\cos(\alpha+\beta)`$. Choose a common angle $\theta$ uniformly on the circle. Round to the local diagonal eigenvalues

```math
 \mathrm{sign}\cos(\alpha+\theta),\qquad
 \mathrm{sign}\cos(\beta-\theta).
```

Let $`d\in[0,\pi]`$ be the absolute principal argument of $`s e^{i(\alpha+\beta)}`$. The probability of a wrong product is $`d/\pi`$ by the two semicircles. The expected signed loss is therefore

```math
 2d/\pi\le 2\sin(d/2)=\sqrt{2(1-s\cos(\alpha+\beta))}.
```

By Cauchy–Schwarz, real score at least $1-\eta$ gives expected Hermitian score at least $`1-\sqrt{2\eta}`$. Fix an angle at least as good. The resulting Hermitian unitaries use no randomness or shared registers. Restoring the factor $b$ proves (2).

## A terminating search for a uniform sufficient gap

Here are details to make the compact argument effective without claiming a practical modulus. Take rational $`0\lt\varepsilon\le1`$ and put $`\gamma=\varepsilon^2/100`$. Enumerate all formal corners $W=qwp$ with rational complex coefficients, with $q=1-p$. At stage $n\ge2$ consider the first $n$ positions of the enumeration. Keep only candidates that use letters of index $r\le n$ with $`4\deg W\le2n`$. Every fixed candidate eventually stays in the finite set.

Consider all truncated functionals $L$ on words through length $2n$ in $p$ and the letters up to level $n$. Impose the following real algebraic tests, splitting complex equalities into real and imaginary parts.

* $`L(1)=1`$, conjugate symmetry under adjoint and $`|L(w)|\le1`$ for words.
* Nonnegativity on $`w^*w`$ and on $`w^*(1-a^2)w`$ for polynomial $w$ of degree at most $n$ and $n-1$ respectively, with $a$ any generator in the second test. These are finite matrix positivity tests.
* The projection and oddness identities for the generators, with arbitrary words on either side within the degree budget. Require $p$ and all $a_{rj}$ self-adjoint from the outset.
* For each generator $a$ and word $w$ with $`1+|w|\le2n`$, $`|L(aw-wa)|\le1/n`$. Also require the square defect in (6) for each $`2\le r\le n`$, evaluated as $L$ on the square of the displayed self-adjoint polynomial.

Ask whether **every** such functional has **some** eligible candidate with $`L((p-W^*W)^2)\lt\gamma`$. Decide the question by real quantifier elimination. The search stops. Otherwise take one counterexample at each stage and diagonalize on the bounded moments. Positivity and the contraction tests give exactly the bounded trace representation used above. Equations (7) and (8) give a fixed corner with strict slack, contradicting its failure at all sufficiently large stages.

To use this finite result let $n$ be the first successful stage. Choose $`\delta\le1/(32n^4)`$. The batches (6) make the discrepancy of each generator at most $`\sqrt8 n\sqrt\delta`$, giving the required cyclic error at most $1/n$. All other truncated conditions hold automatically. Thus some corner has the defect bound already on the physical state.

There is also an effective threshold for moving its rational transform to Bob. For each eligible corner take a rational $s\ge1$ bounding both raw operator norms, for instance by sums of absolute real and imaginary coefficients. Replace $F(D)$ temporarily by

```math
 \frac{2D}{1+s^2}
 \sum_{j=0}^k\left(\frac{s^2 I-D^*D}{1+s^2}\right)^j .
```

On singular values in $[0,s]$ the error is at most $`(s^2/(1+s^2))^{k+1}`$ since the exact transform has norm at most one. Choose $k$ making this less than $\gamma/4$. After substitution bound the sum of word lengths weighted by absolute coefficients by a rational $B\ge1$, common to the finitely many candidates. Reversing this polynomial gives the corresponding Bob polynomial. Reduce $\delta$ further so $`B\sqrt8 n\sqrt\delta\le\gamma/2`$ and $`\delta\le\varepsilon/2`$. Equation (10) now gives real score at least $`1-4\gamma`$. The final sign loss is at most $`\sqrt{8\gamma}\lt\varepsilon/2`$ and normalization costs at most $\varepsilon/2$. This constructs a sufficient positive rational threshold using finite tests only.

## Why a test of one linear combination is insufficient

The [six-dimensional check](../experiments/covering_both_flags_with_singular_sign_sums.py) uses a separate physical two-valued label and a three-dimensional space on each side. Before changing bases use the three matrices

```math
 S_j=|j\rangle\langle j+1|-|j+1\rangle\langle j|,
 \qquad X_j=Z\otimes i S_j/\sqrt2,\qquad Y_j=\overline{X_j}
```

with indices modulo three and $Z$ interchanging the labels. Every complex linear combination has a skew-symmetric three-dimensional factor and is singular. The sums of squares are identities. Let $v,w$ be the rank-three maximally entangled vectors on equal label zero and equal label one respectively. Take $`M=(|v\rangle\langle w|+|w\rangle\langle v|)/2`$. The common tensor exchanges $v,w$. The simple label interchange also gives an unentangled score of one. This last fact gives an independent positive control.

Each of the eight signed sums has physical rank four. Clipping at two preserves them. Sign averages recover the generators and $`\sum_j S_j S_{j+1} S_{j+2}=I`$. On the flagged lists the corresponding cyclic cubic, with coefficient $`2i\sqrt2`$, gives the full interchange on Alice. Reversal on Bob before taking the final adjoint yields score one. Keeping the same order instead gives minus one. Two independent complex changes of basis and then a one-sided phase perturbation of 0.2 radians give about 0.993356 and −0.993356 respectively. The commuting scalar tests also check the fourth moment, and 4,200 angles check the last loss bound. The controls demonstrate a failure of trying to find a nonsingular element of the linear span. They do not rule out polar completions chosen with further information.

[Lean 4.19](../lean/TracialFlagComparison.lean) at `8bc46a9d2` checks the central trace identity in a ring, the limiting equality of two weights given arbitrary scalar precision, the scalar fourth moment bound under its Cauchy hypothesis, clipping and the singular-value transform at trust level zero with standard axioms. The trace representation, finite comparison, search termination and sign construction are mathematical arguments. There is no class implication or historical priority claim.
