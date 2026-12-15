# When two players disagree about the phase of a Bell question

December 15, 2026. Family 885. Independent check of [the coherent position strategy](playing-two-maximally-entangled-questions-from-short-gates.md) at `ded8fbe8a`. This is a tool for two short unitary gate lists. It leaves the class question unchanged.

## What the players actually read

Keep the original $m$ positions, $B$ equal bins on a turn, and a common uniform offset among $R$ multiples of $`1/(BR)`$ starting at zero. All three counts are powers of two with $`B\ge 2`$. Require every reported bin to equal the true one with joint probability at least $`1-\tau`$. A Fourier register of size $W$ suffices with

```math
 W\ge 8Bm/\tau,\qquad R\ge 8m/\tau .                         \qquad (1)
```

Round each up to the next power of two. This replaces the sufficient order $`BRm/\tau`$ in the earlier argument. The two orders in (1) are necessary up to absolute constants for the particular requirement of recovering **every** bin from phase probes, with the restrictions below. One may tolerate more error for a score guarantee.

The comparison with [Anshu, Jain and Warsi, v4, pp. 7–10](https://arxiv.org/pdf/1702.02396v4#page=7) fixes what to retain. Their published redistribution construction decodes a position coherently. Here that register itself carries a new pair of questions. Reading the position early would destroy its signal.

Write $`U=Q_0^\dagger Q_1`$ for the relative unitary on Alice after cancelling the first gate list. Let $D$ be the local dimension of a slot, and $`a_k`$ the real normalized amplitudes of a Fourier control. The matrix left on one slot after report $h$ is

```math
 K_h(U)=W^{-1/2}\sum_{k=0}^{W-1} a_k e^{-2\pi i kh/W}U^k .
```

Bob uses $`U^{\mathsf T}`$, implemented by reversing the order and transposing each gate. Equivalently conjugate the gates and reflect the Fourier outcome before binning. Let $`A_x`$ and $`B_y`$ be the tensor products of these report matrices at the two local **raw** lists $`x,y`$. In the computational basis the joint amplitude matrix at matched position $r$ is

```math
 T_r=A_x P_r (V\otimes I)P_r^{\mathsf T} B_y^{\mathsf T}/\sqrt{mD^m},\space
 \qquad V\in\{I,U\}.
```

Here $`P_r`$ swaps the first slot with slot $r$. In particular the final transpose comes from viewing a bipartite vector as a matrix. For a tuple $j$ of eigenindices let $`p_x(j)`$ be the product of the probabilities of $x$ conditional on those indices. With $`d_\ell`$ equal to one or the corresponding eigenvalue, respectively, simultaneous diagonalization gives

```math
 G_{rs}(x,y)=\mathrm{Tr}(T_r^\dagger T_s)\space
 =\frac{1}{mD^m}\sum_j p_x(j)p_y(j)\overline{d_{j_r}}d_{j_s}.
```

A wrong conjugation without reflecting the angle changes the second probability law. Repeated eigenvalues require no extra terms since the trace uses an orthonormal basis. The actual contribution is $`\sum_{rs}G_{rs}X_{rs}(x)Y_{rs}(y)`$ for position observables $`X,Y`$. With further prior registers replace the product by its matrix element in that prior. Requiring $`x=y`$ here can miss most of the bias. All diagonal entries of $G$ agree between questions, so complete position dephasing gives zero bias for the procedure discarding the slots. Scaling all off-diagonal entries by a survival probability scales its bias by that probability.

[The direct contraction](../experiments/checking_the_phase_reports_of_two_bell_questions.py) starts with two complex $4$-dimensional gate matrices, two positions and turns $`0.03,0.03,0.41,0.78`$. It applies the report matrices before taking a trace. At $`W=B=8`$ and zero shift each of the $`4096`$ report pairs agrees with the spectral formula within $`2\cdot10^{-14}`$ per entry. Test the flat sign strategy with off-diagonal entries cancelling the phase of $`1-\bar z_0 z_1`$ at the reported centers, using phase one on a tie. Alice can take the entire correction, or each side can take its own principal half angle.

| Uniform Fourier input | Bias | Contribution from unequal reports |
| --- | ---: | ---: |
| Alice corrects | 0.486383221 | 0.255687216 |
| Both correct half | 0.502744728 | 0.272048724 |
| Both correct half, Bob omits the angle reflection after conjugating | 0.429904670 | 0.421686539 |

The mean flat value on the true two-slot lists is $`0.523940145`$. Simply scoring Alice's reported spectrum as exact predicts $`0.557532741`$. These deliberately coarse trials are outside (1). On the event of correct binning both use a common list, and the earlier optimization, local erasure and score transfer apply unchanged. On its complement each returns a sign on its own data. This event costs at most twice its probability in the bias.

## A finite window and a common shift

Use [Cleve et al., v1, equation (5.3)](https://arxiv.org/pdf/quant-ph/9708016v1#page=11) for the Fourier convention. [Berry and Wiseman, v2, equations (7)–(10)](https://arxiv.org/pdf/quant-ph/0009117v2#page=2) optimize the first circular moment in interferometry with a sine profile. These are published comparisons. A discrete output grid has an extra wrap term. The [Jackson estimate](which-traces-determine-the-bias-of-two-quantum-questions.md) at `d2e411c05` also offers the required order of mean error by using triangular amplitudes. Here a shift of half a sample attains the best worst-case cosine on the prescribed grid.

Take $`a_k=\sqrt{2/W}\sin(\pi(k+1/2)/W)`$. To prepare this state, start with

```math
 (|0\rangle-e^{-i\pi/W}|W-1\rangle)/\sqrt 2 .
```

Use a Hadamard, a relative phase and controlled bit copies. Apply the **positive** Fourier transform and multiply coordinate $k$ by $`e^{i\pi k/W}`$ using phases on its bits. Expanding the two terms gives the desired amplitudes up to a common phase. Preparation and readout use $`O(\log^2 W)`$ elementary gates per estimate before compilation, in addition to $`W-1`$ controlled applications of the relative gate list or its transpose. They require no postselection. The total per side is $`m(W-1)`$ such applications. The shift uses $`\log_2 R`$ ordinary shared bits obtainable from Bell pairs. In the gate model of the parent, split the remaining inverse-polynomial tolerance among all elementary operations. A telescoping norm bound then pays at most their sum in vector error, also bounding total variation of final readouts.

For true turn $`\theta`$ and Fourier report $h$, orthogonality of the $W$ roots gives

```math
 \begin{aligned}\space
 \mathbb E\cos(2\pi(\theta-h/W))\space
 &=\sum_{k=0}^{W-2} a_k a_{k+1}+a_0a_{W-1}\cos(2\pi W\theta)\\[0pt]
 &=\cos(\pi/W)+a_0^2(1+\cos(2\pi W\theta)).\space
 \end{aligned}
```

The last identity follows by multiplying the sine recurrence by the middle sample and summing with $`a_{-1}=-a_0`$ and $`a_W=-a_{W-1}`$. Normalization follows by summing squared sines. At a midpoint between grid points even a reader given $`\theta`$ cannot report a grid point with larger cosine than $`\cos(\pi/W)`$.

Thus the mean squared chord is at most $`2-2\cos(\pi/W)\le\pi^2/W^2`$. The chord dominates four times the circular distance in turns. For a fixed estimate at distance $d$, wrong binning requires a boundary on that short arc. The half-open endpoints charge at most $`Bd+1/R`$ of the shared shifts. For a nonuniform shift use $`Bd`$ plus the largest excess over uniform mass on any half-open arc of the scaled shift circle. The estimates need no knowledge of this shift. With uniform shifts and (1), the chance of any wrong report is at most

```math
 2m\left(B\pi/(4W)+1/R\right)\le \tau/2.
```

No independence across slots or parties is used in the union bound. [Finite preparation tests](../experiments/preparing_the_two_frequency_sine_window.py) at $`\tau=1/16`$, $`B=128`$, $`m=8`$ use $`1{,}048{,}568`$ controlled applications per side. Eight spectral entries include a repeated phase and a boundary. Mean failure is $`0.003146698`$ across $`1024`$ shifts and the worst shift gives $`0.672967576`$.

## A boundary pair at the first ambiguous position

For the lower checks, expose independent uniform hidden indices as in the first question. Their phases are available to the estimator only by controlled phase calls. It may know the unordered spectrum, correlate its probes and process the reports jointly. Grant $W$ uses per slot in a circuit with fixed query slots, including inverses and controlled omissions. It has no readable eigenvector or other side information about the hidden indices. Consider even just one player. For two possible phases at one slot separated by at most $`1/(32W)`$ turns, a hybrid through those calls changes the final vector norm by at most $`2\pi/32`$. Hence the best equal-prior guess has error at least $`2/5`$ since outcome variation is at most this vector distance. Purification permits arbitrary independent work and measured controls. The other hidden indices may be given for free.

First take the spectrum of all $`N=32\max(W,B)`$ equally spaced phases for powers of two $`W,B`$. This is even a short diagonal product of rotations. Fix any shift. At each boundary pair the last grid point strictly before it and the first at or after it. These $B$ pairs are disjoint, each requiring two different bins. If any index lies in such a pair, select the first such position and reveal its pair identity and every other index. Its two choices are still equiprobable. Thus the probability of a wrong list is at least

```math
 \frac25\left(1-(1-2B/N)^m\right).
```

For $`0\lt\tau\le 1/64`$ failure at most $`\tau`$ forces $`2mB/N\le 5\tau`$, since $`(1+s m)(1-s)^m\le1`$ for $`0\le s\le1`$. At $`W\le B`$ the lower bound is already at least $`1/40`$, so $`W\ge Bm/(80\tau)`$.

Second, suppose a finite law on shifts is prescribed independently of the input spectrum, and arbitrary finite spectra of dyadic turns are permitted. Take its $m$ heaviest shifts, padding with dummy shifts if needed. Put one pair of dyadic phases immediately across a boundary of each, at separation below $`1/(32W)`$ and less than a bin width. A power-of-two list of length $`2m`$ suffices, with distinct hidden labels even for repeated values. At each selected shift the probability of hitting its designated pair is $`1-(1-1/m)^m\ge1/2`$. The first-hit argument therefore forces total mass at most $`5\tau`$ on these heaviest shifts. A law with $R$ atoms must have $`R\ge m/(5\tau)`$. The width and atom bounds are worst-case checks on this full reporting requirement. They do not rule out using a spectral basis when accessible, choosing shifts from the given instance or avoiding agreement to achieve a good bias.

[Lean 4.19](../lean/SineWindowAndAmbiguousBins.lean) verifies the endpoint recurrence sum, the union budget and the first-hit scalar bound at trust zero with standard axioms. The quantum contraction, probe model and finite circuit costs are hand arguments. The scripts use floating point as a separate diagnostic.
