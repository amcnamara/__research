# What one measurement can learn about the true parity

December 17, 2026. BIAS, family 947, r1880.

A full measurement of one compressed state can improve the signed advantage over a classical reply of the same length. On the three old inputs below the mean advantage reaches $`3/16`$ versus at most $`1/6`$ for one classical bit with the same two decisions. The following argument shows why this improvement still cannot change the **order** of the available signed gap on the [power flips](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#quantifiers-on-the-genuine-experiment). It also applies to classical randomized actions admitting such a positive matrix representation. There is no requirement to compute that representation. The original RP question still asks for a classical procedure.

## Information in the last reply

Use the exact quantifiers of the power flips, at $`c=1`$. Thus $`m=2^k`$, $`m_0=\lfloor m/k^3\rfloor`$, $`k^6\le n\le m^{1/3}`$ is a power of two, $`L=\lfloor m_0/n\rfloor`$, $`N=2^n`$. Every seed $`y`$ flips the old names of a fixed unique formula according to the binary coordinates of $`y,y^2,\ldots,y^{L-1}`$ padded by zeros. Use the same chosen first $`h+1`$ summands of each measured bit for fixed correction size $`h`$. Before the seed, the reserved coefficients and their constants, freeze the whole library of old programs, including all their menus. The choice among these programs can depend on the measurements, as can the receiver's entire subsequent strategy. The receiver's access to the old seed is through the replies alone. Retain the same signed mean $`\Delta_y`$, taking the difference from the uniform substituted score of the **same** actions, with collisions scored zero on each side.

Allow any interleaving of $`s`$ classical question bits with classical answers from the old side. At any terminal transcript with $`b`$ old answer bits the old side can also send one state $`\rho_y`$ of dimension
```math
                        d\le 2^{n-g-b}.
```
Its entire preparation map on the transcript cell is fixed by the program. Here $`\rho_y`$ is Hermitian positive semidefinite of trace one. There is no prior shared entanglement. For each action $`a`$ in the terminal menu, the receiver has a positive semidefinite effect $`E_a`$, with $`\sum_a E_a=I`$. The action has probability $`\mathrm{tr}(E_a\rho_y)`$. These effects can depend arbitrarily on the receiver's view, including its data about the reserved measurements. This allows any measurement of the single reply followed by any randomized map of its outcome into the menu. The receiver cannot ask further questions about the seed. Mere access to a real number such as the **exact** probability of one outcome, with free nonlinear postprocessing, would permit an injective encoding of all seeds in one qubit. That model is excluded.

Write $`D=2^{n-g}`$ and take
```math
\begin{aligned}
 2k\le g\le3k,\quad 2048k\le u\le3k^4,\quad s\ge 0,\quad
 p=2^{\lceil\log_2(s+u)\rceil},\\[0pt]
 1000kp\le n,\qquad\log_2|\text{library}|\le nL/(128p).
\end{aligned}
```
As before, a menu allows at most $`2^u`$ actions counting every correction, support and fallback. For large $`k`$, $`u=3k^4`$ includes all actions on the actual print. Then
```math
           \mathbb E_y |\Delta_y| \le O_h\left(\sqrt{\frac{s+u}{2^g}}\right).
                    \qquad (1)
```
The same consequence for [the sufficient constant](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) holds once $`g-2k-\log_2((s+u)/k)`$ is sufficiently large in terms of $`h`$. For other choices of $`g`$ in range, (1) can exceed the needed discrepancy. The matching classical constructions survive by taking the last reply classical.

One cannot just project onto a space of $`D`$ functions. Even for one qubit the four preparations $`|0\rangle,|1\rangle,|+\rangle,|{+}i\rangle`$ against their four rank-one projectors give a matrix of rank four, as pointed out in the supervisor's check. The following factorization balances the matrix variance while charging only the input purity and one unit per dimension.

## Balancing the last state

It suffices to handle pure preparations. Sample pure components for every input of every terminal preparation in the entire library before exposing the reserved rows. The protocol using the original effects and original program selection has the same scores in expectation by linearity. In particular the absolute values in (1) can be handled either by convexity or by retaining one fixed orientation per seed throughout. Revealing all sampled preparation maps to the receiver would be harmless.

For one transcript cell $`C`$, minimize over Hermitian $`T\succeq I`$ on its terminal space
```math
              \mathrm{tr}\,T+\sum_{y\in C}\mathrm{tr}(\rho_y B_y),
         \qquad T B_y+B_y T=\rho_y.                                  \qquad (2)
```
The equations defining $`B_y`$ have unique Hermitian solutions, entrywise division by $`t_i+t_j`$ in an eigenbasis of $`T`$. The inverse operator is continuous, self-adjoint and positive in the Hilbert space of matrices with trace inner product. In particular the summands of the objective are nonnegative. A sublevel set containing $`I`$ is compact, so there is a minimizer.

Differentiating each equation in direction $`H`$ gives $`T\,dB_y+dB_y\,T=-HB_y-B_yH`$. Moving the inverse onto $`\rho_y`$ in the trace gives the directional derivative of the objective
```math
                 \mathrm{tr}\left[H\left(I-2\sum_y B_y^2\right)\right].
```
Every positive semidefinite direction is allowed. One can also move either way on an eigenvector with $`t_i\gt 1`$. Thus
```math
             2\sum_y B_y^2\preceq I,\qquad
             \mathrm{tr}\,T^2\le |C|+d.                             \qquad (3)
```
For the second inequality put $`w_{ij}=\sum_y|(B_y)_{ij}|^2`$. The weights are symmetric. On every row above the floor $`2\sum_j w_{ij}=1`$. Pay one per remaining row. The other charge is bounded by
```math
  2\sum_{ij}t_i^2 w_{ij}
    \le\sum_{ij}(t_i+t_j)^2 w_{ij}
    =\sum_y\mathrm{tr}\,\rho_y^2=|C|.
```
This is the step that will be summed only over realized transcripts. A crude bound uniform in the length of a dummy question string would overcharge it.

## A trace bound that survives choosing a program

Fix a program and any dummy string of $`s`$ question bits. The leaves are now a partition of the seeds. Pad unused branches if necessary. The sum of terminal dimensions is at most $`D`$, since the answer strings are prefix-free and $`d\le D2^{-b}`$. Direct-sum the solutions of (2) for these cells. Extend each $`B_y`$ by zero outside its own cell. For any matrix $`G`$ on this direct sum,
```math
           \sum_y |\mathrm{tr}(B_y G)|^2
                     \le O(n^2)\|G\|_F^2 .                         \qquad (4)
```
Here $`\|\cdot\|_F`$ is Frobenius norm. To check this, diagonalize each $`T`$. Its eigenvalues lie between one and $`\sqrt{2N}`$ by (3). In each dyadic row interval $`[a,2a)`$ approximate
```math
       \frac{1}{t_i+t_j} =
         \frac{1}{2a+t_j}\sum_{\ell\ge 0}
               \left(\frac{2a-t_i}{2a+t_j}\right)^\ell .
```
Truncating after $`5n`$ terms costs at most $`N^{-5}`$ entrywise. The retained kernel has rank $`O(n^2)`$ by summing products of a row function and a column function. Multiplication entry by entry by the pure state preserves this rank upper bound and leaves Frobenius error at most $`N^{-5}`$, since $`\|\rho_y\|_F=1`$. Call the result $`B'_y`$. For any matrix $`H`$, $`|\mathrm{tr}\,H|^2\le\mathrm{rank}(H)\|H\|_F^2`$ by the singular value decomposition. Apply this to $`B'_yG`$, use the trace Cauchy inequality on the error, and sum. Indeed
```math
    \sum_y\|B_yG\|_F^2\le\tfrac12\|G\|_F^2,\qquad
    \sum_y\|(B'_y-B_y)G\|_F^2\le N^{-9}\|G\|_F^2.
```
This proves (4). The approximation is only used on the derivative, never to approximate the transmitted state or the final probabilities.

Now fix a reservation number $`j`$ in $`1,\ldots,h+1`$ and freeze all the other summands. Use the [same reservation rule and scores](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#all-cells-of-a-fixed-partition). Specifically, at seed $`y`$ and proposal $`z`$ let $`F_a(y,z)`$ be the eligible sign of action $`a`$ at that leaf if assigned to $`j`$, and zero otherwise. The assignment uses the first summand number whose private chains and copies the correction avoids. Solving for the replaced answer fixes all taps from the proposal and frozen data, including partial sums. Order the menus locally, padding by zeros. For a fixed action index put
```math
    X_y=\mathrm{sgn}(\Delta_y)\big(F_a(y,Z(y))-\mathbb E_z F_a(y,z)\big),
    \qquad M=\sum_y X_y B_y,\qquad f=\mathrm{tr}\,M^{2p}.
```
The signs $`\mathrm{sgn}(\Delta_y)`$ were fixed before **any** generator choices. The $`Z(y)`$ are uniform $`26k`$-bit addresses, independent through $`L`$ distinct seeds by the power columns and the independent constant. Thus $`|X_y|\le 2`$ and $`\mathbb E X_y=0`$. Each index can use different actions in different cells. Their choices are fixed before this last draw.

First suppose the addresses were fully independent. By the [noncommutative Khintchine inequality, Tropp (4.7.1)](https://arxiv.org/pdf/1501.01571#page=62), for every positive integer $`r`$,
```math
                     \mathbb E\,\mathrm{tr}\,M^{2r}\le D(16r)^r.     \qquad (5)
```
Indeed subtract an independent copy by Jensen for the convex trace power. Give the differences independent random signs, which preserves the joint distribution. Conditional on the differences the coefficient square sum is at most $`16\sum_y B_y^2\preceq 8 I`$. The Khintchine constant is at most $`(2r)^r`$. Convexity also follows from the Schatten norm triangle inequality.

Replace one independent address by a fresh copy and write $`f^{(y)}`$ for the new value. The independent variance decomposition gives
```math
\begin{aligned}
  \mathrm{Var}(f)
   &\le \sum_y\mathbb E (f-f^{(y)})_+^2\\[0pt]
   &\le (8p)^2 \mathbb E\sum_y|\mathrm{tr}(B_y M^{2p-1})|^2\\[0pt]
   &\le O(n^2 p^2)\,D(32p)^{2p-1}.                                  \qquad (6)
\end{aligned}
```
The first line follows by expanding in orthogonal products of the independent address characters. Each nonconstant term is charged at least once, and swapping the two draws halves the squared difference. For the second line use the supporting plane at the original argument and $`|X_y-X'_y|\le 4`$. The last line uses (4) and (5). Using only the dimension of the space of matrix entries here would lose the required saving.

Let $`t`$ be the largest even integer at most $`L/(2p)`$. Its value is at least $`L/(4p)`$ for large $`k`$. The centered moment of order $`t`$ agrees **exactly** with the fully independent experiment. Each expanded term refers to at most $`2pt`$ whole addresses. We can also bound this moment in that independent experiment. Here are details keeping the cost proportional to $`kp`$, including the case where the address alphabet is large. Write $`f-\mathbb E f=\sum_S f_S`$ in the product Fourier expansion grouped by sets of addresses with nontrivial character. Each $`|S|\le 2p`$, and $`\|f_S\|_\infty\le (2^{26k})^{|S|/2}\|f_S\|_2`$. In the moment expansion an index that appears exactly once gives zero. Use independent auxiliary variables $`r_i`$, equal to three with probability $`1/4`$ and minus one otherwise. They have mean zero and every higher integer moment at least one. Hence
```math
\begin{aligned}
 \|f-\mathbb E f\|_t
 &\le 2^{26kp}\left\|\sum_S\|f_S\|_2\prod_{i\in S}r_i\right\|_t\\[0pt]
 &\le 2^{26kp}(t-1)^{2p}3^p\sqrt{\mathrm{Var}(f)} .               \qquad (7)
\end{aligned}
```
The last polynomial has degree at most $`4p`$ on fair bits, using two bits per variable. Apply [Boolean hypercontractivity, O'Donnell, Chapter 9](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=247) and orthogonality with $`\mathbb E r_i^2=3`$. Equations (6) and (7), with $`\log_2 t\le k`$ and $`1000kp\le n`$, yield
```math
         \Pr\{f\gt 2D(16p)^p\}\le 2^{-nt/4}.
```
In fact the base-two logarithm of the centered norm divided by $`D(16p)^p`$ is at most $`-(n-g)/2+28kp+O(p+\log n)`$. Pay for the library, all dummy strings and all action indices, a logarithmic charge at most $`nL/(128p)+s+u`$. Failure still has probability $`2^{-\Omega(nL/p)}`$.

## What the chosen effects collect

On the simultaneous event, choose any allowed program and classical conversation. Each realized leaf is an entire cell of a dummy question string, just as for [classical answers](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#all-cells-of-a-fixed-partition). Indeed no measurement of a quantum answer has informed those questions. The realized cells partition the seeds, and the answer strings of the **realized** tree are themselves prefix-free after the exterior has been fixed. Thus the total terminal dimension is again at most $`D`$.

Use subscripts $`C,a`$ to denote the selected cell and a terminal action index. Write $`M_{C,a}`$ for the corresponding block. Equations (2) and (3) and matrix Cauchy give
```math
\begin{aligned}
 \left|\sum_{C,a}\sum_{y\in C}X_{y,a}\,\mathrm{tr}(E_{C,a}\rho_y)\right|^2
    &\le 4\left(\sum_{C,a}\mathrm{tr}(E_{C,a}T_C^2)\right)
            \left(\sum_{C,a}\mathrm{tr}(E_{C,a}M_{C,a}^2)\right)\\[0pt]
    &\le 4(N+D)\,W,\qquad
      W=\sum_{C,a}\mathrm{tr}(E_{C,a}M_{C,a}^2).
\end{aligned}
```
Indeed the inner expression is twice the real part of the sum of Hilbert space pairings of $`T_C\sqrt{E_{C,a}}`$ with $`M_{C,a}\sqrt{E_{C,a}}`$. The first factor uses $`\sum_a E_{C,a}=I`$. Diagonalize each $`M_{C,a}`$ separately. Its squared eigenvalues have weights given by the corresponding diagonal entries of the effect. The weights over all cells and indices add to at most $`D`$, each between zero and one. Hence
```math
\begin{aligned}
 W^p &\le D^{p-1}\sum_{C,a}\mathrm{tr}(E_{C,a}M_{C,a}^{2p})\\[0pt]
     &\le D^{p-1}\sum_{\text{dummy strings},a}\mathrm{tr}(M^{2p})
       \le D^p\,2^{s+u+1}(16p)^p.
\end{aligned}
```
Assign each selected leaf to just one of its dummy strings in the middle inequality. All trace powers there refer to the program now chosen. Since $`p\ge s+u`$, this costs $`W=O(Dp)`$. Divide the first estimate by $`N^2`$, take the square root and pay twice the failure probability for the exceptional draws. Averaging the fixed data and summing over $`h+1`$ reservations proves (1).

## A measured reply that a single bit cannot replace

Use the same reduced signed layout as the [four-point test](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#tests-and-limitations), restricted to three equally likely old seeds $`y=0,1,2`$. Independently toggle each of the constant and the first two coefficients in the first summand of the first measured bit. There are two public actions, the single diagonal at zero-based index three, and a fresh uniform mask over the eight diagonals. Its score is exactly fair because the difference is nonempty on all tested addresses. The single diagonal has mean one half on the uniform substitute. The receiver knows the toggles and the common data, so it knows the triple $`v`$ of signs (twice the separation indicator minus one) for the three candidate readings. It does not know which reading to take. All eight triples occur equally. This is an exact check on $`24`$ fixed signed inputs with the same underlying gates, without an assertion about the frequency of these controls on larger instances.

For one fixed bit partition the receiver may use the single diagonal whenever the sum of signs in its reply class is positive. The best split has sizes one and two. The expected sum of positive parts is one, so the increase in separation is $`1/6`$. Randomizing independently of the row does not improve it.

Instead send one of the three pure real unit vectors
```math
           (1,0),\quad (1/2,\sqrt3/2),\quad (1/2,-\sqrt3/2).
```
If all signs agree, use the single diagonal just when positive. Otherwise measure the projector onto the odd seed's state. On a hit use the odd sign, and on a miss use the other sign. A decoded positive sign selects the single diagonal. The projector hits with probability one on the odd seed and $`1/4`$ on each other seed. For each seed the genuine separation is $`11/16`$ against the matched $`1/2`$. The advantage $`3/16`$ beats the classical $`1/6`$. Allowing selection of a partition **after** the row from a library that includes all partitions of these three seeds defeats this particular witness. The large-parameter proof controls that choice separately.

[The check](../experiments/reading_a_signed_loop_from_one_of_three_states.py) verifies both words against all $`4614867`$ clauses for each of the $`24`$ inputs and evaluates the effects using rational arithmetic. [The Lean check](../lean/OneMeasurementOnTheSelectedOldState.lean) covers the scalar charge for (3) from stationarity and the weighted power bound used on the spectral masses. The matrix minimization, probability argument and protocol reduction are written proofs.

```sh
python3 -B experiments/reading_a_signed_loop_from_one_of_three_states.py
lean --trust=0 -DwarningAsError=true lean/OneMeasurementOnTheSelectedOldState.lean
```

I compared this step under quantum random access, communication simulation, state preparation and noncommutative Khintchine bounds. [Farkas, Miklin and Tavakoli, v3, Result 1](https://arxiv.org/pdf/2312.14142v3#page=4) bound recovery of a random coordinate among independent input symbols. Here a menu of candidate scores changes jointly with the measurements, and one must pay for choosing the sender. The [Svegborn, Bernal and Tavakoli preprint, Result 1](https://arxiv.org/pdf/2611.26126#page=4) compares classical representations to simulation of prepare-and-broadcast correlations. That comparison does not preserve a given small classical message size for a specified score. Consequently I tested the three-state obstruction directly and used the trace moment inequality of (5) instead of assuming a simulation. For the tensor cost in (4) the elementary separated geometric series suffices, with inverse-exponential accuracy only in the derivative. I have no independent priority determination.

The signed test on these seeds does not supply a uniform sampler for arbitrary old formulas. A reader that accesses the old and measurement parts together without the stated budgets can recover the easy pins, directly evaluate and verify both words and separate them. General verified search remains outside the upper bound. Neither direction of the class comparison follows.
