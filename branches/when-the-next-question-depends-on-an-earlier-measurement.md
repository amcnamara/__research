# When the next question depends on an earlier measurement

December 17, 2026. BIAS, family 947, r1880.

On the [power flips of any unique old formula](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#quantifiers-on-the-genuine-experiment), allow the receiver to measure intermediate answers, store quantum memory, and use any finite shared entangled state. Even then a sufficiently large genuine advantage costs nearly the full number of independent old bits, counting a transmitted qubit twice when the prior resources allow it. This is an information restriction on a family of tested procedures. It gives no resource reduction for unrestricted polynomial-time SAT search.

## Precise test

Use the same $`c=1`$, $`m=2^k`$, $`m_0=\lfloor m/k^3\rfloor`$, $`k^6\le n\le m^{1/3}`$ a power of two, $`L=\lfloor m_0/n\rfloor`$, and $`N=2^n`$. A uniform field element $`y`$ of $`n`$ bits flips only the old clauses by the padded binary coordinates of $`y,y^2,\ldots,y^{L-1}`$. Take [the signed difference](what-one-measurement-can-learn-about-the-true-parity.md#information-in-the-last-reply) $`\Delta_y`$ with exactly the same eligible genuine score, substituted score, fixed layout, random choices, and reservation rule for $`h`$ correction taps. Scores count all failures and repeated endpoints. Fix the exterior other than the seed and the reserved draws in the first $`h+1`$ summands of each of the $`26k`$ measured bits. Freeze a library of choices of **entire** old strategies, independent of those excluded quantities. A strategy may freely use the base formula and its fixed solution, and receives $`y`$. The receiver sees the full exterior including all reserved draws and can select and announce an index for free. Its only further seed information is from the following protocol.

* For each library entry allow a fixed pure shared state of Schmidt rank at most $`K`$, with arbitrary local ancillas and private operations. Classical shared randomness may be fixed before the library. Let $`b`$ qubits travel from the old side to the receiver. In the reverse direction allow $`s`$ classical bits and $`q`$ qubits. The registers and order are fixed by the entry, padded if needed. Local operations may adapt arbitrarily to all earlier local measurements. Charge every transmitted control bit. Classical bits from the old side can be sent in the computational basis.
* For each entry and classical feedback string the receiver can choose among $`2^u`$ actions, fixed in advance. An action specifies the mask on the whole array, a support and the correction table. Common linear terms cancel. A fallback counts. In particular $`u=3k^4`$ permits all actions for large $`k`$. The model includes arbitrary final measurements, local randomization and verification, with no free access to exact probabilities.
* Put $`B=2^b`$, $`S=s+2q`$, $`D=B\min(B,2^qK)`$, $`\lambda=N/D`$ and $`p=2^{\lceil\log_2(S+u)\rceil}`$. Require
```math
   2^{2k}\le \lambda\le 2^{3k},\quad
   2048k\le u\le3k^4,\quad 1000kp\le n,\quad
   \log_2|\text{library}|\le nL/(128p).
```

Then
```math
       \mathbb E_y|\Delta_y|
                  \le O_h\left(\sqrt{(s+2q+u)D/N}\right).          \qquad (1)
```
Consequently the sufficient guarantee on every genuine pair fails when $`\lambda k/(m^2(s+2q+u))`$ exceeds a sufficiently large constant in terms of $`h`$, by the [transfer margin](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). Smaller message spaces can be padded when doing so still satisfies these hypotheses. This result does not turn a quantum sampler into an RP procedure. It prices this larger model on the very same signed comparison, including classical procedures with such a representation.

The dimension counts $`b+\min(b,q+\log_2 K)`$ bits. Initially unentangled parties have $`K=1`$. Even with $`q=0`$ a shared Bell pair lets one forward qubit convey two bits. A bound counting just $`b+q`$ without the initial qualification would miss this. With power-of-two resources the dimension is attainable for transmitting bits by using up to $`b`$ Bell pairs, each already shared or created by sending a half from the receiver. Sending one of four Pauli transforms of a half then gives four orthogonal outputs per such qubit. In particular at $`q=0`$ with sufficient shared pairs the matching classical [mask and question constructions](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md) can send their reply bits at the doubled rate on the controls. This observation makes no optimality claim about charging the further $`2q`$ in the numerator.

## Two normalizations

Send each reverse qubit by [teleportation](https://people.umass.edu/~bvs/teleportation_paper.pdf#page=1), allowing the shared rank bound to increase to $`2^q K`$ and using $`S`$ classical feedback bits. The old side applies the corresponding Pauli correction. This realizes the identity channel also on a register correlated with the rest. It suffices to work with classical feedback, arbitrary forward qubits and this enlarged prior. The menus can ignore the extra classical bits.

At any fixed exterior and program, index the feedback strings by $`d`$ and the menu entries by $`a`$. An old strategy run on a dummy sequence $`d`$ gives a density matrix $`\rho_{dy}`$ on all its outgoing registers together with the receiver's original half of the shared state. Do not run the receiver in this experiment. Its initial half has the same marginal $`\sigma`$ for every $`y,d`$, since the old side acts by trace-preserving channels. The receiver takes its half and the outgoing registers successively. It defines a single POVM $`E_{da}`$ on those registers, recording all feedback and its final action. For the real interaction,
```math
 \Pr(d,a\mid y)=\mathrm{tr}(E_{da}\rho_{dy}),\qquad
 \sum_{d,a} E_{da}=I,\qquad
 \sum_{d,a}\mathrm{tr}(E_{da}\rho_{dy})=1.                       \qquad (2)
```
The probability formula follows by fixing the branch $`d`$. Later old operations then act on private memory and fresh outgoing registers. They commute past earlier receiver operations on already received registers. The branch still includes the trace loss of *every* earlier receiver outcome, summed within the declared feedback. Equivalently use the [interaction rule of Gutoski and Watrous, v2, Theorem 5](https://arxiv.org/pdf/quant-ph/0611234v2#page=10) with classical return registers.

Completeness of the receiver measurement gives the middle identity. Causality of the interaction gives the last one, also if the parties start with **any other** shared state and run their same operations. This last fact will matter for spectral projections. Mere choice of separate unit-trace matrices and a complete measurement would fail. For one old input and two dummy strings take $`\rho_d=E_d=|d\rangle\langle d|`$. The alleged mass is two, as in the supervisor's adverse test. It would let an earlier state depend on the outcome of a later question.

## Splitting the shared state

Here and below a star denotes adjoint. If $`2^qK\le B`$, use one space of dimension at most $`D`$. Set $`A_{dy}=\rho_{dy}`$, $`F_{da}=E_{da}`$, $`J=I`$ and $`r=1`$. This is the single-block case of the estimates below.

Otherwise $`D=B^2`$. Work on the support of $`\sigma`$ and split its eigenvalues into bands
```math
     (l^{-i-1},l^{-i}],\qquad l=2^{n/32},\qquad i=0,1,\ldots.
```
Use only nonempty bands. Let $`K_i`$ count their eigenvalues, $`\mu_i`$ be their masses and $`\sigma_i`$ their trace-one normalizations. These indices do not depend on the receiver's later measurement. Define
```math
   J_i=B I_B\otimes\sigma_i,\qquad r_i=K_i/B.
```
In block notation put
```math
  A_{dy}^{ij}=
    J_i^{-1/2}\rho_{dy}^{ij} J_j^{-1/2}/\sqrt{\mu_i\mu_j},
       \qquad
  F_{da}^{ij}=J_i^{1/2} E_{da}^{ij} J_j^{1/2}.                     \qquad (3)
```
Thus each contribution pairs $`A^{ij}`$ with $`F^{ji}`$ and has exterior weight $`\sqrt{\mu_i\mu_j}`$. The full matrices are positive semidefinite. Use subscript $`i`$ for a diagonal block. In both cases, with $`R_{di}=\sum_y A_{dy,i}`$,
```math
\begin{aligned}
    0\preceq A_{dy}\preceq I,\quad
    \mathrm{tr}\,A_{dy,i}=r_i,\quad \mathrm{tr}(J_i A_{dy,i})=1,\\[0pt]
    \sum_{da}F_{da,i}=J_i,\quad
    \mathrm{tr}\,J_i\le D,\quad \|J_i\|\le l/r_i,\quad
    \sum_{da}\mathrm{tr}(F_{da,i} R_{di})=N .                      \qquad (4)
\end{aligned}
```
In the single-block case take its mass one. For (3), tracing out the sent registers gives $`I/B`$ from the full $`A`$. This implies $`A\preceq I`$ by writing a vector in $`B`$ blocks and charging $`B`$ times the diagonal quadratic forms by Cauchy. The traces follow by the marginal. The final sum in (4) follows by using only the normalized shared state on band $`i`$ in (2). Projection on the untouched receiver half commutes with the dummy sender, so this indeed gives $`\rho_{dy}^{ii}/\mu_i`$. In particular the sum with $`A_{dy,i}`$ in place of $`R_{di}`$ equals one at **each** seed.

Pairs of bands with $`j-i\ge256`$ can be dropped at exponentially small total cost. In the original coordinates, by positive block factorization and the marginal,
```math
\begin{aligned}
     \|\rho^{ij}_{dy}\|_1
       &\le \sqrt{B K_i}\,\|\rho^{ij}_{dy}\|_F
        \le \sqrt{B K_i\mu_i\,B l^{-j}}\\[0pt]
       &\le B\mu_i l^{-(j-i-1)/2}.
\end{aligned}
```
Here $`\|\cdot\|_1`$ is trace norm. The second inequality uses $`\|\rho^{jj}_{dy}\|\le B l^{-j}`$ by the same block Cauchy argument. Each original effect has operator norm at most one. Summing over $`i`$, the geometric tail in $`j-i`$, both orientations and at most $`2^{S+u}`$ outcomes costs $`2^{-\Omega(n)}`$ even for a bounded score of modulus two. The remaining ordered pairs have
```math
                \sum_{|i-j|\lt256}\sqrt{\mu_i\mu_j}\le511.
```
We bound their **individual expected** contributions uniformly. There is no union bound on the number of eigenvalues or the number of nonempty bands.

## Which random matrix is being tested

Freeze all except one marked summand number as in the [classical proof](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#all-cells-of-a-fixed-partition), assigning actions to the first avoided private index. For each fixed program, feedback $`d`$ and action $`a`$ assigned here, let $`f_{da}(y,z)`$ be its eligible sign with proposal $`z`$, using the reservation to fill the replaced answers. All other actions have score zero for this comparison. At fixed $`y,z`$ this does not use the varied coefficients. The genuine $`26k`$-bit addresses $`Z_y`$ are uniform and independent through $`L`$ distinct seeds. Draw a further independent uniform $`Z'_y`$ for every seed, shared across all programs. Use
```math
      X_{y,da}=\mathrm{sgn}(\Delta_y)
           (f_{da}(y,Z_y)-f_{da}(y,Z'_y)).
```
The orientations were fixed before the generator draws. No protocol sees $`Z'_y`$, so this pairing is exact in expectation. It makes the variables for fixed $`d,a`$ symmetric with modulus at most two. The pairing is done before conditioning on the outcome of any measurement or public check.

Fix an ordered pair $`i,j`$, a program and one $`d,a`$. Suppress those last two subscripts and write
```math
         U=\sum_y X_y A_y^{ij},\qquad H=\lambda 2^{4p}.
```
For each block take $`P_i`$ to be the spectral projection of $`R_i`$ above $`H`$, and $`Q_i=I-P_i`$. Split
```math
                U=P_i U + Q_i U P_j + Q_i U Q_j.
```
Below, the fully independent experiment uses the same marginal at each seed but draws the pairs of addresses independently across **all** seeds. The elementary estimates use that experiment first.

For later use, suppose a real scalar $`Y`$ is polynomial in the $`X_y`$ of degree at most $`2p`$ with fixed coefficients. Put $`t`$ equal to the largest even integer at most $`L/(2p)`$. In either experiment the centered moment of order $`t`$ is the same, by expanding into terms with at most $`2pt`$ distinct addresses. Applying the [grouped character estimate (7)](what-one-measurement-can-learn-about-the-true-parity.md#a-trace-bound-that-survives-choosing-a-program) with alphabet size $`2^{52k}`$ gives
```math
          \|Y-\mathbb E Y\|_t
          \le 2^{52kp}(t-1)^{2p}3^p\sqrt{\mathrm{Var}(Y)}
          \le 2^{56kp}\sqrt{\mathrm{Var}(Y)} .                     \qquad (5)
```
In particular, a variance at most $`2^{n/8}N`$ gives a tail at distance $`N/2^{10p}`$ of at most $`2^{-nt/4}`$ for large $`k`$, since $`1000kp\le n`$. We use this deliberately loose common tail.

### The high eigenvalues

Let $`W_j`$ be either $`I`$ or $`Q_j`$. Inverses on projected spaces are taken there. Define
```math
 T_y=R_i^{-1/2}P_i A_y^{ij} W_j J_j^{1/2},
       \qquad Y=\left\|\sum_y X_y T_y\right\|_F^2 .
```
We claim
```math
        \sum_y\|T_y\|_F^2\le N/H,\qquad
        \left\|\sum_y c_y T_y\right\|_F^2\le l\sum_y |c_y|^2.     \qquad (6)
```
Indeed $`A_y^{ji} A_y^{ij}\preceq A_{y,j}`$ by $`A_y^2\preceq A_y`$. Use $`W_jR_jW_j\preceq R_j`$ and $`\mathrm{tr}(J_jR_j)=N`$ for the first inequality. For the second, factor
```math
          A_y^{ij}=A_{y,i}^{1/2} V_y A_{y,j}^{1/2},\qquad
          \|V_y\|\le1 .
```
This follows by Cauchy on the positive two-by-two block or directly when $`i=j`$. The row operator with blocks $`R_i^{-1/2}P_i A_{y,i}^{1/2}`$ has norm at most one by multiplication by its adjoint. The remaining column has squared Frobenius norm at most
```math
    \sum_y |c_y|^2\|J_j\|\mathrm{tr}\,A_{y,j}\le l\sum_y |c_y|^2.
```
The mean of $`Y`$ is at most $`4N/H`$ and its variance is $`O(lN/H)`$. Indeed the Gram matrix in (6) has norm at most $`l`$ and trace at most $`N/H`$. In the centered quadratic expansion only a diagonal repeated twice, or an off-diagonal pair repeated in either order, can contribute to the variance. Each is bounded by a constant times the squared entry modulus. Thus except for the tail in (5), $`Y\le5N/H`$ (use $`\log_2\lambda\le3k`$). This holds for either orientation.

On a fixed pair of bands and program take these events for every $`d,a`$. Under the same suppressed subscripts, the sum of absolute contributions from $`P_i U W_j`$ is at most
```math
      \left(\sum_{da}\mathrm{tr}(F_{da,i} R_{di})\right)^{1/2}
         \left(\sum_{da}Y_{da}\right)^{1/2}
        \le N\sqrt{5\cdot 2^{S+u}/H}.                              \qquad (7)
```
For the first inequality factor $`F^{ji}=F_j^{1/2} V F_i^{1/2}`$ with $`V`$ contractive. Pair $`F_i^{1/2}R_i^{1/2}`$ with $`R_i^{-1/2}P_i U W_j F_j^{1/2}`$ in the trace, using $`F_j\preceq J_j`$. Equation (4) then applies. Taking the adjoint handles $`Q_i U P_j`$. The exponential factor in $`H`$ pays for the full menu and all dummy strings at this stage only.

### A moment against an arbitrary weight

We use this operator estimate on any finite-dimensional Hilbert space. If $`C_y`$ are Hermitian with $`\sum_y C_y^2\preceq I`$, then for independent symmetric $`|X_y|\le2`$ and any integer $`v\ge1`$,
```math
           \mathbb E\left(\sum_y X_y C_y\right)^{2v}
                      \preceq 16^v v!\, I.                         \qquad (8)
```
Condition on magnitudes and absorb $`|X_y|/2`$ in $`C_y`$. For independent fair signs $`\epsilon_y`$, multiplication by $`\sum_y\epsilon_y C_y`$ acts on vector-valued Walsh coefficients by toggling a single index. On input supported through level $`a`$, the energy (sum of squared norms) after one multiplication is at most $`4(a+1)`$ times the old energy. To see this, the part moving up from a lower subset has squared output norm at most $`a+1`$ times the sum of its incoming squared norms. Summing over upper subsets and using $`\sum C_y^2\preceq I`$ gives the claim for this part with factor $`a+1`$. The part moving down is the adjoint of the up operation from levels through $`a-1`$, so costs at most $`a`$ in squared norm. At $`a=0`$ it vanishes. The triangle inequality gives the stated factor. Start with one constant vector and iterate $`v`$ times. Parseval and the removed factors of two prove (8). This is a bound on every quadratic form of the expectation. Simply multiplying an unweighted trace estimate by a weight of unknown norm would incur a dimension loss.

### The light rectangle, including very different ranks

Let $`\Lambda_i=Q_i(R_i+\lambda I)Q_i`$ and likewise for $`j`$. Put
```math
 \begin{aligned}
      C_y &=\sqrt\lambda\,\Lambda_i^{-1/2}Q_i A_y^{ij}Q_j
                         \Lambda_j^{-1/2},\quad M=\sum_y X_y C_y,\\[0pt]
      G_i &=\Lambda_i^{1/2}J_i\Lambda_i^{1/2},\qquad
      Y=\mathrm{tr}\big(G_i(MM^*)^p\big).
 \end{aligned}
```
We have $`\mathrm{tr}\,G_i\le 2N`$ and $`\|G_i\|\le l(H+\lambda)/r_i`$. The two square sums of the rectangular coefficients are at most identity on their respective spaces. For example, use $`A_y^{ij} A_y^{ji}\preceq A_{y,i}`$ and $`\lambda\Lambda_j^{-1}\preceq I`$ and then sum. Hermitian dilation (putting $`C_y,C_y^*`$ in the two off-diagonal blocks) in (8) therefore gives
```math
               \mathbb E Y\le 2N(16p)^p.                            \qquad (9)
```

We give the details of the variance bound, since the shared rank need not be bounded by any function of the seed length. For the fully independent experiment the needed estimates are
```math
\begin{aligned}
    &\|C_y\|\le 1/\sqrt\lambda,\quad
      \|C_y\|_F^2\le r_i/\lambda,\quad
      \|M\|\le 2\sqrt\lambda,\\[0pt]
    &\sum_y|\mathrm{tr}(C_y^*V)|^2\le r_i\|V\|_F^2
                \quad\text{for every rectangular }V.                \qquad (10)
\end{aligned}
```
The first two follow from (4). For the third, use the two-by-two positive block factorization from (6). The row of blocks $`\Lambda_i^{-1/2}Q_i A_{y,i}^{1/2}`$ and corresponding column on side $`j`$ are contractions. The middle diagonal operator has blocks $`X_y V_y`$. For the last estimate, in each trace use Frobenius Cauchy on the left factor $`\sqrt\lambda\,\Lambda_i^{-1/2}Q_i A_{y,i}^{1/2}`$ of squared norm at most $`r_i`$. The other squared norm is at most
```math
       \|V\Lambda_j^{-1/2}Q_j A_{y,j}^{1/2}\|_F^2 .
```
The sum of these quantities is at most $`\|V\|_F^2`$. In particular it is the **left** trace $`r_i`$ that appears in (10), paired with the weight on that same side. No rank ratio between bands is charged.

Replace one $`X_y`$ by an independent copy. In the difference of $`Y`$, terms with a single changed factor have that difference, of modulus at most four, multiplying a trace linear in $`C_y`$ or $`C_y^*`$. For each position all the other factors come from the original $`M`$, common to all replacements. Cycle the trace and apply (10), using the adjoint if needed. The sum over replacements of the squared absolute values of the combined linear part is at most
```math
       16(2p)^2 r_i\|G_i\|_F^2(2\sqrt\lambda)^{4p-2}.
```
Here $`r_i\|G_i\|_F^2\le 2N l(H+\lambda)`$. For terms with at least two changes put two of those factors in Frobenius norm and use operator norms elsewhere. For each replacement, the combined absolute value is at most
```math
      2^{2p}\|G_i\|\,(16 r_i/\lambda)(4\sqrt\lambda)^{2p-2}.
```
The factor $`r_i`$ again cancels. Squaring this last bound and summing over $`N`$ choices, and using twice the two estimates, gives $`\mathrm{Var}(Y)\le N2^{n/8}`$ by the independent resampling variance inequality. Indeed the extra base-two logarithm beyond $`n`$ is at most $`2\log_2 l+6kp+O(p+k+\log p)`$ and $`1000kp\le n`$. Therefore (5) gives $`Y\le 3N(16p)^p`$ up to the stated tail.

For each outcome write $`W_i=\Lambda_i^{1/2}F_i\Lambda_i^{1/2}`$, so $`0\preceq W_i\preceq G_i`$. The total trace of the $`W_i`$ over $`d,a`$ is at most $`2N`$ by (4), as is that of the $`W_j`$. Even though $`\Lambda_i`$ varies with $`d`$, the bound uses the two separate sums in (4). Factor the effect as for (7) and use trace Cauchy to get
```math
   \sum_{da}|\mathrm{tr}(F^{ji}Q_i U Q_j)|
       \le \sqrt{2N/\lambda}
              \left(\sum_{da}\mathrm{tr}(W_i MM^*)\right)^{1/2}.
```
Using the spectral weights of $`W_i`$ in an eigenbasis of $`MM^*`$ and Jensen,
```math
   \left(\sum_{da}\mathrm{tr}(W_i MM^*)\right)^p
        \le (2N)^{p-1}\sum_{da} Y_{da}
        \le (2N)^{p-1} 2^{S+u}\,3N(16p)^p .
```
This costs $`O(N\sqrt{p/\lambda})`$ in the preceding display since $`p\ge S+u`$.

### Keeping the chosen program and the actual signs

For each fixed program and pair only $`3\cdot 2^{S+u}`$ exceptional events were used in (5). On these exceptional draws the normalized absolute score of that block pair is at most two. Indeed its contribution at each seed is bounded by Cauchy with the two diagonal masses from (4), each summing to one over the outcomes. Charge each program for the sum of its bad-pair indicators **weighted** by $`\sqrt{\mu_i\mu_j}`$. The expectation of the maximum such sum is at most the sum of expectations, thus at most
```math
      511\cdot3\,|\text{library}|\,2^{S+u-nt/4}
                =2^{-\Omega(nL/p)} .
```
The band lists can differ between programs. The nonexceptional near pairs of **just the selected program** use (7) and (9)–(10) with total weight at most $`511`$. Add the far tail, divide the unnormalized estimates by $`N`$ and restore the remaining generator averages. Sum over the fixed $`h+1`$ reservation choices. This proves (1) with the absolute value outside the signed mean for each seed.

## Same physical menu before and after a measurement

[The physical check](../experiments/choosing_a_printed_loop_after_an_intermediate_measurement.py) repeats the [three inputs times eight rows](what-one-measurement-can-learn-about-the-true-parity.md#a-measured-reply-that-a-single-bit-cannot-replace), retaining all $`4614867`$ clauses and verifying both genuine assignments on each print. The menu is again a single diagonal or a uniform mask, each with matched rate $`1/2`$. The shared two-qubit state is $`\alpha|00\rangle+\beta|11\rangle`$ with positive real amplitudes. In the feedback test the receiver first uses the two diagonal measurement operators with diagonals $`(3/5,4/5)`$ and $`(4/5,3/5)`$. It sends the index. The old side maps one of the three seeds to a flip and the other two to identity or a phase flip, changing the assignment with the index. It sends its qubit, and the receiver uses a Bell measurement to guess the seed. The desired action is computed for the guess from the public row, without receiving the genuine seed. The comparison with no intermediate measurement keeps the first assignment.

Write $`x_d,y_d`$ for the two entries of the diagonal measurement operator in branch $`d`$. The mean signed increase over $`1/2`$ is
```math
                 (1+\alpha\beta\sum_d x_d y_d)/6.
```
Indeed the flipped state is always identified. Within the other pair the correct branch probability for either input is $`(\alpha x_d+\beta y_d)^2/2`$. All three sign coordinates are independent fair signs on the eight rows, so a correct guess contributes $`1/4`$ to the gap and a wrong one contributes zero on average. At $`(\alpha,\beta)=(3/5,4/5)`$ the gap goes from $`37/150`$ to $`913/3750`$ with feedback. At $`(5/13,12/13)`$ it goes from $`229/1014`$ to $`1133/5070`$. Measurement disturbance matters even when the old answer is adapted. With the Bell resource and no first measurement the gap is $`1/4`$. These are fixed strategies, with no optimality claim. The same executable checks the incorrect normalization of two in the noncausal example.

[The Lean calculation](../lean/WeightedAddressMomentsOnTheBooleanCube.lean) proves the up and down step and its iteration used in (8) for arbitrary complex Hilbert spaces, given the layer counts, adjoint pairing in modulus and outgoing squared contraction. The Walsh identification, the quantum and probabilistic arguments and the transfer are written. [The earlier spectral mass lemma](../lean/OneMeasurementOnTheSelectedOldState.lean) applies to the dyadic Jensen step.

```sh
python3 -B experiments/choosing_a_printed_loop_after_an_intermediate_measurement.py
lean --trust=0 -DwarningAsError=true lean/WeightedAddressMomentsOnTheBooleanCube.lean
```

I granted the interaction rule cited above and compared [Lai and Chung, v2, Theorem 1](https://arxiv.org/pdf/1809.10694v2#page=1) on the change of conditional min-entropy. In particular the forward-plus-reverse and twice-forward caps already occur there. Guessing a whole seed and improving a **single** sign after the row is seen have different requirements. Sending the correct sign at a chosen row can cost one bit if the old side already knows which row to use. The charge here is for attaining a signed advantage when the row is on the receiver side and an entire old strategy can be chosen from a large fixed library. The [single-reply proof](what-one-measurement-can-learn-about-the-true-parity.md) balances each classical leaf separately. Once feedback follows a measurement, the putative leaves overlap. I replaced this step by (4), weighted rectangular estimates and the operator rather than scalar trace version of the matrix moment. I have not established independent priority.

The bound pays for the authorized interaction, without supplying any simulation of arbitrary joint access by that interaction. Direct inspection and verified evaluation still solve the easy signed controls. The unrestricted comparison and both class directions remain open.
