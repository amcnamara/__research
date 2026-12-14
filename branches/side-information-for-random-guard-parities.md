# How much side information helps a random guard parity test?

For the random-parity native readout, an average acceptance advantage implies a quantitative bound on guessing the hidden word from the side state alone. If the available information specifies an affine flat with $h$ free bits, one can calculate the optimal comparison, including cases in which several mask rows coincide. With $`k\ll 2^h`$ addresses and a proper flat, its average advantage is asymptotic to $`(k-1)(2^{-h}-2^{-n})/2`$. [Readout theorem at commit 07be3cf](https://github.com/amcnamara/__research/blob/07be3cf17882a658d90000f9d55b450df5a6e7a8/branches/reading-witnesses-from-random-guard-parity-tests.md)

## A quantum side register

Fix the public native input. Let $D=2^n$ and $`A_x`$ be the subnormalized positive operator for hidden word $x$, so $`\tau=\sum_x A_x`$ has trace one. Draw the $k$ public rows $`r_i`$ independently and uniformly from the binary $n$-cube, independently of this ensemble. Let $`c_R(x)`$ be the unit address vector with entries $`(-1)^{r_i\cdot x}/\sqrt{k}`$, and $`B_R=D^{-1}\sum_x |c_R(x)\rangle\langle c_R(x)|`$. The difference between the correlated and reference states at $R$ is
```math
   \Delta_R=\sum_x |c_R(x)\rangle\langle c_R(x)|\otimes A_x-B_R\otimes\tau.
```
The maximum average acceptance advantage of a mask-dependent effect is $`\delta_*=\mathbb E_R\|\Delta_R\|_1/2`$. Each difference is traceless and its positive spectral projector attains the optimum.

Define $`C_x=\tau^{-1/4}A_x\tau^{-1/4}`$ on the support of $`\tau`$, and $`p_{\rm pgm}=\sum_x\mathop{\mathrm{Tr}}\nolimits C_x^2`$. This is the guessing probability of the pretty-good measurement with effects $`\tau^{-1/2}A_x\tau^{-1/2}`$. Write $`p_{\rm guess}`$ for the best guessing probability over side measurements. Then
```math
 \left(1-\frac1k\right)\left(p_{\rm guess}-\frac1D\right)
 \ \le\ \delta_*\ \le\space
 \frac12\sqrt{(k-1)\left(p_{\rm pgm}-\frac1D\right)}.
```

For the upper bound, conjugate $`\Delta_R`$ on both sides by $`I_k\otimes\tau^{-1/4}`$ to obtain $`T_R`$. Its $ij$ block vanishes if $`r_i=r_j`$, including repeated rows at different addresses. Otherwise the block is $`\widehat C(r_i+r_j)/k`$, with $`\widehat C(s)=\sum_x(-1)^{s\cdot x}C_x`$. Schatten Hölder with exponents $4,2,4$ gives $`\|\Delta_R\|_1\le\sqrt{k}\|T_R\|_2`$, since $`\mathop{\mathrm{Tr}}\nolimits(I_k\otimes\tau)=k`$. Each distinct pair of addresses has uniform XOR. Matrix-entry Parseval, followed by $`\widehat C(0)=\tau^{1/2}`$, gives
```math
 \mathbb E_R\|T_R\|_2^2
   =\frac{k-1}{kD}\sum_{s\ne0}\|\widehat C(s)\|_2^2
   =\frac{k-1}{k}\left(p_{\rm pgm}-D^{-1}\right).
```
Cauchy–Schwarz now proves the bound. This weighted collision calculation uses the same norm method as quantum leftover hashing, on the public phase-address register and its mask-conditioned baseline. [Pretty-good measurement](https://doi.org/10.1080/09500349414552221) · [Quantum leftover hashing](https://arxiv.org/abs/1002.2436)

For the lower bound, first measure the side to guess $g$, then test the address against $`c_R(g)`$. At $x=g$ the acceptance is one. At each $`x\ne g`$ its expectation over $R$ is $1/k$, by averaging the off-diagonal characters. The reference expectation for each fixed guess is $`D^{-1}+(1-D^{-1})/k`$. Subtracting gives exactly $`(1-1/k)(\Pr[g=x]-1/D)`$. The procedure is efficient whenever the side guesser is efficient. The norm optimum and the pretty-good measurement need no efficiency assumption.

For a uniform hidden word and side dimension $d$, every measurement guesses correctly with probability at most $d/D$, because each normalized state is bounded by the identity and the effects sum to the identity. A deterministic classical readout with $L$ nonempty fibers gives guessing probability exactly $L/D$. Thus polynomial $k$ and a side register of at most $`n-\omega(\log n)`$ qubits give negligible average advantage for a uniform hidden word. These statements condition on the information already in the public input. An information-theoretic guesser can identify a unique witness of a fixed satisfiable formula by unlimited computation.

## The exact affine comparison

Suppose the hidden word is uniform on a specified affine flat $`F=x_0+V`$, of size $q=2^h$. This also describes the conditional law when a uniform word supplies classical linear readouts whose kernel is $V$. Two masks are in the same projected class if they restrict to the same linear form on $V$. There are $q$ such classes. Conjugate the address matrix by the phases of $`x_0`$. In these coordinates the flat-averaged state has entry $1/k$ within a projected class and zero between classes. The reference has entry $1/k$ exactly within each class of identical masks. Its nonzero entries retain positive sign under this conjugation.

In each occupied projected class let $`m_1,\ldots,m_t`$ be the multiplicities of its distinct exact masks. On the orthonormal uniform vectors of the individual exact-mask classes, the difference has matrix
```math
     \frac1k(uu^{\mathsf T}-\mathop{\mathrm{diag}}\nolimits(m_1,\ldots,m_t)),
     \qquad u_i=\sqrt{m_i}.
```
All remaining directions have eigenvalue zero. For $t=1$ this block vanishes. For $`t\ge2`$ it has exactly one positive eigenvalue $`\lambda/k`$, where
```math
                   \sum_{i=1}^t\frac{m_i}{m_i+\lambda}=1 .
```
The left side strictly decreases from $t$ to zero. The vector $`(\sqrt{m_i}/(m_i+\lambda))_i`$ gives the claimed eigenvector, and subtracting a positive diagonal matrix from rank one permits at most one positive direction. The trace distance at this particular $R$ is the sum of these $`\lambda/k`$ over the projected classes. For three addresses in a single projected class with exact multiplicities $2,1$, the answer is $`\sqrt2/3`$.

A simpler efficient test projects onto the span of $`\{c_R(x):x\in F\}`$. There is one uniform signed vector per occupied projected class. They span by orthogonality of characters on $V$, and each $`c_R(x)`$ with $`x\in F`$ passes with certainty. At a class of size $`m=\sum_i m_i`$, its contribution to the reference acceptance is $`\sum_i m_i^2/(km)`$. Given the projected class labels, its exact masks are independent uniform draws from $D/q$ possibilities. Hence the conditional expected sum of squared multiplicities is $m+m(m-1)q/D$. The expected number of occupied projected classes is $`q[1-(1-1/q)^k]`$. These give the exact mean advantage of this test:
```math
 \Gamma=(1-q/D)\,H,\qquad
 H=1-\frac qk\left[1-\left(1-\frac1q\right)^k\right].
```
Grouping $k$ addresses by their restrictions takes polynomial time from a basis of $V$. The known class vectors define disjoint rank-one measurements implementable to inverse-polynomial precision by ordinary state preparation. The optimal test is also accessible by bisection of each displayed scalar equation and preparation of its positive vector. The interval $`[0,k]`$ brackets every root, and each denominator $`m_i+\lambda`$ is at least one.

The average optimum obeys
```math
  \Gamma\ \le\ \delta_*\ \le\space
  \min\!\left\{1-q/D,\ H,\ \frac{k-1}{2}(q^{-1}-D^{-1})\right\}.
```
The first upper bound follows by processing the two classical word distributions through the same state encoder. For the second, $`\lambda\le m-1`$ on each occupied class, since its diagonal multiplicities are all at least one. For the third, each unordered address pair with equal projection and unequal exact mask contributes a signed symmetric two-entry matrix of trace norm $2/k$. Sum these norms and average. When all exact masks are distinct the trace distance for that list equals one minus its number of occupied projected classes divided by $k$. With nonuniform duplicate multiplicities the span test can be strictly suboptimal, as in the three-address example where it gives $4/9$.

At $`k/q\to0`$, expanding $H$ gives $`(k-1)/(2q)\,[1+O(k/q)]`$. At $`k/q\to\infty`$, $H$ tends to one. Thus a list with many more than $q$ addresses can approach the full classical distinction $1-q/D$ despite duplicates. The full-cube case $q=D$ has zero advantage exactly.

## Which incomplete native projections does this exclude?

Suppose exact guard pins or equations leave $h$ free coordinates among the $n$ target bits, and the proposed test averages uniformly over the surviving flat. On the same flat every per-word centered score $`a_x`$ of the span test equals $`\Gamma`$. More generally consider effects respecting all unresolved translations. For every $`v\in V`$, require $`E_R`$ to commute with the diagonal address phases $`U_R(v)_{ii}=(-1)^{r_i\cdot v}`$ (tensored with identity on any fixed side state). Then $`a_{x+v}=a_x`$. Its constant value on $F$ has absolute value at most $`\delta_*`$ by applying the trace-distance bound to the averaged flat and to the complementary effect. The positive spectral projector above has this symmetry, since each projected class has a common phase under $`U_R(v)`$. It attains equality simultaneously on all of $F$. Consequently for any target set $`W\subseteq F`$,
```math
   \sup_{\rm invariant\ tests}\ \sum_{x\in W}|a_x|^2
   = |W|\delta_*^2
   \ \le\ \frac{(k-1)^2}{4q}(1-q/D)^2 .
```
For polynomial $k$ and $`h=\omega(\log n)`$, even the full flat supplies negligible summed-square signal to such tests. This applies to respecting the unknown directions after a [native component projection](extracting-guard-equations-from-right-components.md) or after recovering [partial native pins](partial-native-pins-from-sampler-supports.md), when those data are interpreted as affine information on the word being probed. A general test with the same public equations can choose a distinguished representative and break the symmetry. Indeed, testing the phase state of a specified $`w\in F`$ gives constant $`a_w`$ at $`k\ge2`$ and large $D$. The cq bound on averaged signed acceptance alone cannot exclude that summed-square signal. Finding an efficiently distinguished representative that actually satisfies the native tests on every YES remains open. [Original extraction criterion](reading-witnesses-from-random-guard-parity-tests.md)

There is a robust global version that applies to *any* target set, including words in different cosets. Return to one fixed side state $`\rho`$. Pick an ordered pair of distinct addresses $i,j$ uniformly, and set
```math
 g(s)=\mathbb E[\mathop{\mathrm{Re}}\nolimits\mathop{\mathrm{Tr}}\nolimits\rho(E_R)_{ij}\mid r_i+r_j=s],
 \qquad g(0)=0
```
with the value at zero overridden as indicated. One has $`|g(s)|\le1/2`$, because the off-diagonal matrix element of $`E_R-I/2`$ between orthogonal address inputs has magnitude at most its operator norm $1/2$, also after purifying the side. Expanding the centered scores and using Parseval gives
```math
       \sum_{x\in\{0,1\}^n}|a_x|^2
         =\frac{(k-1)^2}{D}\sum_s |g(s)|^2 .
```
Invariance sets $g(s)=0$ outside $`V^\perp`$. Even if invariance fails, let $`\epsilon^2=D^{-1}\sum_{s\notin V^\perp}|g(s)|^2`$. The full squared mass is at most
```math
        (k-1)^2\left[\frac{q^{-1}-D^{-1}}4+\epsilon^2\right].
```
For $k=2$ the bound is sharp: on each nonzero $`s\in V^\perp`$ use the two-address effect with diagonal entries $1/2$ and off-diagonal entries a chosen sign times $1/2$. Outside this subspace use diagonal $I/2$, or off-diagonal entries with any prescribed real magnitudes at most $1/2$ to test the leakage term. Thus a summed-square witness signal of inverse-polynomial size on a large unresolved subspace requires inverse-polynomial squared coherence on mask differences that probe those unresolved directions.

The [finite checker](../experiments/side_information_for_random_guard_parities.py) compares the secular formula to direct diagonalization on 4,992 affine mask lists. It checks the span-test occupancy mean, per-word equality of the optimal symmetric test, sharp global squared mass, the collision identity and both bounds on a noncommuting complex qubit ensemble.
