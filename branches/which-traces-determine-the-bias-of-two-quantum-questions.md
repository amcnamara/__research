# Which traces determine the bias of two quantum questions?

December 15, 2026. Family 885. Working proof for `estimating-the-bias-of-two-short-bell-questions-by-normalized-traces`.

## Results and the resource being measured

A referee sends one of two maximally entangled questions with equal probabilities and opposite correct parities. Use [the one-sided gate model](playing-two-maximally-entangled-questions-from-short-gates.md). By undoing the first unitary we may assume the questions are the standard Bell pair and the same pair with $U$ on Alice's half. Write $N$ for the local dimension, a power of two, and $`z_i`$ for the eigenvalues of $U$. For the spectral law $\mu$ uniform over the list with multiplicities, the power traces are

```math
 h_k(\mu)=\frac{\mathrm{Tr}(U^k)}{N}=\int z^k\,d\mu(z).
```

The pair is orthogonal exactly when $`h_1=0`$. The score is bias, twice success probability minus one. Use either a maximally entangled prior of freely chosen size (flat value) or arbitrary prior entanglement (unrestricted value, a supremum).

* For **either** value, estimation to additive $\epsilon$ reduces to polynomially many nonadaptive estimates of normalized traces and deterministic polynomial work, in gate-list length and $1/\epsilon$. Conversely, one estimate of the chosen value, even on orthogonal questions, recovers the real normalized trace of any unitary circuit. The reduction adds **four qubits** and changes tolerances by a constant factor. Conditional and adjoint gates, exact permutations on a constant number of bits and a fixed rational rotation suffice in addition to the input gates.
* If $U$ is a permutation specified by ordinary Boolean circuits for its two directions, either estimate is in randomized polynomial time. Even derangements of order dividing twelve can encode a bounded-error randomized computation at a constant separation.
* When the only data are $N$ and the first $m$ exact power traces, the worst possible ambiguity in **either** score is $\Theta(1/m)$. This holds already for orthogonal questions. For fixed-point-free permutations it is $`\Theta(1/m^2)`$. These are bounds on a consecutive list of moments. They do not charge a general algorithm that can inspect the circuit, read other powers or ask for traces of other matrices.

[Shor and Jordan, pp. 1–3](https://arxiv.org/pdf/0707.2831#page=2) give the normalized-trace test and its completeness for the one-clean-qubit model. Thus a classical controller running polynomially many such experiments suffices here. A single promised comparison with an inverse-polynomial gap can carry the acceptance test of a one-clean-qubit circuit. We specify the reductions to avoid assuming any further closure under classical postprocessing. [Braverman, Krishnan and Musco, Definition C.4](https://arxiv.org/pdf/2104.03461#page=36) give the Jackson kernel used below. [Sharper Bounds for Chebyshev Moment Matching, Theorem 1](https://arxiv.org/pdf/2408.12385#page=3) treats recovery of distributions on an interval in Wasserstein distance. Here the inverse question concerns two specific scalar functionals. Two distinguishable distributions can give identical scores. No priority claim or class collapse follows.

Throughout, use half-chords $`c(x,y)=|x-y|/2`$. By [the matched-coordinate formulas](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#what-the-spectrum-tells-us),

```math
 \begin{aligned}
 F(\mu)&=\max_\sigma\frac1N\sum_i c(z_i,z_{\sigma(i)}),\\[0pt]
 A(\mu)&=\min_{t_i\ge0}\left\{\frac1N\sum_i t_i:
                      t_i t_j\ge c(z_i,z_j)^2\right\}.
 \end{aligned}                                                    \qquad (1)
```

$F$ denotes flat and $A$ unrestricted. The same optima hold for uniformly replicated lists. We count all names of every question, including any registers used to describe a block.

## A trace from four more qubits

Let $V$ be the input on dimension $d$ and set $`x=\Re\,\mathrm{Tr}(V)/d`$. Use the fixed rotation and the controlled circuit

```math
 c_0=1599/1601,\quad s=80/1601,\quad
 R=\begin{pmatrix} c_0&-s\\s&c_0\end{pmatrix},\quad
 D=\mathrm{diag}(V,I_d),\quad W=R D R D^* .
```

Here $R$ acts only on the control. At eigenvalue $`e^{i\phi}`$ the two-dimensional block of $W$ has determinant one and trace $`2(c_0^2-s^2\cos\phi)`$. Its eigenvalues are $`e^{\pm i\theta}`$ with

```math
 \cos\theta=c_0^2-s^2\cos\phi,\qquad |1-e^{i\theta}|\le 2s .
```

Take $S$ the permutation of a three-cycle. For $p=1,2$ the relative unitary is

```math
 U_p=(S\otimes I_{2d})\oplus(-S\otimes W^p)
             \oplus i I_{2d}\oplus(-i I_{2d}).
```

It has dimension $16d$ and trace zero. On three of the new bits the four sectors use respectively three, three, one and one names. The fourth bit is the control. This is a controlled circuit with no data bit required to be zero. If compiling into a different finite universal set, approximate the gates **inside** the controlled block and keep the cycle shift and last two phases exact. This preserves orthogonality. Operator norm error $\eta$ on the relative unitary moves either score by at most $\eta$ by comparing the second state in each fixed strategy.

**Computing the two prices.** At each cube root of unity $a$ there are $2d$ anchors $a$ and $2d$ moving labels $`-a e^{\pm i p\theta}`$. Their half-chords to the matching anchor are $f=\cos(p\theta/2)$, positive. Let $M$ and $T$ be the mean and root mean square of $f$ on a group of moving labels. All three groups have identical lists.

The intended pairs go between these anchors and their moving labels, or between $i$ and $-i$. Every other pair $z,z'$ satisfies $`|z+z'|\ge 3/10`$. At the unperturbed locations a nonmatching sum among sixth roots has modulus at least one. Relative to $\pm i$ the least nonzero modulus is $`\sqrt{2-\sqrt3}\gt 1/2`$. Each moving label moves by at most $`4s\lt 1/5`$. In the latter comparison at most one moves. Consequently a half-chord off the intended pairs has square at most $391/400$.

For $F$ assign an additive price of one to anchors and the last two groups, and $2f-1$ to each moving label. Since $`f^2\ge 99/100`$, all prices exceed $989/1000$. Their pairwise averages dominate every half-chord, with equality on the intended pairs. Match these pairs in both directions. For $A$ put price $T$ on anchors, $`f^2/T`$ on moving labels and one on the last two groups. Each price is at least $99/100$. These product prices are feasible with equality on the same pairs. They are optimal. For each moving label spread its whole price uniformly among its $2d$ matched anchors. The total reaching each anchor is $T$. Match the last two groups one-to-one. These symmetric masses with the prescribed row sums certify optimality by [the tight edge formula](the-exact-price-of-a-quantum-xor-game-on-matched-coordinates.md#why-both-relaxations-are-exact-here).

Hence $F=(1+3M)/4$ and $A=(1+3T)/4$. For a reported bias $b$ write $y=(4b-1)/3$. The chosen power gives the exact inverse

```math
 \begin{array}{ll}
 p=1,\ b=A(U_1): & 2y^2-1=c_0^2-s^2 x,\\[0pt]
 p=2,\ b=F(U_2): & y=c_0^2-s^2 x.
 \end{array}                                                       \qquad (2)
```

Clip $y$ to $[0,1]$ before inversion. A bias error $\delta$ then costs at most $`16\delta/(3s^2)`$ in $x$. The imaginary part uses $-iV$. For hardness one can also start with a circuit $H$ on one clean qubit and a maximally mixed remainder. Its output $Z$ expectation is exactly the normalized real trace of $`H^* Z H Z`$, since the input density is $(I+Z)/d$.

## Estimation from a short consecutive list

Let $r\ge2$ be an integer. With $2r$ equally spaced roots $w$ on the circle define a random rounding of $z$ to $w$ by probabilities

```math
 \frac{|\sum_{j=0}^{r-1}(z\bar w)^j|^4}{2r\,L},
 \qquad L=\sum_{|j|\lt r}(r-|j|)^2=(2r^3+r)/3.
```

This is the Jackson kernel sampled on the grid. Averaging over the grid kills every nonconstant Fourier mode of order less than $2r$. The numerator has degree $2r-2$ and constant coefficient $L$. Multiplying by $`|z-w|^2`$ gives

```math
 |1-(z\bar w)^r|^2\,\left|\sum_{j=0}^{r-1}(z\bar w)^j\right|^2,
```

of degree $2r-1$ and constant coefficient $2r$. Thus the conditional mean squared distance is exactly $`2r/L\le 3/r^2`$. The marginal law on the grid depends only on $`h_1,\ldots,h_{2r-2}`$ and their conjugates. By [the squared-distance comparison](playing-two-maximally-entangled-questions-from-short-gates.md#the-price-of-drawing-the-list), either score moves by at most $\sqrt3/r$. To see the comparison for any coupling, first replicate a rational joint table to a uniform list of pairs and apply the fixed-strategy estimate. Approximation by rational tables then gives the general case, since a change of total variation $v$ on common support moves either value by at most $2\sqrt v$ by matching the shared mass. This also defines the values on arbitrary finite probability vectors.

Take $r=\lceil 16/\epsilon\rceil$ for $`0\lt \epsilon\lt 1`$. Each Fourier coefficient of the numerator has magnitude at most its constant coefficient. A complex trace error at most $\eta$ per positive mode therefore costs less than $4r\eta$ in total absolute probability error. Use $`\eta=\epsilon^2/(8192r)`$, and compute the grid sums to a further total absolute error at most $4r\eta$. Clip negative entries and normalize, at most doubling this error bound. Round probabilities to multiples of $1/K$ for a power of two $`K\ge4096r/\epsilon^2`$ chosen minimally by distributing leftover counts to the largest fractional parts. The additional absolute error is at most $2r/K$. The total variation error is below $`\epsilon^2/256`$. Compute (1) on this list within $\epsilon/2$ by [sorting or the smoothed allocation algorithm](playing-two-maximally-entangled-questions-from-short-gates.md#small-strategy-using-only-the-rounded-list). All bit costs are polynomial, including the repetition needed for controlled powers. With a noisy experiment, reduce the probability that any estimate misses its tolerance by ordinary independent repetitions and a union bound.

This proves the upper reduction even without orthogonality. Taking $r=\lfloor m/2\rfloor+1$ shows that equality of the first $m$ traces implies score difference $O(1/m)$, using the trivial bound for $m=1$.
## A sharp obstruction even for orthogonal questions

Here is a finite list construction giving different scores simultaneously in (1). We need equal moments, a visible first absolute moment **and** a small second moment to control the curvature of the score.

For integer $m\ge 1$ use nodes $j=0,1/2,1,\ldots,m$. Define signed weights

```math
 a_0=-1,\qquad
 r_j=\binom{2m}{m+j}/\binom{2m}m,\qquad
 a_j=\frac{2(-1)^j r_j}{4j^2-1}\quad (1\le j\le m),\qquad
 a_{1/2}=-a_0-\sum_{j=1}^m a_j .
```

They annihilate every polynomial $`P(j^2)`$ of degree at most $m$ in $`j^2`$. Subtract $P(1/4)$, divide by $`4j^2-1`$, and use the alternating binomial difference of order $2m$ on the integers $-m,\ldots,m$. The resulting polynomial in $j$ has degree at most $2m-2$. Its central coefficient after normalizing the difference is one, and the contributions at $j$ and $-j$ agree.

The half-node weight is positive by the alternating signs starting negative at one. The total positive mass $H$ lies in $[1,2]$ by summing $`2/(4j^2-1)`$ telescopically and counting the negative mass. Normalize both signs separately to get two laws $`\nu_+,\nu_-`$. The difference of first moments is at least $1/12$, since

```math
 \sum_j j a_j=\frac12+\sum_{j=1}^m \frac{(-1)^j r_j}{2j+1}
     \ge \frac12-\frac13 .
```

Each second moment is at most $2m$, since $`j^2|a_j|\le 2/3`$ for positive integer $j$, and the half-node adds at most $1/2$. All weights are rational.

Put $w=j/(1000m)$, $\theta=2\arcsin w$, and use all six labels $`a e^{\pm i\theta}`$ equally at this node, with $a$ ranging over cube roots of unity. Both resulting distributions have zero first moment. Their first $m$ power traces coincide because $\cos(k\theta)$ is a polynomial of degree $k$ in $`1-2w^2`$. Only powers divisible by three even need to be compared.

**The payoff has an absolute-value term.** Write $b=\sqrt3/2$. At a given node pair the negative shift of each root with the positive shift of the next root. The achieved half-chord is

```math
 q(w)=\sin(\pi/3+\theta)=b(1-2w^2)+w\sqrt{1-w^2},
 \qquad b+w-3w^2\le q(w)\le b+w.
```

For the unrestricted upper bound use product price $`q(w)+2w^2`$. Across two different roots the largest possible half-chord at nodes $w,v$ has square

```math
 \sin^2(\pi/3+(\theta_w+\theta_v)/2)
 =q(w)q(v)+\sin^2((\theta_w-\theta_v)/2)
 \le q(w)q(v)+w^2+v^2 .
```

Indeed the shifts are much smaller than the distance to an antipode, and the sine in the difference term is bounded by $\max(w,v)$. The prices dominate since both $q$ values exceed $1/2$. Within a root the chord is smaller still. Thus each optimum lies between the mean of $q$ and the mean of $`q+2w^2`$. The lower bound for the positive law exceeds the upper bound for the negative law by at least

```math
 \frac{1}{12000m}-\frac{10}{10^6m}\gt \frac{1}{16000m}.
```

**Finite qubit registers.** Clear the common denominators of the signed weights and let $J$ be the resulting positive integer mass on one sign. Choose a power of two $`N\ge\max(12J,2^{20}m)`$. Use as many whole copies of the $6J$-entry list as fit, occupying at least half the register. Fill the remainder with as many six-label zero-shift groups as possible, then two or four names in opposite pairs $i,-i$. Both moments and orthogonality are preserved. Give each exceptional name price two, paying every incident product, and pair these names across antipodes for a lower bound. The gap for **each** value exceeds $1/(50000m)$ after allowing $8/N$ for these names. The bit length needed for multiplicities is polynomial in $m$ since even the product of the explicit denominators has polynomial bit length.

These examples give exact moment equalities for finite spectra. The phases are algebraic. They are also efficiently approximable from a name by interval comparisons and rotation synthesis, with the cube-root factor realizable by a separate three-cycle on the matched groups. The cutoff assertion uses the exact spectra and requires no assertion about exact synthesis in a fixed universal gate alphabet.

## A permutation loses only the second power

Suppose now $U$ has trace zero. For **either** value we can find a continuous price function $g$ on the entire circle, written in angle coordinates, with

```math
 \int g\,d\mu=\mathrm{value}(\mu),\quad
 \int g\,d\nu\ge \mathrm{value}(\nu)\ \text{for every finite spectrum }\nu,
 \quad |\widehat g(k)|\le 1/k^2\quad(k\ne0).
                                                               \qquad (3)
```

For $F$ use assignment duality and average its left and right prices to obtain prices $`u_i`$ with $`u_i+u_j\ge 2c(z_i,z_j)`$ and mean $F$. Extend first one side and then the other by

```math
 f(x)=\max_j(2c(x,z_j)-u_j),\qquad
 l(y)=\max_x(2c(x,y)-f(x)).
```

Here $x,y$ denote points on the unit circle. At original names $`f(z_i)=u_i`$ by tightness of an incident pair, and $`l(z_j)=u_j`$ by the same argument and the first extension inequality. Thus $g=(f+l)/2$ works by symmetrizing the two orientations of the inequality.

For $A$ take optimal $`t_i`$ from (1). Each $`t_i\ge1/2`$ by averaging the product inequality against the opposite list, using $`h_1=0`$ and mean price at most one. Define

```math
 f(x)=\max_j c(x,z_j)^2/t_j,\qquad
 l(y)=\max_x c(x,y)^2/f(x).
```

Again there is equality at original names since every optimal price is tight somewhere. The same averaging gives $f(x)\ge1/2$ everywhere. Take $g=(f+l)/2$. The arithmetic-geometric mean inequality gives $`g(x)g(y)\ge\sqrt{f(x)l(y)f(y)l(x)}\ge c(x,y)^2`$, as required.

To verify the Fourier bound, for each fixed other argument the functions $2c$ and $`c^2/t`$ with $t\ge1/2$ become convex in the real angle $a$ upon adding $`a^2/2`$. For the former use $`2|\sin((a-a_0)/2)|`$, whose derivative jumps upward at its zeros. For the latter use $`(1-\cos(a-a_0))/(2t)`$. Maxima and averages preserve this property, so

```math
 g(a+h)+g(a-h)-2g(a)+h^2\ge0.
```

The left side has mean $`h^2`$, thus each Fourier coefficient is bounded in modulus by $`h^2`$. For $k\ne0$ divide by $2-2\cos(kh)$ and take $h\to0$. This proves (3). The resulting Fourier series converges absolutely. In particular two mean-zero laws with different moments have score difference at most $`2\sum_{k\ge1}|h_k(\mu)-h_k(\nu)|/k^2`$, by using (3) in both directions.

For a permutation, a cycle of length $d$ contributes the uniform measure on the $d$th roots of unity. Integration of $g$ against this measure differs from its constant Fourier term by at most $`4/d^2`$, by summing positive and negative multiples of $d$. The first $m$ traces recover the mass in each length $d\le m$ by subtracting proper divisor contributions from $`h_d`$. Thus two derangements with those same traces have score difference at most $`8/(m+1)^2`$. This holds for both values.

The exponent is necessary. Take $d$ the first odd integer greater than $m$, and $N$ a power of two at least $`64d^3`$. Use as many **pairs** of $d$-cycles as fit, with an even remainder. If a positive remainder is at most $m$, remove one more pair. The final remainder $r$ is zero or greater than $m$, and less than $4d$. Use one even cycle on it if needed. Compare with a single cycle of length $N$. All first $m$ traces vanish on both sides. The latter game has value one. For the former, take price $q=\cos(\pi/(2d))$ on every $d$-cycle and $1/q$ on the remainder. The maximum half-chord among the $d$th roots is $q$, so these prices work. Since $`1-q\ge1/(2d^2)`$ and $1/q-q\le2$, the loss is at least $`3/(8d^2)\gt 1/(30m^2)`$.

For an effective approximation on derangements take $m$ of order $1/\sqrt\epsilon$ with sufficiently large constant. Classify a uniform name by iterating until its first return or the cutoff. Assign all longer cycles to the uniform roots of one even length above the cutoff. By (3) this costs at most $`8/(m+1)^2`$. Polynomially many independent samples suffice to estimate all these bin masses to total variation $`O(\epsilon^2)`$, using a sufficiently small constant. Replicate and round the resulting polynomial-size table as before. Alternatively the exact short-cycle masses are obtained from the first $m$ traces, with each error amplified by at most $m$ per bin by ordinary Möbius inversion. General permutations, including fixed points, have the earlier randomized polynomial estimator by sampling the event $`U^k j=j`$ to estimate each power trace.

## What a short classical permutation can encode

For a Boolean predicate on a random seed let $p$ be its acceptance probability. For every seed use two eight-name blocks. In one, use cycle lengths $3,3,2$. In the other use the same lengths for acceptance and four transpositions for rejection. Both permutation and inverse can be computed by Boolean circuits evaluating the predicate and performing a constant table lookup, preserving the seed. They give clean reversible evaluations by computing and uncomputing with initialized local scratch. This input specification makes no assertion about a circuit consisting only of reversible gates on the name with every scratch assignment counted as a separate name.

Set $a=(1+p)/2$. The spectral masses on $1,-1,\zeta,\bar\zeta$ for a primitive cube root $\zeta$ are respectively

```math
 H=(4-a)/8,\qquad J=(4-3a)/8,\qquad K=K'=a/4 .
```

With $b=\sqrt3/2$ the two answers are

```math
 F=2J+(1-2J)b,\qquad A=(1-J)b+J/b .
```

Indeed match all negative ones to positive ones. The remaining cube-root groups admit a zero-diagonal assignment as no one group exceeds half the remaining total. This follows also by opposite sorted positions. Only the first $2J$ fraction could have weight greater than $b$. For $A$ give price $1/b$ to negative ones and $b$ to every other name. Put symmetric mass $J/b$ between the real groups, $(Hb-J/b)/2$ between the positive and each nonreal group, and the balance of each $Kb$ between the nonreal groups. These amounts are nonnegative throughout $1/2\le a\le1$, feasible and tight. Both answers have nonzero constant slope in $p$. This proves the bounded-error comparison by a deterministic instance transformation. No inference about hardness for randomized polynomial time follows.

## Verification

[The replay](../experiments/reading_a_normalized_trace_from_two_entangled_questions.py) at `06aa5015c` checks 110 full matrices with dimension through 256, including complex dense circuits, compares the actual spectrum, solves the assignment and verifies the matching mass and product prices. The largest error recovering the real trace was below $`6\cdot10^{-13}`$. An initial displaced cyclic pairing gave a quadratic error. The fixed anchors make (2) exact. The kernel passed 96 tests with and without perturbed traces.

For 46 choices of $m$ through 512 the signed moments vanish exactly by integer arithmetic, with a nonzero next even-node difference. At 512 the register has 2,050 qubits per side. The test uses multiplicities and the analytical price bounds, without materializing the register. The lower score difference times $m$ was above 0.000136 in all 46 floating-point comparisons. There were also 36 permutation block tests and 1,000 odd-cycle cutoffs.

[Lean 4.19](../lean/TraceOnTwoQuestions.lean) checks six scalar steps at trust zero with standard axioms, including the off-pair separation, two inverses, group weights, kernel estimate, shifted prices and half-node identity. The spectral reductions and the moment bounds are hand proofs. The signed archive passed the replay, Ruff and Lean. This relates additive score estimation to trace estimation. It supplies neither a way to estimate exponentially precise traces in polynomial time nor a decision algorithm for SAT.
