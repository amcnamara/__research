# Rank exchange as two referee rays merge

This checks the [fixed-game charge](the-leading-error-of-rank-one-play-with-a-discarded-pair.md) at `178170ec6`, in particular its estimates (4) and (6), with arbitrary final work. The game with two flat ranks interchanged has a sharp transition. Swapping the labels on just the outer two levels can outperform swapping the whole record.

## The game and the rate

Both players have orthogonal labels $`A,B`$. In the input label $A$ carries a product state and $B$ carries a maximally entangled state of rank $m$. In the target $A$ has rank $m$ and $B$ has rank one. Each state is the coherent sum of its two alternatives with amplitudes $`1/\sqrt2`$, each carrying the corresponding unit vector $`r_A`$ or $`r_B`$ on an untouched referee. The players hold one copy each of the label. Within each sector use aligned Schmidt bases. Take $`\langle r_A,r_B\rangle=\cos\gamma=c`$ with $`0\le\gamma\le\pi/2`$, absorbing phases locally. The requested control uses $`m=4`$. The rate below works for any integer $`m\ge2`$.

Use independent prior entanglement of Schmidt rank at most $D$, local isometries without communication and unrestricted discarded work. Test the original output registers and the referee by projecting onto the pure target. Let $`w_D`$ be the supremal win probability and $`e_D=\sqrt{2-2\sqrt{w_D}}`$. The [common final pair argument](the-leading-error-of-rank-one-play-with-a-discarded-pair.md#attaining-the-coefficient) identifies $`e_D`$ with the infimal vector error relative to the target times an arbitrary unit work vector. Indeed maximizing overlap over this last vector takes exactly the norm of the partial projection.

For positive angles put

```math
 n=\log_m D,\qquad a=n(1-c),\qquad\space
 z\tan(z/2)=a,\quad 0\lt z\lt\pi .
```

The root is unique by strict increase. As $`n\to\infty`$, uniformly over the angle,

```math
 e_D=\frac zn\big(1+O(n^{-1/4})\big),\qquad\space
 1-w_D=\frac{z^2}{n^2}\big(1+O(n^{-1/4})\big).                 \qquad (1)
```

The second expression follows from $`1-w_D=e_D^2-e_D^4/4`$. At angle zero, simply interchange the labels, giving zero error for every $D$.

* At fixed positive angle, $`z\to\pi`$. This verifies the coefficient $`\pi\ln m`$ with natural log rank in the denominator. The two entropy changes are $`\pm\ln m`$ with equal weights.
* At $`\gamma\sqrt n\to b\in(0,\infty)`$, the limiting root solves $`z\tan(z/2)=b^2/2`$.
* When $`\gamma\sqrt n\to0`$ through positive angles, $`z\sim\sqrt{2a}`$ and $`e_D\sim\gamma/\sqrt n`$. At $`m=4`$ and $`\gamma=b/\ln D`$ the leading win loss is $`b^2\ln(4)/(\ln D)^3`$.

This is for the specified rank exchange. The two labels are minimal at every positive angle, since one referee effect distinguishes them. They merge at zero. No uniform comparison for arbitrary minimal algebras follows.

## The assignment with an arbitrary discarded pair

[Cooney et al., v2, Theorem 3.2](https://arxiv.org/pdf/1112.3563v2#page=16) computes an unrestricted entangled value by a tensor norm. Keep the rank budget explicitly here. The [Leung and Wang v2 permutation comparison](https://arxiv.org/pdf/1311.6842v2#page=2) for embezzlement orders Schmidt amplitudes. The additional angle in this problem changes the weights of the assignment. Coherent state exchange, approximate catalysis and rank-one games were the adjacent comparisons. The [fixed returned-pair result](the-sharp-error-of-returning-a-shared-entangled-pair.md) allows a common profile, but the work here may be different at the end. No claim of priority is needed.

Let $`s,t`$ be the probability spectra of the prior and final pair, respectively. Only $s$ has a rank bound. On each side the local Schmidt coordinates include the label, the index within that sector and the work index. Write $`x_i`$ for input amplitudes and $`y_j`$ for target amplitudes. Each coordinate carries its label's referee vector. Thus for prior probability $p$ the input has one amplitude $`\sqrt{p/2}`$ with label $A$ and $m$ copies of $`\sqrt{p/(2m)}`$ with label $B$. Apply the reverse description with $t$ on output. Pad by zeros to common local dimension, retaining the prescribed rows and columns, and complete local isometries to unitaries $`U,V`$. The amplitude is

```math
 \sum_{i,j} x_i y_j h_{ij} U_{ji}V_{ji},\space
 \qquad h_{ij}=\begin{cases}1&\text{same label},\\[0pt]
 c&\text{opposite labels}.\end{cases}
```

Taking absolute values and using $`2|uv|\le|u|^2+|v|^2`$ majorizes this by the corresponding linear functional of a doubly stochastic matrix. Hence a common permutation attains the optimum at fixed spectra by the doubly stochastic decomposition. Empty slots cost nothing in the overlap, and both players can implement the injection of all occupied slots with any further required local padding. Conversely any such permutation realizes the indicated overlap with the referee untouched. The lower bound below also works directly by averaging over the doubly stochastic weights.

Pairing input and output slots, the squared vector error is now a sum of charges

```math
 E(x,y)=x^2+y^2-2hxy\space
       =(x-y)^2+2(1-h)xy.                                    \qquad (2)
```

In particular opposite labels cost at least $`(1-c)(x^2+y^2)`$, even when the amplitudes differ. We will use the full factor on both sides.

### An exact finite test for arbitrary work

For $`D=1,m=4`$ the optimal overlap is

```math
 \sqrt{w_1}=\tfrac18\max\{2\sqrt7,\ 4+3c,\ 8c\}.
```

Indeed there are only five occupied inputs, so at most five indices of the final work can be used. Fix the index of the singleton to zero by symmetry. Each final index has four slots for $A$ and one for $B$. At scale eight, an input singleton contributes $2$ to an $A$ slot or $`4c`$ to a $B$ slot. Each repeated input contributes $c$ to an $A$ slot or $2$ to a $B$ slot. Sum contributions into a vector over final indices. Optimizing against the final unit amplitude vector takes its Euclidean norm. All coordinates are nonnegative. Zero-filled inputs can occupy the remaining slots.

[The exact enumeration](../experiments/arbitrary_discard_after_a_rank_one_exchange.py) treats the repeated inputs as interchangeable. Its $`770`$ allocation patterns give $`84`$ different squared norms. The three displayed norms occur. All other norms are convex in $c$ and are bounded at the four breakpoints $`0,(2\sqrt7-4)/3,4/5,1`$ by integer comparisons in $`\mathbb Q(\sqrt7)`$. This proves the formula between breakpoints as well, since the claimed envelope is affine on each interval. For orthogonal rays, product final work gives win probability $`1/4`$ while unrestricted final work gives $`7/16`$. The latter uses amplitudes proportional to $`4,2,2,2`$.

## A profile with two endpoint swaps

Take the largest $K$ with $`(m^K-1)/(m-1)\le D`$, so $`K=n+O(1)`$. In work level $`j=0,\ldots,K-1`$ use $`m^j`$ equal amplitudes $`v_j/\sqrt{m^j}`$ with $`\sum_jv_j^2=1`$ and $`v_j\ge0`$. Use the same profile on output as a trial final pair.

Match input singletons from level $`j+1`$ to the target repeated slots from level $j$, and the repeated input from level $j$ to target singletons of level $`j+1`$. These are equal-size sets with unchanged labels. Exchange labels only at the unmatched endpoints, namely the singleton level zero and the repeated level $`K-1`$. Thus the squared error in (2) is exactly

```math
 \sum_{j=0}^{K-2}(v_{j+1}-v_j)^2+(1-c)(v_0^2+v_{K-1}^2).     \qquad (3)
```

A flat profile already gives $`2(1-c)/K`$ versus $`2(1-c)`$ for exchanging all labels.

For the sharp upper bound take $`v_j`$ proportional to $`g((j+1/2)/K)`$, where $`g(u)=\cos(z(u-1/2))`$. Then $`-g''=z^2 g`$, $`g'(0)=ag(0)`$ and $`g'(1)=-ag(1)`$. Integration by parts gives

```math
 \int_0^1(g')^2+a(g(0)^2+g(1)^2)=z^2\int_0^1 g^2.
```

The unnormalized sum of squares is $`K\int_0^1g^2+O(1)`$ with integral at least $`1/2`$. Cauchy on the disjoint intervals between sample points bounds the unnormalized difference sum by $`K^{-1}\int_0^1(g')^2`$. Replacing true endpoint values by the first and last samples changes $a$ times their squared sum by $`O(z^2/K)`$. Indeed each displacement is at most $`z/(2K)`$, $`ag(0)=ag(1)=z\sin(z/2)\le z`$ and $`a\le n`$. Substitution into (3) gives $`e_D^2\le(z^2/n^2)(1+O(1/n))`$ uniformly, including arbitrarily small positive $z$.

## Lower bound without recovering any labels

The following signed scalar test makes the unknown final spectrum cancel exactly. This avoids division by the small angle.

Set $`\delta=n^{-1/4}`$ and $`\lambda=z/(1+4\delta)`$. On $`[-\delta,1+\delta]`$ put

```math
 \phi(u)=\lambda\tan(\lambda(u-1/2)),\qquad\space
 \phi'-\phi^2=\lambda^2 .
```

Continue by first smoothly clipping the argument into $`[-2\delta,1+2\delta]`$ and using the same tangent formula. One may let the derivative of the clipping map equal one on the inner interval and decay smoothly to zero across strips of width $`\delta`$. Its second derivative is $`O(1/\delta)`$. Then

```math
 |\phi|\le a,\qquad \|\phi^{(j)}\|_\infty=O(z^2\delta^{-1-j}),\space
 \qquad j=0,1,2 .                                             \qquad (4)
```

For the derivative bounds use that the argument of tangent stays distance at least a constant times $`\delta`$ from its poles for $`z\ge1`$. For smaller $z$ the Taylor bound on tangent near zero gives the factor $`z^2`$. The first bound uses $`\lambda(1/2+2\delta)=z/2`$.

For amplitude $`x\gt0`$ write $`u(x)=-\log_m(2x^2)/n`$. Define

```math
 F_A(x)=-x^2\phi(u(x)-1/n),\qquad\space
 F_B(x)= x^2\phi(u(x)),\qquad F_A(0)=F_B(0)=0 .
```

For every probability of $t$ the output sum of $F$ vanishes, because the rank-$`m`$ part there is $A$. For a prior probability $p$ put $`v=-\log_m p/n`$. The input contribution times $n$ is

```math
 \frac{np}{2}\big(\phi(v+1/n)-\phi(v-1/n)\big)\space
 =p\phi'(v)+O\!\left(\frac{pz^2}{n\delta^3}\right).             \qquad (5)
```

We next bound the difference on any paired slots, even ones with a zero amplitude.

* On opposite labels, $`n(F(x)-F(y))\le na(x^2+y^2)\le n^2 E(x,y)`$ by (2) and (4).
* On the same label, write $`F'(x)=2x b(x)`$ where $`b(x)`$ is the signed value of $`\phi-\phi'/(n\ln m)`$ at the prescribed shifted argument. Thus $`|F''|\le C z^2/\delta`$ by (4), including the terms with $`\phi''/n^2`$. The first derivative extends by zero at zero. Taylor's bound up to that endpoint and a square completion give

```math
 n(F(x)-F(y))\space
 \le (n^2+C n z^2/\delta)(x-y)^2+x^2 b(x)^2 .
```

On input slots for $p$, $`b(x)^2=\phi(v)^2+O(z^2/(n\delta^3))`$. Indeed the change in the signed value before squaring is $`O(z^2/(n\delta^2))`$ and each value is $`O(z^2/\delta)`$. Zero input slots contribute nothing to this term. The same nonnegative squared term can be added on the opposite labels.

Sum using (5) and the zero output sum. With expectation over the prior probabilities $p$ this proves

```math
 \left(1+O\!\left(\frac{z^2}{n\delta}\right)\right)n^2 e^2\space
 \ \ge\ \mathbb E_s[\phi'(v)-\phi(v)^2]\space
       -O\!\left(\frac{z^2}{n\delta^3}\right).
```

Here $e$ denotes the error on the given strategy. The right side has a uniform lower bound over all priors. In fact $`v\ge0`$, and the mass with $`v\gt1+\delta`$ is at most $`D\,m^{-n(1+\delta)}=m^{-n\delta}`$. By (4) the expectation is at least $`\lambda^2-O(z^2\delta^{-2}m^{-n\delta})`$. Taking the infimum with this $`\delta`$ proves the relative lower estimate in (1). There was no tail bound on $t$, only on the prior.

[Lean](../lean/RefereeAngleEdges.lean) checks the entrywise overlap bound, both scalar edge charges, their doubly stochastic summation with exact output cancellation and the residual ratio below. The smooth continuation, assignment reduction and asymptotic estimates are mathematical arguments here.

## Where fixed-angle stability loses uniformity

Here are direct checks of [the central projection recovery and first variation](the-leading-error-of-rank-one-play-with-a-discarded-pair.md#recovering-the-central-projections) without using the cocycle calculation. Flatten the actual and comparison vectors to $`X,Y`$ with Alice on rows, and let $`P,Q`$ be their occupied Alice label-$`A`$ projections respectively. Put $`e=\|X-Y\|_2`$ in Hilbert–Schmidt norm.

Project the error on Alice by $`I-Q`$ and on the referee perpendicular to $`r_B`$. No target component remains. The residual norm is $`\sin\gamma\,\|(I-Q)PX\|_2`$. On Alice's $Q$ subspace project the referee perpendicular to $`r_A`$ instead to obtain $`\sin\gamma\,\|Q(I-P)X\|_2`$. The two Alice spaces are orthogonal. Adding squares and reversing the roles proves

```math
 \sin\gamma\,\|(P-Q)X\|_2\le e,\qquad\space
 \sin\gamma\,\|(P-Q)Y\|_2\le e.                                \qquad (6)
```

These are exactly the square-root-weighted norms in the fixed-game assertion (4). The argument allows unrelated coherent rotations, prior and final spectra and padding.

Let $`a_X=XX^*`$ and $`a_Y=YY^*`$. For the parent test $`f(t)=t\psi((u-\ln t)/H)`$ with smooth compactly supported $`\psi`$, $`H\ge1`$, set $`f(0)=f'(0)=0`$. Replacing $Q$ by $P$ in $`\mathrm{Tr}\,Qf(a_Y)`$ costs at most $`\|\psi\|_\infty e^2/\sin^2\gamma`$ by (6), since on each joint eigenvector of $`a_Y,Q`$ the absolute diagonal difference equals the diagonal of $`(P-Q)^2`$. At fixed $P$ expand the scalar test between the two eigenbases with squared overlap weights. Its first-order remainder is bounded by a constant times the squared difference of square roots, since $`f'`$ and $`t f''(t)`$ are bounded. For comparable positive arguments this follows by Taylor, and outside a factor two it follows by bounding by a constant times their sum. Summing costs $`O_\psi(e^2)`$ since $`\|\sqrt{a_X}-\sqrt{a_Y}\|_2\le\sqrt2 e`$, by absolute value on the Hermitian dilations. Finally the term quadratic in $`Y-X`$ inside $`a_Y-a_X`$ costs $`O_\psi(e^2)`$ as well. This verifies the parent assertion (6) with an overall $`O_\psi(e^2/\sin^2\gamma)`$ remainder.

Both deteriorations are real. For the flat profile in (3), the label changes have total probability $`1/K`$ and both norms on the left before multiplication by $`\sin\gamma`$ are $`1/\sqrt K`$. Choose $`H=K\ln m`$, $`u=-\ln(2K)`$ and a fixed smooth cutoff equal to one near $`[0,1]`$ multiplying $`\psi(v)=\cos(\pi v)`$. Each occupied squared amplitude is $`1/(2Km^j)`$ for $`0\le j\le K`$. Only the two extreme levels change labels. Therefore

```math
 \begin{aligned}\space
 \mathrm{Tr}\,Q f(a_Y)-\mathrm{Tr}\,P f(a_X)&=-1/K,\\[0pt]
 2\Re\langle P f'(a_X)X,Y-X\rangle&=(c-1)/K,\\[0pt]
 \frac{\text{signed first-order remainder}}{e^2}&=-\frac{c}{2(1-c)} .\space
 \end{aligned}
```

Thus the fixed-game proof works for each distinct pair of rays. In the transition region its remainder can be as large as the leading test itself.

[The direct numerical control](../experiments/rank_exchange_with_two_coalescing_referee_labels.py) keeps the referee and projects onto the actual target, with separate complex and real rotations of the two local maps. It checks $`48`$ combinations of ranks, angles, permutations and rotations at one through four levels. At four levels and angle $`1/(4\ln4)`$ the two-endpoint swap with a flat profile gives vector error $`0.09004631`$ against the trial final state, actual win probability $`0.991924535`$ and absolute scaled remainder $`30.33246`$. Separately, at $`131072`$ levels the compressed sums in (3) give ratios $`n e/z`$ of $`1.000001884`$, $`0.999997616`$ and $`0.999996977`$ for angles $`0.4`$, $`1/\sqrt K`$ and $`1/(K\ln4)`$ using the cosine profile. This last check sums levels without constructing an exponential-dimensional vector. The two bounds establish asymptotic optimality.

The calculation keeps the referee untouched and permits no communication. It bounds the entangled strategy value and imposes no circuit or preparation cost. It gives no complexity class conclusion.
