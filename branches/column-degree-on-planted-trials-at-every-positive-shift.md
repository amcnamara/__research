# Column degree on planted trials at every positive shift

**Every sufficiently narrow common test needs many independent high-degree directions.** This statement allows an arbitrarily small positive margin. It concerns the values of the test's slacks as functions of the maximal feasible assignments. It does not require the test to compute or output those functions.

Use the [planted public rows](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input) at `87b3d5046`. For a connected cubic bipartite graph of edge expansion at least $1/16$ with one edge subdivided, let $m$ count the resulting edges. The public bit at the subdivision forces the wrong total parity on the trial. All original vertex requests are even. The sibling has the all-zero edge assignment. Use every injection $`\phi`$ of the edges into $N$ free names. The entry $`H_{\phi,x}`$ counts violated predicates on $`x\in\{-1,1\}^N`$ with the trial fixed. This equals the number of lost clauses. The columns are actual maximal public activations, taking all proper clauses satisfied by the assignment including the trial. Each forces its full word. These two sets of rows and columns require decisions only at forced choices.

Suppose the following identity holds with nonnegative real coefficients and **common nonnegative column functions**.

```math
 H_{\phi,x}-\epsilon_\phi
    =\sum_{i=1}^r a_{\phi i} q_i(x),\qquad
      0\lt\epsilon_\phi\le 1 .
```

For $`d\ge3`$ define

```math
 k_d=\dim\mathop{\mathrm{span}}\nolimits
 \left\{ \big(\widehat q_i(T)\big)_{i=1}^r:
                 T\subseteq[N],\ |T|\gt d\right\}.
```

For integer parameters the result is

```math
\begin{aligned}
 &m\ge2^{19},\qquad z\ge1,\qquad D=\lfloor m/256\rfloor,\qquad
  3\le d\le D/2,\qquad N\ge 2^{2^{25}z}md\\[0pt]
 &\hspace{25mm}\Longrightarrow\qquad
 \sum_{j=1}^{k_d+1}\binom rj\gt 2^{mz}.
\end{aligned}\qquad (1)
```

In particular if every factor has degree at most $d$, its width exceeds $`2^{mz}`$. For degree three and $z=1$ take $`m=\Theta(N)`$ and obtain an exponential lower bound in $N$. The necessary graph sizes within a constant factor are available by the [two-lift comparison](tiny-shifts-on-the-planted-public-activation-rows.md#statement-and-public-input). At zero shift the unshifted count itself is a sum of the individual violated predicates, with a dictionary of at most $`\binom N2+\binom N3`$ functions of degree at most three. Positive shifts are essential.

The previous tiny-shift proof [allows general factors](tiny-shifts-on-the-planted-public-activation-rows.md#one-injection-for-all-factors). At every positive shift (1) imposes a tradeoff with $k_d$. It gives no superpolynomial width bound for unrestricted $k_d$. A single row can use its own shifted count, a nonnegative function of degree three.

## All positive leaves, however rare

We grant the graph estimates and the signed functional from the [cut and pruning argument](tiny-shifts-on-the-planted-public-activation-rows.md#local-tests-and-conditioning). In brief, on up to $D$ edges move the parity defect to the component containing more than half the vertices and use the marginal of the uniform solution with this changed charge. The resulting consistent laws define $`\Lambda`$ on characters of degree at most $D$, extended by zero above it. The empty character has value one and the violated count has value zero. Outside the planting, average the variables uniformly first.

Write $`C=2^{|B|}1_{x_B=b}`$ for an answer on exposed edges $B$. For any disjoint $T$, the signed moment $`\Lambda(C\chi_T)`$ vanishes unless $T$ is a cut after deleting $B$. For $`|T|+|B|\le D`$ its absolute value is bounded by $`\Lambda(C)`$, even when this is zero. This is the relative estimate used in [Kothari, Meka and Raghavendra, version 4, Lemmas 4.2 and 4.3](https://arxiv.org/pdf/1610.02704v4#page=14). [Part, version 1, Proposition 4.4 and Appendix B](https://arxiv.org/pdf/2611.01055v1#page=50) lower bounds planted nonnegative rank with an error budget. [Chan, Lee, Raghavendra and Steurer, Lemma 3.3](https://arxiv.org/pdf/1309.0563#page=14) controls low frequencies by entropy. Here a small retained probability or a high-frequency remainder could consume the entire shift. We need a sign with no additive error.

Suppose first $`k_d=0`$. Normalize each nonzero factor by its uniform mean. At **every** positive-probability answer under that factor, fix the exposed bits and renormalize to mean one on the unexposed ambient cube. The resulting $q$ still has ordinary Fourier degree at most $d$. Its support can involve every remaining variable. By [Bonami's lemma](https://arxiv.org/pdf/2105.10386#page=250) and interpolation,

```math
 \|q\|_2\le\|q\|_1^{1/3}\|q\|_4^{2/3}
       \le 3^{d/3}\|q\|_2^{2/3},\qquad \|q\|_2\le3^d .
```

For $`1\le t\le d`$ take $`\theta^2=t/d`$. By [Boolean hypercontractivity](https://arxiv.org/pdf/2105.10386#page=261),

```math
 \sum_{|S|=t}|\widehat q(S)|^2
 \le\theta^{-2t}\|q\|_{1+\theta^2}^2
 \le (d/t)^t \|q\|_2^{4\theta^2/(1+\theta^2)}
 \le (81d/t)^t .
```

The first inequality uses the noise operator, multiplying each coefficient of degree $t$ by $`\theta^t`$. The remaining levels above $d$ vanish. The calculation involves no inverse power of the event's probability.

## A common injection

At each positive node give a residual cut $T$ of size $t$ weight $`|\widehat q(\phi(T))|`$. A sum at most one certifies nonnegative value for that leaf. Indeed average out the unused unexposed bits. Only residual cuts survive in the conditional Fourier expansion against $`\Lambda(C\,\cdot)`$. Provided $`|B|\le D/2`$, all terms have $`|B|+t\le D`$. The constant term $`\Lambda(C)`$ absorbs the sum of the possible negative terms. A leaf of zero ordinary probability contributes zero directly. This case differs from positive ordinary probability with zero signed cylinder mass. In the latter case all surviving moments vanish.

Charge an exposure by $t$, then expose all the additional edges required by [pruning](tiny-shifts-on-the-planted-public-activation-rows.md#keep-the-residual-cut-count-small). At total charge $`u\lt l=\lfloor m/2^{18}\rfloor`$ there are at most $`194u\le D/2`$ exposed edges and at most $`(2^{536}\sqrt m)^t`$ available cuts of size $t$. Charge reaching $l$ as failure.

Under a uniform injection, at a **prescribed** prefix of role sets and answers, condition only on the exposed images. A further prescribed cut has a uniform image among the remaining positions. By the level bound and $`\binom{N-|B|}{t}\ge(N/(2t))^t`$, its expected weight is at most $`(16\sqrt{d/N})^t`$. Thus the sum of weights of the next cuts of size $t$ has expectation at most

```math
 \left(2^{540}\sqrt{md/N}\right)^t
       \le 2^{-2^{23}zt}.
```

Use the [full path sum](tiny-shifts-on-the-planted-public-activation-rows.md#one-injection-for-all-factors), expanding even at potential stops and assigning weight zero to moves below ordinary null events. For a prescribed composition of the final charge and a prescribed full string of answers in role order, multiply these bounds. Indeed each charged weight uses only the current images and those of the prescribed cut. After exposing the pruning images the induction applies uniformly to the remaining composition. No cut is selected for being the largest before this averaging. Each path is represented among at most $`2^m`$ compositions and $`2^m`$ answer strings.

If $`r\le 2^{mz}`$, the expectation of the total cutoff weight over all paths of all factors is bounded by

```math
 2^{mz+2m-2^{23}zl}\le 2^{-8mz}\lt1 .
```

For one common injection every factor therefore admits a successful tree. At a node with sum greater than one, if every positive-weight cut had an answer whose continuation cost was at least one, the full path cost there would exceed one. This gives the induction, with boundary cost one. Different factors may use different trees. The earlier [Lean tree argument](../lean/WeightedExposureOfACut.lean) applies unchanged.

Each factor is the sum over its leaves of the normalized cylinder times the conditional function weighted by the ordinary factor probability of the leaf. Thus $`\Lambda`$ is nonnegative on every column function at this placement. The corresponding row requires $`-\epsilon_\phi\lt0`$, proving the zero-tail case of (1).

## How many directions can cancel?

Let $W$ be the space defining $k_d$. Every coefficient row of the factorization annihilates $W$ because the shifted count has degree at most three. Intersect the nonnegative orthant in $`W^\perp`$ with the hyperplane requiring sum one. Every nonzero coefficient row is a positive multiple of a convex combination of vertices of this bounded section.

At a vertex its positive coordinates have independent columns in the matrix of $`k_d+1`$ defining equations. Otherwise a small perturbation of both signs is possible. There is at most one vertex per such support. Each vertex mixes the original factors into a nonnegative column function whose coefficients above $d$ vanish. Keeping these functions and decomposing all the rows gives a common representation of degree at most $d$. The preceding bound on its width proves (1). In particular, for $`r\ge2`$,

```math
 (k_d+1)\log_2(r+1)\gt mz ,
```

by encoding a support as a sorted list with blank padding. This counts independent directions after all cancellations. Merely having many factors that contain the same high character need not help.

### Consequence for actual public lifts

Give a common body the [zero-face test](decision-faces-for-the-public-clause-activations.md#the-input-and-the-real-comparison) on activated clauses. Choose **any** feasible lift $`w(x)`$ for each of the maximal feasible assignments. Normalize the face slacks using this finite list. Adding permissions above the normalized slacks and fixing their values on the list to the assignment violation vectors preserves the test. Minimizing total loss at each false planted mask gives a positive margin by polyhedral projection. Farkas gives the displayed factorization with $`r\le s+3b+1`$, where $s$ counts original inequalities and $`b=8\binom{N+1}{3}`$. The factors are affine in the chosen lifts and the assignment violation bits. Each violation bit has degree at most three. Therefore the matrix of higher Fourier coefficients of the lift coordinates themselves has rank **at least** $k_d$.

For polynomial $s$, simultaneously for integers $`3\le d\le c\sqrt N`$ and sufficiently small absolute $c$, use $z=1$ and a graph with $`m=\Theta(N/d)`$. The public body answers all these graphs on the same assignment columns. The higher coefficient rank of every such lift is at least $`\Omega(N/(d\log N))`$. In particular some coordinate has degree $`\Omega(\sqrt N)`$, and after quotienting out cubic polynomials there are $`\Omega(N/\log N)`$ independent coordinates. This differs from [counting hidden variables](hidden-coordinates-for-a-public-forced-trial-at-any-margin.md), which allows all of them to have arbitrary dependence on assignments.

This is a necessary property of a **choice of lifts**, even a nonuniform one. A feasibility algorithm need never construct such a choice as a polynomial in the assignment bits. The result gives no general search or decision lower bound.

## Controls

[Exact Walsh routines](../experiments/degree_of_a_common_planted_column_factor.py) and [the activation replay](../experiments/check_degree_under_rare_and_null_conditioning.py), `388c8a2bc`, use the complete four-vertex graph with one edge subdivided, seven bits and $D=4$. This is a local control outside the size assumptions in (1).

* Fixing both root bits to zero has zero signed mass. All 16 characters of the five remaining bits through degree two have zero weighted moment. Two stars of degree three disjoint from the root edges have moment one. A cutoff beyond the local budget can fail.
* On seven uniform signs use the positive-mean nonnegative function $`6\cdot 2^j(1+x_1)+6+\sum_{i=2}^7x_i`$. All seven variables matter. Its negative-first-sign probability after normalizing is $`1/(2(2^j+1))`$. The corresponding conditional second moment is $`7/6`$ for $j=0$, $60$ and $800$. Across six test functions the two null notions disagreed on 144 cylinders, including 142 with positive ordinary mass.
* All 1,260 distinct forced placements were decoded from the public offsets. The own shifted count at shift one is nonnegative of degree three and has signed value minus one at its own placement. A fixed functional saw exactly one of them negative, 17 zero and the rest positive.
* For six unshifted counts take three copies of $`4H-2`$ per count. Add respectively the first of two independent characters, the second, and minus their sum, using degrees four and six. These remain nonnegative. Their average divided by four is $`H-1/2`$. The tail ranks at cutoffs three, four and six are two, one and zero. Canceling the two directions requires equal total weight on the three groups. Each of the 216 choices of one member per group gives a cubic sum.

[Lean](../lean/ConditioningLowDegreeActivationFactors.lean) at `5f93d14b2` checks leaf positivity, exact vanishing on null cylinders and the final contradiction from the mixture. The hypercontractive bound, path estimate and vertex argument are mathematical proofs above. The signed archive passed

```sh
python3 -B experiments/check_degree_under_rare_and_null_conditioning.py
(cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ConditioningLowDegreeActivationFactors.lean)
```
