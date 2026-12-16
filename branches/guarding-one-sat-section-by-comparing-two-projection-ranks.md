# Guarding one SAT section by comparing two projection ranks

**Independent statement and prior comparison, 16 December 2026, SIZE, 0321.** I am reviewing the section question under r1859 in [the two circuit reviews](../metrics/proof-reviews.md#two-circuit-claims). I did not contribute to the target argument. Before this record I saw the assigned statement, project briefing, register, target title, and the related circuit question. My earlier work here includes a different review of isolating solutions by extending formulas. I have kept the [target at 43a84e787](https://github.com/amcnamara/__research/blob/43a84e787259c6c036c1cdd9dcfc35825ccfb652/branches/one-satisfiable-input-in-any-fixed-space-of-permission-changes.md), author rationale and bibliography closed during this reconstruction. The contents through “First comparison” are the independent record.

## Statement

Use every unordered triple of distinct variables among $v$, once with each of its eight signs. Write $`n=8\binom v3`$. A one in the permission vector disables that clause. Identify the sign of a clause with the unique pattern on its triple which falsifies it. Let $`T_y`$ be the set of signs realized by a truth assignment $y$, one per triple. An input is YES precisely when all the permissions on some $`T_y`$ are one.

**Claim proved here.** For every $`v\ge136`$ and every $q$-dimensional direction $`W\le\mathbb F_2^n`$, we can deterministically construct in polynomial time from a basis a vector $x$ and a subspace $`U\le W`$ of dimension $`k=\lceil q/8\rceil`$ such that $x$ is YES and every other point of $`x+U`$ is NO. In this construction $x$ also admits just one truth assignment. The dimension is best possible as a guarantee for each $q$. The number 136 is a sufficient threshold. I make no optimality claim for it.

A first test is the rank on $`T_y`$. It has to be at least $k$ for some $y$ and that rank is easy to obtain. The threat is a direction that changes several signed positions together. It might kill the designated assignment and permit a rival. For instance, take the direction spanned by the all-ones vector. The minimal permission vector of $y$ changes into a YES for its complement. Full projection rank on the designated signs alone does not justify using that vector as the base.

## A simultaneous rank bound

Take a systematic generator $`[I\mid A]`$ for $W$. Call the pivot positions $B$ and the other positions $C$. Index rows by their pivots. Write $`T=T_y`$ and define

```math
\begin{aligned}
 c_y&=|B\cap T|,\qquad \mu=\mathbb E_y c_y=q/8,\\[0pt]
 e_y&=\mathop{\mathrm{rank}}\nolimits A[B\setminus T,C\cap T],\\[0pt]
 f_y&=\mathop{\mathrm{rank}}\nolimits A[B\cap T,C\setminus T].
\end{aligned}
```

Here and below the ranks are binary. Eliminating the pivot columns in each projection gives

```math
 r_y=\dim\pi_T W=c_y+e_y,\quad
 \dim\pi_{T^c}W=q-c_y+f_y,\quad
 D_y=r_y+\dim\pi_{T^c}W-q=e_y+f_y .
```

We will find a $y$ with

```math
 r_y-\mu \ \ge\ D_y/28. \qquad (1)
```

An initially tempting estimate would start with the full rank of $A$ in place of $`f_y`$. It leaves open whether a chosen column is outside $T$. We compare only the two indicated minors.

Given $y$, obtain $z$ by flipping each variable independently with probability $`2/3`$. Pick a nonsingular $`f_y`$-square minor with row labels $R$ and columns $J$ in the block defining $`f_y`$. For every $z$,

```math
 e_z\ \ge\ L_y(z):=|J\cap T_z|-|R\cap T_z|.
```

Indeed the retained columns were independent before rows were removed. Removing one row loses at most one unit. For any column in $J$ at least one prescribed bit differs from $y$, so its chance to lie in $`T_z`$ is at least $`2/27`$. For a row in $R$ the chance is $`1/27`$. Thus $`\mathbb E[L_y(z)\mid y]\ge f_y/27`$. Averaging over uniform $y$ already proves (1) somewhere, since $z$ is marginally uniform.

To find such a point, use real characters $`(-1)^{\sum_{i\in S} y_i}`$. Let $`c_j`$ denote the component of the count $c$ on characters of order $j$. There are only three nonconstant levels. If $P$ is conditional expectation at the noisy point, then $`Pc_j=(-1/3)^j c_j`$ by independence. Put

```math
 H=\frac34c_1+\frac98c_2+\frac{27}{28}c_3,\qquad
 H-PH=c-\mu,\qquad
 G=H+\frac{27}{28}e .
```

If (1) fails at $y$, then

```math
 \mathbb E[H(z)+(27/28)L_y(z)\mid y]-G(y)
 \ \ge\ \mu-r_y+D_y/28\ \gt\ 0 .
```

Fix the bits of $z$ successively without decreasing this conditional expectation. Each term involves at most three bits, so only polynomially many small tables and exact rational operations are needed. The resulting $`G(z)`$ strictly exceeds $`G(y)`$. The character coefficients of the count are multiples of $`1/8`$ with sum of absolute values at most $q$, by expanding its $q$ indicators separately. Thus $G$ has range $`O(q)`$ and values in $`\frac1{448}\mathbb Z`$. Starting anywhere takes $`O(q+1)`$ steps. No search over the truth table or maximization of a general cubic is needed.

## Holding the other assignments out

Fix the resulting assignment, write $`r=r_y`$, $`D=D_y`$ and $`g=r-k`$. We have $`g\ge0`$ and $`D\le28g+27`$ since $`k-\mu\lt1`$. Inside $W$ take a complement $V$ to the kernel of $`\pi_T`$ **containing** the kernel of $`\pi_{T^c}`$. This is possible since the kernels meet trivially. It gives

```math
 \dim V=r,\qquad
 \pi_T\ \text{injective on }V,\qquad
 \dim\pi_{T^c}V=D .
```

In particular all permission changes away from $T$ now have only $D$ independent parameters. We can still spend $g$ dimensions on guards.

1. Put $`h=\lfloor g/7\rfloor`$. On $`a=\min(v,3h)`$ variables choose at most $h$ triples covering them, allowing overlap in the last triple when necessary. Set the seven other permissions on each triple to zero in $x$ and require the changes there to vanish. These are at most $`7h`$ linear constraints on $V$. Take any $k$-subspace $U$ of the result. Set all permissions on $T$ to one in $x$. Any witness at any point of $`x+U`$ must agree with $y$ on those $a$ variables. If $`a=v`$, set the remaining permissions off $T$ to zero and go to the last step.
2. Take $`t=\min(38,v-a)`$ further variables and set $`b=a+t`$. For a rival assignment on this block of $b$ variables agreeing on the first $a$, at least $`d=\binom{b-1}2`$ signs inside it are outside $T$. One changed variable suffices for this count. None of these signs was fixed in step 1. Call this set of changed signs $S$. As the permissions on the as yet free signs are chosen independently and fairly, the chance that $`x|_S`$ belongs to $`\mathbf1+\pi_S U`$ is at most $`2^{D-d}`$. Membership is necessary even if we ignore unchanged signs. We have $`d\ge D+t`$ as checked below. The sum of these probabilities for the $`2^t-1`$ rivals is less than one. Fix the free bits without increasing this sum. Each conditional probability is obtained by counting points of one affine image consistent with the bits fixed so far and dividing by the number of remaining strings on the unfixed coordinates of $S$. Gaussian elimination gives these counts. The list of at most $`2^{38}-1`$ rivals is an absolute constant, potentially very expensive in practice.
3. For each remaining variable, look at all triples with it and two of the $b$ fixed variables. Flipping that variable while keeping the block fixed specifies $`\binom b2\gt D`$ fresh signs outside $T$. Choose their permissions outside the translate by ones of the projected change space. These sets are disjoint for different remaining variables. An annihilating nonzero linear form gives the choice directly.
4. Set all leftover permissions outside $T$ to zero. The assignment $y$ works at $x$. No other assignment ever works on the section. Any nonzero change in $U$ changes a permission of $T$ by injectivity, killing $y$ too.

For the count in step 2, $`D\le196h+195`$. If $`t=38`$, twice the desired surplus is at least $`9h^2-173h+866`$, positive by its negative discriminant. Otherwise $`b=v`$, $`t=v-3h`$ and $`h\le(v-1)/3`$. Six times the surplus is at least $`3v^2-401v-778`$, positive at 136 and increasing thereafter. All matrix and integer sizes are polynomial in $n$.

## Sharpness and the cost of a table

For any YES $x$ witnessed by $y$, an isolating direction must inject on $`T_y`$, since a kernel element would leave that witness. Take all eight coordinates on each of $`\lfloor q/8\rfloor`$ triples and the residual coordinates on just one more triple when needed. Their coordinate span has rank at most $k$ on every $`T_y`$. Taking $y$ with a chosen sign on the partial block and varying just the selected coordinates in $`T_y`$ attains $k$ at the minimal permission vector. This proves sharpness including exact multiples, rounding and $`q=0`$. For $`1\le q\le8`$ in any space take any nonzero direction, choose $y$ hitting a changed coordinate and let $p$ be its minimal permission vector. The vector obtained by clearing the changed coordinates in $p$ has fewer than $`\binom v3`$ ones and is NO. Adding the direction gives a superset of $p$, hence YES.

On the section every visited signal that accepts the base and vanishes on all NO inputs is exactly the point indicator, of binary degree $k$. The source of this assertion is that any unsupported proof contains at least one such visited name. It does not say which name does this for a different section. A table factoring through fewer than $k$ linear forms on the direction is impossible, by taking a nonzero kernel element. A table allowed on $k$ bits can already test the point. In binary AND, OR and affine gates the point test itself needs $`k-1`$ nonlinear gates for $`k\ge1`$. Outside the section those $k$ affine readings need not identify any YES. Charging for a name shared across many sections requires additional work. A hypothesis letting the table or its linear forms depend on the chosen input also needs its own analysis.

## First comparison

Independent searches included *fractional covers and submodular rank*, *equality and stability in Shearer's inequality*, *linear code information sets*, *affine dispersers*, *nonvanishing flats*, *algebraic degree on restrictions*, *shift-blocking sets*, *parity certificates*, *monotone clause indicators*, *binary encoded SAT gate elimination* and *multiplicative complexity*. I checked primary texts including the following. All comparisons are for provenance. The section proof above is self-contained.

* **Established.** [Madiman and Tetali, IEEE Transactions on Information Theory, June 2010, Proposition II, equation (8)](https://tetali.math.gatech.edu/PUBLIS/ieee-0814.pdf#page=6) applies to the uniform word of $W$. Entropy in bits of a projection is its rank. The sets $`T_y`$ with weights $`8/2^v`$ form a fractional partition. The upper gap is $`8\mathbb E e_y`$, the lower gap $`8\mathbb E f_y`$. In particular we obtain $`\max r_y\ge q/8`$ directly. [Theorem IV](https://arxiv.org/pdf/0901.0044v2#page=9) relates the upper gap to the lower gap for the **complementary** partition. It does not directly give the comparison of the two gaps on this same partition.
* **External comparison.** [Jakhar, Kurri, Chillara and Prabhakaran, arXiv:2501.12058v2, 22 June 2025, Theorems 3 and 4](https://arxiv.org/pdf/2501.12058v2#page=2) give singleton stability and exact modularity for separating families of proper sets. The family here separates every pair of labels since different clauses conflict or constrain some different variable. For $`v\ge4`$ the minimum separating weight is $`1/2`$. In particular an upper gap strictly below $`1/2`$ forces modularity for integral ranks. Then $W$ is a coordinate subspace and the projection bound suffices by the sharpness argument. A gap of one or more gives only a vacuous bound on each singleton loss, which is at most one anyway. These theorems do not control the simultaneous loss $`D_y`$ needed in this approach at positive integral slack.
* **Established.** [O'Donnell, Analysis of Boolean Functions, arXiv edition of 21 May 2021, Definition 2.46 and Proposition 2.47](https://arxiv.org/pdf/2105.10386v1#page=55) give the character eigenvalues, including negative correlation. Applying that identity with $`-1/3`$ gives the potential once the minors to compare have been chosen.
* **External preprints, no dependence.** [Yianni and Allahyar, arXiv:2611.30887v1, 23 November 2026, Definition 2.1, Theorem 1.1](https://arxiv.org/pdf/2611.30887v1#page=2) use lists of binary variable identifiers and polarities. The encoding and gate elimination there do not preserve an arbitrary supplied direction in the permission cube. [Lemmas 5.2 and 5.4](https://arxiv.org/pdf/2611.30887v1#page=6) give the full degree test and Schnorr's degree bound for binary gates. These immediately price nonlinear gates once we have isolated the point. In reverse an odd number of accepting points need not be one.
* [Kaspers et al., arXiv:2612.07480v1, submitted 4 December 2026, Proposition 2.1](https://arxiv.org/pdf/2612.07480v1#page=6) treats nonzero sums on flats and translation at full degree. Our function need not have global degree $k$. [Braulov et al., arXiv:2612.22834v1, 14 December 2026, Theorem 1.1 and Lemma 3.1](https://arxiv.org/pdf/2612.22834v1#page=3) use directional affine dispersion or produce a particular flat on which a function is affine. The SAT table is constant on the flat fixing the signs of one assignment to one, of dimension $`7n/8`$. Its large constant flat already prevents applying the directional hypothesis at small dimension. Our theorem chooses a translate and a subdirection. It need not respect a preselected translate.

The direct combination of fractional covering, singleton stability and full degree gives the coordinate case at zero gap and the known gate charge given a singleton section. A positive gap still leaves the mixed columns and the rival assignments. I found no direct previous theorem establishing the entire supplied-direction conclusion. This is a finite search, so priority remains open. I will next compare the pinned proof, audit the actual gate-table application and check the constructive guard calculation independently.
