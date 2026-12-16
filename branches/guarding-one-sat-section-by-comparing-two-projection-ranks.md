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

## What the equality construction costs

**Post-lock comparison, 16 December 2026.** The [supervisor's observation](../metrics/2026-12-16-circuit-review.md#cost-check-for-r1874-after-the-independent-comparison) after the [independent record](https://github.com/amcnamara/__research/commit/bbbceb41dab6b1bff01b9abaaad92eef3fa715d6) led me to check a converse on the *number* of names. The following proof uses the rank comparison (1).

Write $`h=td`$, with $`t\ge2`$, $`d\ge1`$ and $`h\le\binom v3`$. Give the circuit one **fixed** parity map of rank $`n-8h`$. Suppose that, on each answer of this map, each of its $s$ named bits has binary algebraic degree at most $d$. Count all names available for the test, including any free input polarities. Assume that at each YES some group of at most $t$ names is true there and never simultaneously true on a NO. This last hypothesis follows in particular if every accepting proof at every YES fails the support test in [the target](one-satisfiable-input-in-any-fixed-space-of-permission-changes.md). We will not need any circuit wiring.

**Claim.** For all sufficiently large $h$, with absolute constants and uniformly in the map,

```math
 (s+1)^t\ \ge\ \exp\!\big(\Omega(h^{1/3})\big).
```

Thus for fixed $`t\ge2`$, a polynomial number of names forces $`td=O((\log v)^3)`$ at equality. The hypothesis bounds the degrees of the available names themselves on each answer. An unrestricted circuit could have higher degree there. This argument does not handle the case $`t=1`$.

### Why a mixed kernel cannot be cheaper

Let $W$ be the kernel of dimension $`q=8h`$. If some $`r_y\gt h`$, there is such a $y$ also satisfying $`D_y\le28(r_y-h)`$. Indeed the proof of (1) gives nonnegative **mean** of $`28(r_y-h)-D_y`$, and every term with $`r_y\le h`$ is nonpositive. In the preceding construction take $`k=h+1`$, so $`D_y\le28(g+1)`$. The existence argument is short. When $`g\ge7\lceil v/3\rceil`$ use all guards. Otherwise, in the lift $V$ keep as much of the kernel off $T$ as possible while trimming to dimension $k$. Its rank off $T$ is at most

```math
 \max(0,D_y-g)\le 27g+28\le 189\lceil v/3\rceil+1 .
```

Adding $v$ gives at most $`\binom{v-1}2`$ for $`v\ge136`$. Give all permissions off $T$ independent fair bits. The union bound over the $`2^v-1`$ rivals, using just their new signs as in step 2, is strictly less than one. Thus a section of dimension $`h+1`$ isolates a YES. On that section the product for its chosen group has degree at most $h$ and would be one only at the base. This is impossible by summing over the cube in the binary field.

In the remaining case $`r_y\le h`$ for every $y$. Since $`r_y=c_y+e_y`$ and $`\mathbb E c_y=h`$, every $`c_y=r_y=h`$ and every $`e_y=0`$. The comparison gives $`\mathbb E f_y=0`$ too. In fact $`A=0`$ in the systematic generator. For a proposed nonzero entry, its row and column are two distinct signed positions. The column occurs on some assignment missing the row, since the two incidence sets are distinct and have the same size. This would give $`e_y\gt0`$. We conclude that $W$ varies just the coordinates of a set $Q$ of size $`8h`$, with precisely $h$ of them in every $`T_y`$. The signs in $Q$ need not come in complete blocks of eight.

### A bound on sharing two words

We will require a proper ternary formula on the same $v$ variables. Its clauses may also use signs in $Q$. Fix all the other coordinates according to this formula, thereby choosing one answer of the map. Within $Q$ keep the required clauses at zero. All other positions in $Q$ are allowed to vary freely. Write $S$ for the subset of these positions set to one. Every assignment satisfying the formula needs exactly $h$ positions $`J=T_y\cap Q`$, all among the free ones. Conversely an assignment working at $S$ satisfies the formula. So acceptance on this face is precisely containment of at least one such $J$.

Consider two different minimal sets $J$ and $K$ such that $`J\cup K`$ contains no third minimal set and $`|K\setminus J|\gt d`$. One list of at most $t$ names, simultaneously true only on YES inputs, cannot cover both. To see this, fix all positions outside $`J\cup K`$ on the face to zero. The product $P$ of the listed names has degree at most $h$. On words of weight at most $h$ it would vanish except at $J$ and $K$. The unique multilinear representation through degree $h$ is then

```math
 P(S)={\bf1}_{J\subseteq S}+{\bf1}_{K\subseteq S}\quad\text{over }\mathbb F_2 .
```

Indeed coefficients through degree $h$ are recovered successively from values through weight $h$ by subtracting the proper-subset terms. In particular the product is zero on the union. On the other hand $P$ is one at every word obtained from $J$ by adding at most $d$ positions from the union. Every individual factor is therefore one at all these words. Each has degree at most $d$ in the added bits and the same recovery makes it identically one there, including on the union. This is the contradiction.

### A sparse system of code checks

For clarity, we give the existence argument used to fit the formula into the original variable budget. There are absolute constants $`C,c\gt0`$ such that at every sufficiently large length $N$ a binary linear code of dimension $`l\ge cN`$ has all nonzero relative weights in $`[1/2-1/32,1/2+1/32]`$. Membership can be enforced by a proper ternary formula on at most $`CN`$ variables, including the code bits, with unique auxiliary values for every codeword.

Use the following elementary concentration estimate. For a function of independent choices whose value changes by at most $`w_i`$ on changing choice $i$, either one-sided tail at distance $a$ is at most $`\exp(-2a^2/\sum_i w_i^2)`$. For a short derivation, expose successive choices and take differences of conditional means. Each difference has conditional mean zero and range length at most $`w_i`$. The conditional log moment generating function has second derivative equal to the variance under exponential reweighting, bounded by $`w_i^2/4`$ by measuring from the midpoint. Integrate twice from zero, multiply the conditional bounds and optimize Markov's inequality.

Take a small fixed $`\delta\gt0`$. Use $`M=\lfloor\delta N/2\rfloor`$ first parity checks, putting each coordinate in four uniformly and independently chosen check positions, with repetitions counted modulo two. For weight $j$, even multiplicities require at most $`2j`$ positions among $`4j`$ draws. For $`2j\le M`$, the expected number of such words is at most

```math
 \binom Nj\binom M{2j}(2j/M)^{4j}
 \ \le\ (C_\delta j/N)^j .
```

The sum for $`1\le j\le\eta N`$ tends to zero for sufficiently small fixed $`\eta\gt0`$, by splitting at $`\sqrt N`$. Separately choose $`\lfloor(1-\delta)N\rfloor`$ checks of a large **odd** constant length $p$, each draw uniform with replacement. For a word of relative weight $`u\ge\eta`$ the probability of passing one check is

```math
 \frac{1+(1-2u)^p}{2}\le \frac{1+(1-2\eta)^p}{2}.
```

By concentration there are at most $`2^{N+1}\exp(-2N/32^2)`$ words outside the desired band. Choose $\delta$ sufficiently small first, then $\eta$, then $p$ sufficiently large. The expected number of remaining bad words tends to zero since $`\delta\log 2\lt 2/32^2`$ and the displayed upper bound tends to $`1/2`$. The joint kernel has dimension at least $`\delta N/2`$. Its checks use only $`O(N)`$ occurrences. Sum each check by successive binary XORs, each enforced on three different variables by forbidding its four bad patterns. Cancel repeated indices first. Fix three spare variables to zero by seven clauses and use them to pad shorter rows. This enforces exactly the kernel and gives unique auxiliary values.

### Placing the code on a balanced set of signs

Take $`N=\lfloor\alpha h^{1/3}\rfloor`$ for a sufficiently small absolute constant $`\alpha\gt0`$. Place the code gadget just proved on variables of lowest incidence in $Q$. All variables together have $`24h`$ incidences and $`h^{1/3}\le v`$. Thus the gadget occupies at most $`CN`$ variables touching at most $`24hCN/v\le h/64`$ signs, provided $\alpha$ is small enough. Each codeword has an $l$-bit message obtained by projecting onto a fixed information set of the code.

For every variable outside the gadget make an independent choice. With probability $`1/4`$ copy a uniform message coordinate. With probability $`3/4`$ copy a uniform code coordinate. In both cases flip the copied value by an independent fair bit. Enforce these signed equalities using the already fixed padding variables. There are no new variables. Exactly one truth assignment now extends each message. Allowing required clauses among the pivot signs is important here.

For any fixed first message, condition on its entire resulting truth assignment. The independently chosen source indices outside the gadget retain their joint law because of the independent masks. Among the $h$ signs of the first word, keep those disjoint from the gadget. There are at least $`63h/64`$ of them on distinct triples. Assign each triple to a representative variable so that no variable represents more than $`2h^{2/3}`$ triples. Indeed, repeatedly remove a variable of minimum degree among those left, assigning all its remaining triples to it. With $b$ variables left this degree is at most $`\min(b^2/2,3h/b)\le2h^{2/3}`$.

* If the second message differs from the first on more than $`3l/4`$ bits, the probability at each representative of distinguishing the two is at least $`(1/4)(3/4)+(3/4)(15/32)=69/128`$. The expected count of distinguished triples is more than $`h/2+h/40`$. Each contributes a distinct sign of the first minimal set absent from the second.
* For any two other distinct messages, a random code coordinate separates the first from **both** with probability at least $`(2(15/32)-17/32)/2=13/64`$. This is half the sum of the two distances from the first minus the distance between the other two, all normalized by the code length. Thus each representative has probability at least $`39/256`$ to distinguish the first from both. One such representative suffices to keep the first minimal set out of the union of the other two.

In each case the squared representative loads sum to at most $`2h^{5/3}`$. The probability of failing to exceed $`h/2`$ in the first case or of getting zero in the second is at most $`\exp(-h^{1/3}/1600)`$. This bound survives removing the conditioning. There are at most $`2^{2N}+2^{3N}`$ ordered tests. Reducing $\alpha$ once more makes simultaneous success possible for every sufficiently large $h$. The three-message condition also gives distinct minimal sets since there are at least three messages. The extra copies of information bits are what give strict separation beyond half for distant messages, even if most triples share two variables.

### Counting the lists

For any given group that never succeeds on a NO, the messages it covers on the minimal words have diameter at most $`3l/4`$ by the two-word argument, since $`d\le h/2`$. A nonempty family of this diameter has density at most $`\exp(-l/32)`$. Indeed the distances of a uniform message and its bitwise complement to the family sum to at least $`l/4`$ by the triangle inequality. The mean distance is at least $`l/8`$. Changing one bit changes the distance by at most one, so apply the concentration bound at zero. There are at most $`(s+1)^t`$ lists by allowing a padding symbol. Covering every minimal word proves the claim.

For the matching upper cost, the supervisor's observation places the $h$ free triples on the least $b$ vertices with $`\binom b3\ge h`$. All $b$ occur by minimality. Exactly $`2^b`$ lists of local signs can come from an assignment. Every omitted orientation has zero exterior viability. Keeping just the consistent orientations preserves the true arm of every block for a witnessing orientation at each YES. If a NO made all its arms true, the exterior witness would also satisfy the free part. Viability can be computed by feeding a SAT circuit the exterior and hardwiring each free block of eight signs to permit only the designated local sign. Use dual gates from signed literals for complements. The viability computation is constant on each answer. Every partial block test has degree at most $d$ and every complete tautology or conjunction of complete tests is constant. Thus, **assuming polynomial-size exact SAT circuits**, the upper cost is polynomial in $v$ times $`2^{O(h^{1/3})}`$. The lower cost needs no such assumption.

For a polynomial-size circuit with fixed $`t\ge2`$ and $`h/(\log v)^3\to\infty`$ at this rank, some YES therefore admits, for each group of at most $t$ true names, a genuine NO on which all those names are true. The NO can depend on the group. With the two equality indicators for each named bit added to the counting argument, the stronger simultaneous agreement for true and false values also follows. Applying this to completely unrestricted original circuits would require a reason why one parity map of the specified rank can achieve the degree bound on all their names. That step is open.

## Checking the submitted proof and using it on actual names

**Verdict on [43a84e787](https://github.com/amcnamara/__research/blob/43a84e787259c6c036c1cdd9dcfc35825ccfb652/branches/one-satisfiable-input-in-any-fixed-space-of-permission-changes.md).** I opened the proof after signing the independent argument and comparisons above at `bbbceb41d`. The sharp section and its application to one fixed map hold. I get the following checks on the author's different argument.

* In the small-dimension range the union bound is strict even at $`k=\binom{v-1}2-v`$, since the designated assignment is omitted. For nine free directions and $v=6$ the dimension requested is two and the upper endpoint of this range is four. With many extra pivots the seven fixed zeros on each guard triple suffice, including when the last triple overlaps.
* Otherwise the author's real count minus its mean, $Z$, has positive part bounded by $`O(v)`$ uniformly in $q$. Interpolation with the fourth-moment bound gives $`\lVert Z\rVert_2\le27\lVert Z\rVert_1`$. Unless it vanishes identically, mean zero then gives $`\Pr(Z\gt0)\ge1/54^2`$. Orthogonality gives mean sum of squared single flips at most $`12\lVert Z\rVert_2^2`$. Hence at one positive point the absolute single-flip losses for any $p$ chosen variables sum to at most $`O(v\sqrt p)`$. The error in adding the losses comes from at most $`O(p^2v)`$ terms of order two or three, with coefficient multiplier of absolute value four. Cauchy gives $`O(pv^{3/2})`$ uniformly. The constant case has no losses.
* A competitor changing $p$ variables needs $`M\ge p\binom{v-1}2/3`$ new signs. If any is a pivot it is fixed at zero. Otherwise the pivot count loss equals the number of pivots in the old signs lost by this competitor. For all large $v$ this is at most $M/2$. Preserving the common pivots leaves at most $`2^{M/2}`$ possible shifts. The $M$ fresh bits cost $`2^{-M}`$ for each. This accounting uses a fixed shift before testing the bits. No independence between different shifts or competitors is required. The argument has a uniform size threshold.

For names of binary degree at most $d$ on every answer of one map of rank $R$, assume $`R\lt n-8td`$. Trim the section to dimension $`td+1`$. For the values of any list of length at most $t$ at the surviving YES, multiply the corresponding indicators. Its sum over the section vanishes in the binary field since each monomial misses a coordinate. Hence the same $`2^{td+1}-1`$ NO inputs work as a pool for all lists. The response can differ by list. This covers false values and unused names too. Affine coordinates in an answer extend to affine forms on the full input by extending a basis, which justifies the ambient-polynomial convention in the formal proof. At equality the tautology construction above verifies the rank endpoint with unrestricted size. If $`td\gt\binom v3`$, taking all triples in at most $t$ blocks needs no questions.

For $s$ binary products with free affine computation, expand each operand as a raw affine part and a sum of earlier products. Ask both raw parts for each product which can feed another product and one part for each of the $b$ remaining products. The former products are constant on the answer by induction. The latter are affine. This gives at most $`2s-b`$ common questions. An OR gate can be written as XOR of its operands and their product. If a free XOR hides further gates whose values are tested, their degree or cost must be checked too. If a final $j$ products are left free, substitute backwards into a product of $t$ affine value indicators, multilinearizing before each substitution. The degree increases at most once per product, giving $`j+t`$. In the separate [ordered deletion application](the-rank-at-which-genuine-sat-inputs-lose-their-common-responses.md) grant the earlier equal-span result on the undecided continuation and ask both raw parts. One isolated YES by itself gives no invariant after a deletion.

### The exact output and the one-name issue

Here is a shorter scalar argument which also prices higher degree. The group of flips of truth variables permutes signs within each triple and preserves satisfiability. Every nonfixed orbit of inputs has even cardinality. Fixed inputs are uniform within each triple and exactly one is YES, the all-ones vector. Hence the SAT table has odd weight. For **any** space of dimension $q$ some coset has odd weight, so on it the exact SAT bit has binary degree $q$ by summing the multilinear expansion. Its least common rank for degree at most $d$ is $`\max(0,n-d)`$. For affine answers this gives $`n-1`$ when $`v\ge3`$. A free whole triple with the exterior all permitted gives an odd section with 255 YES inputs. Odd weight cannot replace the singleton in the list argument.

The [supervisor's second post-lock comparison](../metrics/2026-12-16-circuit-review.md#one-name-versus-a-joint-test) settles an important boundary case. In the model counting functions without their wiring, $`t=1,\ h=d`$ needs at most $`8h+1`$ names at rank $`n-8h`$. On a fixed exterior take the vector of all viable orientation monomials on the $h$ free triples. A YES has a nonzero vector and a NO has zero. Each entry has degree at most $h$. Take $`8h+1`$ independent uniform binary linear combinations. The chance that some YES is missed is at most $`2^{8h}2^{-8h-1}=1/2`$. Choose the coefficients separately on each exterior. This gives valid names, with no bound on the intermediate gates or proof visits. For $`t\ge2`$ the corresponding abstract upper bound from the first observation is $`t2^b`$ names without any SAT assumption. Computing their exterior viability efficiently in the circuit construction above uses the stated circuit premise.

As the receiving owner observed, at the first unsupported name in a proof, an OR would have a selected true child whose support would suffice. On this catalogue every literal occurs on a NO for $`v\ge4`$ by forbidding a separate entire triple. Thus that first failure is an AND with individually supported inputs which never jointly hold on a NO. This creates a pair, with no automatic halving of the degree. On $d$ bits for $`d\ge3`$, let the two operands have supports of size three meeting in a single point. Each operand and its product have full degree $d$ by odd weight. This defeats a degree split inferred just from the gate identity. The [shared-budget comparison](from-an-unsupported-proof-to-two-outputs-without-copying-a-gate.md) addresses failure of ordinary support by a circuit. The short list of abstract names alone gives no such circuit.

## Deterministic construction and replay

The [constructor](../experiments/constructing_one_signed_sat_section_from_a_binary_basis.py) takes the variable count and a list of independent rows packed as integers. Bit $i$ is entry $i$ of the public signed-clause order, starting at zero. It returns a permission mask, the basis of the changes and the witnessing assignment. There is no search over independent rows, truth assignments or parity answers. We use the following faster version of the conditional expectation in step 2.

Here $h$ again counts guard triples. Take $`D'`$ to be the actual rank outside the marked signs after choosing the final directions. If this is zero or the guards cover everything, the minimal vector suffices. Otherwise use the least $`t\le\min(38,v-a)`$ with $`a+t\ge3`$ and $`\binom{a+t-1}2\ge D'+t`$. For each changed prefix of length $j$ of those $t$ bits, let $p$ be its number of changed bits. Inside the prefix and guards there are

```math
 M=\binom{a+j}3-\binom{a+j-p}3
```

fresh required signs. Stop at the first $j$ with $`p\gt0`$ and $`M\ge D'+j`$. Every nonzero word has exactly one stopping prefix. For each prefix retain $`\min(j+1,M-D')`$ independent parity checks necessary for the rival to survive. To obtain these, process the projected columns in catalogue order, keeping a basis. Every dependent column gives a new check with a distinct last position. The vector tested is one plus the chosen permissions on those positions. The checks vanish on the projected change space.

Before any bit is fixed, the expected number of surviving prefixes is at most the sum of $`2^{-j}`$ over stopping prefixes, exactly $`1-2^{-t}`$ for that sum. After a partial fill in increasing order each live prefix with $b$ checks still to finish has conditional probability $`2^{-b}`$ of passing. Its remaining checks still have distinct final positions. Setting unused bits to zero and each final position to the cheaper of the two options cannot increase this expectation. The procedure ends with no surviving prefix. The arithmetic uses integers scaled by $`2^{t+1}`$. For smaller catalogues the code also tries short final prefixes with fewer checks when the total initial expectation is strictly below one. A decline in that range certifies nothing about existence.

A direct worst-case count uses $`a=3h,\ D'=196h+195,\ t=38`$ until guard coverage. Count prefixes by $p$, dropping those that stop. The [replay](../experiments/checking_a_section_and_the_price_of_two_minimal_words.py) verifies a maximum of 12,684 stopped prefixes through $h=44$, attained at $h=1$. For $`h\ge45`$, $`\binom{3h}2\ge196h+196`$ and the surplus increases, so every first change suffices. Decreasing the rank or truncating the tree earlier can only merge leaves. The time bound is polynomial in $n$ even with ordinary binary elimination. The improvement loop has $`O(q+1)`$ iterations with polynomially many elementary operations per iteration. Each prefix and each remaining variable uses a matrix with at most $n$ rows and $n$ columns. The size claim concerns construction from an explicit basis. A truth-table oracle for SAT is unnecessary.

The fresh archive at `8ac0706a7` gave these checks.

* For 90 independent bases on nine through eleven variables, including full dimension and dimension zero, the old [intersection checker](../experiments/one_sat_row_on_a_dense_section_of_a_parity_kernel.py) on the complemented mask found just the intended assignment and shift. Maximum section dimension was 165. At nine variables and dimension 649 all three modes initially missed the sufficient estimate with 21 remaining parameters. Using the spare parity check on other prefixes made the initial risk strictly less than one. Another 120 adverse starts on eight variables each needed one improving step and passed the same check. The six-variable dimension-80 control declines.
* At 136 variables, 3,280,320 signed coordinates, four bases of dimensions 1, 8, 19 and 41 gave dimensions 1, 1, 3 and 6. We checked each shift by the public sign indices, guards, small initial block and one fresh variable at a time. The first is the all-ones trap. The second increased the scaled potential from 0 to 432.
* Four free triples on four variables have 16 consistent orientations among 4,096. The 66 exteriors gave 47 viable entries in total and 272,580 mask comparisons passed. A separate balanced set of 32 positions with no whole triple free yielded four minimal words with eight pivot positions forbidden. All 1,536 tests on their pairwise unions passed. These finite checks do not certify the asymptotic code construction.
* Replaying [the author's sparse tests](../experiments/paying_for_both_affine_operands_of_one_sat_test.py) and dense tests separately reproduced 32,385 pairs on one triple, 72 small sections, 14,336 viability cases and 72 large sections including nine using guards. I also rechecked `CubicPivotLoss.residual`. The size and iteration bounds for the new algorithm are handwritten.

### Formal coverage

In namespace `PermissionSection` the [two projection ranks](../lean/DirectionalPermissionRanks.lean) give `rank_choice` and `lift`. The [mask choices](../lean/OneSurvivingPermissionVector.lean) use whole-cube avoidance or guarding, sufficient for existence. [Signed triples](../lean/SignedTriplePermissionSection.lean) instantiate them in `signed_section` with a unique assignment. [Sharpness](../lean/SharpSignedSections.lean) proves `sharp` for each dimension, requiring only uniqueness of the accepting input in the upper bound. [Actual lists](../lean/SupportingOriginalPermissionNames.lean) prove `shared_pool`. These results use the concrete signed catalogue and need no probabilistic planting assumption. Polynomial interpolation reuses `LightSections.Low.table` in [the earlier correction argument](../lean/CorrectedCutsOnLightSections.lean) at `eaa4d0801`.

At equality [forced_coordinates](../lean/EqualityInTheSignedSectionBound.lean) checks the reduction to balanced coordinates. [cannot_share](../lean/SharingTwoMinimalPermissionSets.lean) and [count_at_boundary](../lean/CountingListsAtTheSignedRankBoundary.lean) give the finite count from the stated `placement` and `diam` premises. Pad shorter lists with the constant one, take the message space of size $`2^l`$ and let `far` mean distance exceeding $`3l/4`$. The limit in `diam` can be the floor of $`2^l\exp(-l/32)`$. For `placement` the constant set is the allowed exterior and the variable set is the allowed part of $Q$. Neither the sparse-code construction and its placement nor the concentration estimate for `diam` has been formalized. The wiring arguments, exact-output shortcut and prior comparison are also written proofs.

Use CPython 3.13 with `z3-solver==4.15.4.0` for archive imports and Ruff on the path. The sibling mathlib checkout was `c44e0c8ee63ca166450922a373c7409c5d26b00b`. This clean build used fresh objects, fatal warnings and trust zero. All printed axiom lists were `[propext, Classical.choice, Quot.sound]`.

```sh
set -eo pipefail
root=$(mktemp -d)
mdir=$(cd ../math && pwd)
git archive 8ac0706a7dc8a63965575a071b3a2516276515d8 experiments lean | tar -x -C "$root"
cd "$root"
mkdir build
export PATH="$HOME/.elan/bin:$PATH" ELAN_TOOLCHAIN=leanprover/lean4:v4.19.0
export LEAN_PATH="$root/build:$mdir/.lake/build/lib/lean:$(printf '%s:' "$mdir"/.lake/packages/*/.lake/build/lib/lean)"
ruff check experiments/constructing_one_signed_sat_section_from_a_binary_basis.py \
  experiments/checking_a_section_and_the_price_of_two_minimal_words.py
python3 -B experiments/checking_a_section_and_the_price_of_two_minimal_words.py
for f in TheTwoSidesOfAHiddenParity CorrectedCutsOnLightSections \
  DirectionalPermissionRanks OneSurvivingPermissionVector SignedTriplePermissionSection \
  SharpSignedSections SupportingOriginalPermissionNames SharingTwoMinimalPermissionSets \
  EqualityInTheSignedSectionBound CountingListsAtTheSignedRankBoundary \
  ChangingSeveralVariablesInACubicScore
do
  lean --trust=0 -DwarningAsError=true -o "build/$f.olean" "lean/$f.lean"
done
```

## Priority and what would reopen SIZE

I checked the target's closest sources after the lock. [Polujan and Pott, v5, 2 April 2020, Definitions 1.4 and 1.5](https://arxiv.org/pdf/1908.11271v5#page=4) give the equivalent second-derivative formulation of the linearity index. [Braulov et al., v1, Lemma 3.4](https://arxiv.org/pdf/2612.22834v1#page=6) allow even two prescribed points in a flat of dimension $k$ on which a map computed with at most $`n-k`$ ANDs is affine. They select the flat. Our direction is supplied before the translation and must work against mixed updates. Conversely our flat need not contain the given points. The scalar parity calculation fits the first invariant. It does not establish directional dispersion.

For the cost at equality I also checked *sparse parity checks*, *local properties of random codes*, *separating codes*, *frameproof codes*, *bounded diameter*, *free products of monomials*, *algebraic immunity* and *OR of low-degree polynomials*. Grant all the following comparisons. The proof above uses no external conjecture.

* [Mosheiff, Resch, Ron-Zewi, Silas and Wootters, v4, 17 November 2021, Theorem 1.9](https://arxiv.org/pdf/1909.06430v4#page=6) already gives the needed sparse code. Forbid a nonzero word outside relative weights $`1/2\pm1/64`$. This is a permutation-invariant one-word obstruction. The threshold for random binary linear codes stays above a positive rate by the union bound on atypical weights, and stays below one by the minimum-distance bound obtained by deleting fewer coordinates than the distance. Take a sufficiently large odd constant check length and a sufficiently small positive design rate satisfying divisibility. Work at multiples of the check length, then pad zeros to the requested length. The tighter band allows this bounded padding. Linear total check length follows from the ensemble.
* The three-message conclusion is the binary two-frameproof property of [Dalai, Della Fiore, Rescigno and Vaccaro, v1, 13 March 2023, Definition II.1](https://arxiv.org/pdf/2303.07211v1#page=1) on the incidence vectors. [Kleitman's diameter theorem as stated by Huang, Klurman and Pohoata, v1, 14 December 2018, Theorem 1.1](https://arxiv.org/pdf/1812.05989v1#page=1) already gives a stronger cardinality estimate for bounded diameter.
* [Jukna, v1, 6 February 2015, Theorem 9](https://arxiv.org/pdf/1502.01865v1#page=7) bounds monotone counting circuits for polynomials excluding large products. Here the factors are arbitrary binary functions of bounded degree on one answer. Cancellation on the union is essential to the contradiction. Monotone arithmetic counting would be an added hypothesis.

Even with these inputs one must place the messages in an arbitrary balanced set of signs of the original catalogue, retain more than half the distance for far messages and exclude sharing by binary products. The sparse code alone need not have distance above half. Conversely the list count gives neither a construction of codes for general channels nor a bound on unrestricted arithmetic counting. I found no prior proof with all the needed hypotheses and conclusions. Priority remains open. The assigned section claim is verified independently. A direct earlier theorem with the supplied direction and permission model would change the priority comparison. For [SIZE](../OBLIGATIONS.md), a way to force the common degree restriction on the signals at the first loss of support, or to charge the high-degree exceptions in arbitrary shared circuits, would change the proof obligation. The present section and list proofs leave that step open.
