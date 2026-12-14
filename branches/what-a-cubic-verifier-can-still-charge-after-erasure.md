# What a cubic verifier can still charge after erasure

[An aligned erasure at intermediate entropy](the-entropy-above-a-free-subfield-in-a-cubic-verifier.md) improves the general coefficient two above the erased dimension to three. Its two additional lists track parallel cosets.

The directions of the erased bits matter. An open product tape can retain $d$ bits for free if the verifier forgets a subfield of size $`2^d`$. At the same rank, erasing a noncube multiple of that subfield can force a summed squared Schmidt tail of at least **three halves** of the retained entropy times the success probability, up to lower-order costs. The coefficient is sharp. This comparison concerns the tape and communication model only.

## The observed graph

Keep the entire field input $`x\in F=\mathbb F_{2^b}`$. The verifier sees only the quotient by a fixed binary linear space $L$ on the second coordinate. Write

```math
 S_L=\{(x,x^3+L):x\in F\},\qquad d=\dim_{\mathbb F_2} L .
```

Use the [coherent continuation](what-crosses-a-cut-before-the-cubic-tape-is-read.md#model-and-price) with its fixed order of $m$ blocks and binary decoder

```math
 X_i=Z_i\left(d_i+\sum_{k\gt i}G_{ik}X_k\right),\qquad
 Y=c+\sum_i h_i X_i\in F\times(F/L).
```

The accepted event of probability $`p\gt0`$ implies $`Y\in S_L`$. Include every herald. Further rejection is allowed if retained masses are dominated word by word and record by record. Entropies in bits and expected communication use this retained law. Knowing $x$ determines a valid cube, but appending its missing coordinates **inside an affine decoder** would require extra operations. There is no free restoration in the proof.

Grant the [true message bound](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md#true-incoming-marginals). The initial pure state includes shared resources. Write $`\Delta`$ for the sum across interior cuts of its discarded squared Schmidt masses past rank $`R\ge1`$. For cut $j$, include all classical crossing information in $`C_j`$, with coherent alternatives kept together. Let $`q_j(C_j)`$ be the sum of log dimensions of transmitted quantum registers, or of causally chosen subspaces as in that bound. In the latter case include in $B$ the sum over all cuts and sends of the **original unconditioned** missed probabilities of the subspaces. For whole registers take $`B=0`$.

At every cut we consequently have comparison matrices with prefix and suffix indices including work. At fixed record their ranks are at most $`r_j=R\,2^{q_j(C_j)}`$. The sum of squared norms over records is at most one per cut. The sum of squared vector errors over records and cuts is at most $`\Delta+B`$. This last calculation is before filtering. It permits different comparison vectors at different cuts.

## A bound using several translates

For any target $S$ in a binary space suppose that $`t\ge2`$ distinct translates, indexed by distinct shifts, always intersect in at most $`D\ge1`$ points. This is the common-neighbor condition of [Peng, Tesoro and Timmons, Proposition 1](https://arxiv.org/pdf/1311.2985#page=2) for generalized Sidon sets. Their finite-group estimate already gives the exponent $`1-1/t`$ on a single affine section. For $`t=2`$ compare [the subspace argument for Sidon sets](https://arxiv.org/pdf/2411.12911#page=4). The additional steps here are weighted lists for a purified comparison matrix and a count over many translates sharing one space of gap directions.

At cut $j$, the action $`A_j`$ sends every hypothetical prefix control word to its prefix total for the actual suffix. For $`0\lt\epsilon\lt1`$ there are retained random endpoints $`0\le I\lt J\le m`$ such that, with the joint record $`K_*=(I,J,C_I,C_J,A_J)`$,

```math
 \begin{aligned}
 H(Y)&\le I(Y;K_*)+t\,\mathbb E[q_I(C_I)+q_J(C_J)]\\[0pt]
 &\quad+\log_2\left(2t^2(t-1)D R^{2t}/\epsilon^{2t}\right)\\[0pt]
 &\quad+(1-1/t)\left(1+
 \frac{(\sqrt{(m-1)\epsilon}+\sqrt{\Delta+B})^2}{p}\right).
 \end{aligned} \qquad (1)
```

Use null records and zero communication at empty cuts.

**Lists.** Fix a comparison matrix, its transcript and cap $r$. Give each prefix row leverage equal to the corresponding diagonal entry of the projector onto the column space of the **whole** matrix. These nonnegative weights sum to at most $r$. For a given action, aggregate leverage by prefix total $s$ to get $`\ell_s`$. Condition the squared column norms on that action and let $`Q(v)`$ be the relative frequency of suffix total $v$, taking zero for empty support. List prefix and suffix totals respectively when

```math
 \ell_s\gt\rho=\frac{\epsilon^t}{t(t-1)r^{t-1}},\qquad
 Q(v)\gt\sigma=\frac{\epsilon^t}{2Dr^t}.
```

Call unlisted totals light. Each squared matrix entry is bounded by the product of its row leverage and squared column norm. Thus the missed fraction of squared mass on graph labels, relative to all mass at this action, is at most

```math
 \sum_{v\ \mathrm{light}} Q(v) Z(v),\qquad
 Z(v)=\sum_{s\ \mathrm{light}}\ell_s\,\mathbf 1_{\{c+s+v\in S\}}.
```

In the $t$-th moment, terms with two equal prefix totals cost at most $`\binom t2\rho r^{t-1}`$, by summing the square of a light weight. Distinct totals have at most $D$ common neighbors and cost at most $`D\sigma r^t`$. The sum is at most $`\epsilon^t`$. Hölder bounds the missed fraction by $`\epsilon`$. Summing over actions and stacking all cuts and transcripts, the triangle inequality bounds the actual aggregate missed mass by $`(\sqrt{(m-1)\epsilon}+\sqrt{\Delta+B})^2`$.

Declare empty sides listed. Take the first positive cut $J$ with a listed suffix, then the last earlier cut $I$ with a listed prefix. Every strictly intervening cut missed, so $`\mathbb E[J-I]`$ is bounded by the final parenthesis in (1).

**Shared directions.** Fix $`K_*`$ with endpoints $`i,j`$, set $`g=j-i`$, and select one realizing word per distinct retained label. It has a listed suffix total in a set of size $`W\le2Dr_j^t/\epsilon^t`$. Assign that label to every earlier row producing the chosen prefix total under the chosen earlier action. Each label receives leverage greater than $`\rho_i`$. At the left boundary one dummy row supplies weight one.

For a fixed row, the assigned labels have the form $`v+c_0+M z`$ with $`z\in\mathbb F_2^g`$ and **one** matrix $M$ independent of $v$. Indeed substitute the row's prefix controls while keeping the chosen gap controls, then replace the later suffix by any one representative of its action for the entire prefix calculation. This preserves the prefix total through $j$. With this representative fixed, leave gap flags free. Earlier controls are fixed, so triangular substitution is affine in those flags. The substituted word need not pass. This is the [one-action argument](compressing-cubic-crossings-by-their-actions-on-prefixes.md#forgetting-the-first-action).

Let $`n_v`$ count labels assigned to this row with chosen suffix total $v$. Among ordered $t$-tuples of distinct labels sharing $v$, the differences from the first label give at most $`2^{(t-1)g}`$ patterns. For each pattern there are at most $D$ first labels. This counts across **all** suffix totals because each distinct label was assigned just one witness. Consequently

```math
 \begin{aligned}
 \sum_v (n_v-t+1)_+^t &\le D\,2^{(t-1)g},\\[0pt]
 \sum_v n_v &\le (t-1)W+D^{1/t}2^{(1-1/t)g}W^{1-1/t}\\[0pt]
 &\le 2tD\,r_j^t\epsilon^{-t}2^{(1-1/t)g}.
 \end{aligned}
```

Sum against the common row leverage and divide by $`\rho_i`$. Taking log support sizes, averaging and charging the joint record gives (1).

## Two erasures of equal rank

For arbitrary $L$, use $`t=2`$ and $`D=2^{d+1}`$. A nonempty intersection requires distinct first-coordinate shifts. For difference $`u\ne0`$, the polar map $`x\mapsto ux^2+u^2x`$ has kernel $`\{0,u\}`$. Allowing $`2^d`$ output values gives the bound. At $`d=0`$ this recovers the leading coefficient two of the [full graph](what-crosses-a-cut-before-the-cubic-tape-is-read.md), with weaker logarithmic costs. Merely lifting an affine section upstairs does not control the weighted missed mass from the projection.

Now take $`b=2d`$ with odd $`d\ge3`$, $`K=\mathbb F_{2^d}\subset F`$, and a noncube $`\lambda\in F^*`$. Cubing permutes $K$ because $`3`$ is coprime to $`2^d-1`$. Thus $K$ and $`\lambda K`$ intersect only in zero. Use $d$ fair open flags with product input, map them bijectively to $K$ in the first coordinate and write zero in the second. Erasing $K$ accepts every word with entropy $d$. Hence a loss of $d$ entropy bits can be necessary. Erasing $`\lambda K`$ accepts just zero with probability $`2^{-d}`$.

**For the noncube multiple take $`t=3,D=4`$.** Three distinct shifts with a common neighbor have first-coordinate differences $`u,ut_0`$ with $`u\ne0`$ and $`t_0\notin\{0,1\}`$. Subtract any one solution to the two polar equations. Write the remaining difference as $`uz`$ and set $`\mu=\lambda/u^3\notin K`$. With $`s=t_0`$, the homogeneous checks become

```math
 z^2+z=\mu a,\qquad sz^2+s^2z=\mu h,\qquad a,h\in K .
```

Then $`z=\mu(sa+h)/(s^2+s)`$. Substitution yields

```math
 \mu(s^2a^2+h^2)+(s^2+s)(s^2a+h)=0 .
```

For $`s\in K`$, split the two field directions. This forces $`h=sa=s^2a`$ and $`z=0`$. Otherwise $`s^2,1`$ form a basis over $K$. Thus $`(a^2,h^2)=T(a,h)`$ for a $K$-linear map $T$. There are at most four such pairs. Choose a basis of their span from the solutions. Its componentwise squares are independent by Frobenius. Expressing another solution in the basis and applying both sides shows every coefficient equals its square. The [Lean check](../lean/CubicFrobeniusPlane.lean) proves the same count by comparing determinants. Each pair determines one $z$.

Suppose $`m,R,1/p`$ grow at most polynomially in $b$. Take $`\epsilon=p/(m(b+1)^2)`$ and suppose the record information and selected mean quantum costs in (1) are $`o(b)`$. For fixed $t$ the cross term after division by $p$ is $`o(b)`$ whenever $`(\Delta+B)/p=O(b)`$. Larger ratios already suffice. We obtain

```math
 \begin{aligned}
 (\Delta+B)/p&\ge2(H(Y)-d)-o(b) &&\text{for any kernel},\\[0pt]
 (\Delta+B)/p&\ge\tfrac32 H(Y)-o(b) &&\text{for the noncube multiple}.
 \end{aligned}
```

In particular with product input, no messages and polynomially many actions, the latter entropy is only $`O(\log b)`$. For sharpness take $`3d`$ open sites, direct binary output, no continuation and pure input

```math
 \sqrt{1-p}\,|0,e\rangle+\sqrt{p/2^{2d}}
 \sum_{x\in F}|x,x^3+\lambda K\rangle ,
```

where $e$ is a nonzero quotient symbol. The visible test accepts with probability $p$ and entropy $`2d`$. Every rank-one squared tail is at most $p$ by overlap with the rejected product word. The total is at most $`(3d-1)p`$, proving sharpness even at inverse-polynomial retention. This example supplies a state. The bound does not give a method for preparing a witness.

## Finite checks

The [literal quotient tests](../experiments/the_visible_cube_after_erasing_a_field_or_a_complement.py) use the relative trace after division by the chosen scale, with the same first-coordinate flags. All $`3906`$ full pairs of derivative histograms at $`d=3`$ matched the kernel calculation. The maxima below count common solutions of **two** derivative equations.

| Half-width | Erase subfield | Erase complement | Maximum for subfield | Maximum for complement |
| --- | --- | --- | --- | --- |
| $`3`$ | $`8/8`$ | $`1/8`$ | $`8`$ | $`4`$ |
| $`5`$ | $`32/32`$ | $`1/32`$ | $`32`$ | $`4`$ |

For the sharpness state with $`p=b^{-2}`$, direct singular values give $`\Delta/(pH(Y))`$ about $`1.03902`$ and $`1.20967`$ respectively. The coefficient $`3/2`$ is asymptotic. Only the four-solution lemma is machine proved here.
