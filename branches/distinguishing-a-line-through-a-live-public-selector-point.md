# Distinguishing a line through a live public selector point

A score computed from the formula and an ordinary ordered line can suffice to produce a [verified pair](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run). The score only has to distinguish the usual line from a line whose **random slot** is conditioned to be active for one genuine solution. The required gap depends on field size. Two obstructions matter. Visible zero masks give a free inverse-polynomial gap, and even a constant gap can identify an invalid direction for a mixture of valid solutions.

This is a reduction to an input-only prediction problem. A public source of the score below works on a class of matrix pencils and changes what scalar data suffice. The general construction of a score with the required guarantee on every YES is open.

## The two distributions

Let $v$ be the binary coefficient vector of a genuine selector, or a normalized variable assignment $(1,x)$ that gives a selector by the public extension. Write $L$ for its length. Throughout, validate candidates on the actual signed input, including every original equation. The assignment version can use the [public real branch](which-public-selector-pivots-give-the-first-verified-address.md#the-first-pivot-choice) of the guarded encoding. A validated solution gives the exact dense word of the genuine selector on the **original** order-twenty print. Use the [half-chain split and both physical calls](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) at `5ce4818e`. The acceptance test checks the verified status of both calls.

Use an auxiliary power of four $q\ge64\max(L,649)$ of polynomial size. Let $P_v(X)=\sum_{j<L}v_j X^j$, and let $E(v)(a,h)=h(P_v(a))$ use all binary forms on the field, including zero. Identify these forms with field elements by the printed binary coordinates. Put # Distinguishing a line through a live public selector point

A score computed from the formula and an ordinary ordered line can suffice to produce a [verified pair](verifying-a-public-pair-without-a-supplied-lift.md#which-verifier-to-run). The score only has to distinguish the usual line from a line whose **random slot** is conditioned to be active for one genuine solution. The required gap depends on field size. Two obstructions matter. Visible zero masks give a free inverse-polynomial gap, and even a constant gap can identify an invalid direction for a mixture of valid solutions.

This is a reduction to an input-only prediction problem. A public source of the score below works on a class of matrix pencils and changes what scalar data suffice. The general construction of a score with the required guarantee on every YES is open.

## The two distributions

Let $v$ be the binary coefficient vector of a genuine selector, or a normalized variable assignment $(1,x)$ that gives a selector by the public extension. Write $L$ for its length. Throughout, validate candidates on the actual signed input, including every original equation. The assignment version can use the [public real branch](which-public-selector-pivots-give-the-first-verified-address.md#the-first-pivot-choice) of the guarded encoding. A validated solution gives the exact dense word of the genuine selector on the **original** order-twenty print. Use the [half-chain split and both physical calls](../experiments/verifying_a_public_pair_without_a_supplied_lift.py) at `5ce4818e`. The acceptance test checks the verified status of both calls.

Use an auxiliary power of four $q\ge64\max(L,649)$ of polynomial size. Let $P_v(X)=\sum_{j<L}v_j X^j$, and let $E(v)(a,h)=h(P_v(a))$ use all binary forms on the field, including zero. Identify these forms with field elements by the printed binary coordinates. Put A=\{(a,h):E(v)(a,h)=1\}`$ and $w=|A|/q^2$. With $\delta=(L-1)/q$ and $b=63/128$, we have $b\le w\le1/2$.

As at [the incidence step](recovering-a-selector-from-a-quarter-of-the-public-chains-with-misses.md#input-and-notation) of `50d9c28a`, take uniform independent origin and direction in $V=\mathbb F_q^{39}$. Keep zero directions. Slot $i$ has point $P_i=u+c_i d$, with $m=649$ distinct parameters. For a genuine power the nonzero field points are

```math
               U_v=A^{19}\times\{z:P_v(z)\ne0\}.
```

The ordinary distribution returns the ordered line. The second chooses an independent uniform slot, conditions on its point being in $U_v$, and returns the ordered line alone. Thus multiple hits receive their full multiplicity. Neither the slot nor a sample from the second distribution is an input to the procedure.

Let $\phi$ be a rational score in $[0,1]$ computable in polynomial time on both YES and NO, given just the public instance and the line. A polynomial-time batch of scores with shared randomness works too. Define $G_v$ to be the difference of the two means, conditioned minus ordinary, on a fixed table. For deterministic scores suppose $|G_v|\ge g$ on one solution. A sufficient budget is

```math
             g>\delta,\qquad
             \rho=\frac{2b(g-\delta)}{19},\qquad
             q\rho^2\ge16L .
```

The score has to work at the chosen field size. Enlarging the field can change the score's advantage.

## Reducing the score to a scalar prediction

Compute $f(P)$ by averaging the scores of the $m|V|$ incident slots at $P$. In each distribution this is exactly conditioning on the random slot's point. Hence the gap is the mean of $f$ on $U_v$ minus its ordinary mean. Dropping the final nonroot restriction changes it by at most $\delta$. Replace the other nineteen uniform scalar addresses by independent uniform samples from $A$, one at a time. Some replacement changes the mean in absolute value by at least $(g-\delta)/19$. Fixing all other addresses gives one scalar fiber $F$ with at least that absolute difference.

The algorithm enumerates all $19q^{37}$ fibers. For a fiber with mean $s$, let $H=(1+F-s)/2$. Then

```math
    \left|\mathbb E_x (1-2H(x))(-1)^{E(v)(x)}\right|
        = 2w\left|\mathbb E[F\mid A]-s\right| .
```

Integrate the bits $1_{H>t}$ over uniform $t$ in $[0,1]$. At most $q^2+1$ distinct threshold words suffice, and some word has absolute correlation at least $\rho$. Centering avoids charging a signed contribution from zero columns of the selector polynomial.

For each word use [the unsigned scalar list](../experiments/recovering_a_selector_from_a_public_scalar_prediction.py) at `7534733d`. Its [multiplicity proof](verifying-a-public-pair-without-a-supplied-lift.md#a-single-scalar-prediction-suffices) at `3743784e` applies with this precise field budget. The averaged absolute Walsh coefficient at the true evaluations is at least the absolute signed correlation. This uses the established [Guruswami–Sudan concatenated decoder, November 2000, Theorem 7](https://people.seas.harvard.edu/~madhusudan/papers/2000/concat-full.pdf#page=13) and [Koetter–Vardy interpolation score, November 2003, Theorem 3](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf#page=5). The archived [visible-zero comparison](weak-parities-of-a-paired-score-above-visible-zeros.md) at `52285502` concerns a different score and distribution.

There are at most $(1-\delta)/(\rho^2-\delta)$ outputs per word. Indeed the graph indicator of a degree-below-$L$ polynomial on $(a,y)$ has squared norm $q$, and two distinct such indicators have inner product at most $q\delta$. The vector of absolute normalized Walsh scores has squared norm $q$ by Parseval. Its inner product with the sum of $s'$ listed indicators is at least $s'q\rho$. Cauchy–Schwarz gives the bound. The verifier and candidate enumeration are polynomial even on arbitrary failure tables. Constructing the score table costs $q^{78}$ line queries and all fibers and thresholds are explicit.

For a random table with $\mathbb E|G_v|\ge\gamma$ the probability that $|G_v|\ge\gamma/2$ is at least $\gamma/(2-\gamma)$ by boundedness. This also holds for the maximum over genuine solutions. A gap in the two mean scores of a randomized per-line procedure implies the premise by generating each line's score once and using linearity. Choose $g=\gamma/2$ and the stated field budget. A known inverse-polynomial $\gamma$ gives inverse-polynomial success without a supplied solution or address. The deterministic case succeeds on every covered YES. NO cannot produce a verified pair. The [class implications](verifying-a-public-pair-without-a-supplied-lift.md) require coverage of every YES.

## A shortcut for one-sided rejections

Let $t(a,h)$ be the $L$-bit row with $t\cdot v=E(v)(a,h)$. Suppose a public test rejects a fraction $\beta$ of scalar addresses, with **every** rejected row annihilating one fixed solution $v$. Scoring a line by acceptance at the first scalar coordinate of slot zero gives active-point gap $\beta/m$. Indeed at a conditioned slot other than zero the slot-zero point remains uniform by pairwise independence. This same fact holds for any scalar score, dividing the corresponding scalar gap by $m$.

In the one-sided case omit interpolation. Intersect the kernels of all rejected rows. If the resulting binary space has $K$ elements, then

```math
            K(\beta-\delta)\le 1-\delta .
```

For each nonzero element, at least $(1-\delta)q^2/2$ scalar addresses give one. Rejected rows never give one, and every other row gives one on at most half the kernel, by translation by any kernel element on which it gives one. Counting twice the number of ones in the rectangle gives $(K-1)(1-\delta)\le K(1-\beta)$. Thus $\beta-\delta$ inverse polynomial suffices for exhaustive enumeration after elimination. Abort above the advertised cap on either sign. Any test sound on all solutions at this strength already forces only polynomially many solutions in the chosen label representation.

[ScalarRejectionRank.paired and budget](../lean/ScalarRejectionRank.lean) at `d72005eb` check the finite pairing and double count in Lean 4.19 under the row bounds and column distances. The vector-space translation and polynomial root bound are separate. The pinned `--trust=0` build reports only `propext` and `Quot.sound`.

A pre-validation example uses binary matrices $M_i$ and accepts $t$ when $I+\sum_i t_i M_i$ is singular. Any common left eigenvector whose eigenvalue tuple is $v$ proves the one-sided condition. A common vector need not exist for that condition to hold. In the [small control](../experiments/reading_a_public_pair_after_scalar_rank_rejections.py) at `553ef34c` take

```math
       M_0=\begin{pmatrix}1&1\\1&0\end{pmatrix},
       \qquad M_1=\begin{pmatrix}1&0\\0&0\end{pmatrix}.
```

The first has no binary eigenvalue. The flag accepts exactly $t_1=1$. At $q=64$, $\beta=65/128$ leaves the words zero and $(0,1)$. The independent unsigned interpolation at threshold one returns $(0,1)$. The script also compares the capped kernel with direct enumeration on all 256 predicates on three-bit rows.

Use that fixed flag on the [two-label shortened layouts](../experiments/check_public_pairs_after_omitting_one_binary_form.py) of `76e7be5b` with their own public shifts. The one-hot candidate has 1,056 dense ones. On 3,144,952 rows both signs return two verified statuses and the desired XOR. A different target returns one verified status and one decline. Its two columns both have weight 1,440. The chain-only estimate fails here. Charging both groups of 17 replicated positions as well as the 512 chain positions gives $1440(512+34)=786240>2t=786238$. This is a fixed score on an explicit small layout. No rule for choosing these matrices for general inputs follows.

## A score before verifying a matrix leaf

The singularity flag on the [public multiplication tables](../experiments/surviving_public_selector_monomials.py) at `e64cffbc` can reject only a zero tag even when many assignments are ruled out. A different score uses a little more information. Normalize $v=(1,x)$ and use the pencil $M(t)=t_0 I+\sum_{i>0}t_i M_i$ of size $r$. Let $m_j(t)$ be the **algebraic** multiplicity of $j$ for $j=0,1$. It is the nullity of a sufficiently high power of $M(t)+jI$ by the decomposition into its stable kernel and stable image. A point score for the preceding line test is

```math
          \phi(t)=(1-D(t))/2,\qquad D(t)=(m_0(t)-m_1(t))/r.
```

Suppose the characteristic polynomial splits into linear forms in the tags over some finite binary field extension, as a polynomial identity. Assume that at least one of the factors has eigenvalue $t\cdot v$ for a genuine assignment. This latter premise holds for a common left eigenvector with those eigenvalues by extending it to a basis of the dual. No eigenvectors or factorization are used to compute the score.

For an extension-valued linear eigenvalue $B(t)$ the contribution to $r D$ is $1_{B(t)=0}-1_{B(t)=1}$. It equals the **mean** of $(-1)^{\lambda(B(t))}$ over binary linear forms $\lambda$ on the extension with $\lambda(1)=1$. This is immediate at zero and one, and follows by pairing opposite evaluations at any other field element. Hence $D$ is a positive mixture of binary characters with weight at least $1/r$ on $v$. For the actual distribution of $t(a,h)$ every binary character has nonnegative mean by averaging over $h$ first. Consequently

```math
        \mathbb E[D(t)(-1)^{t\cdot v}]\ge1/r .
```

The scalar conditional mean increase of $\phi$ on $A$ is
$(\mathbb E[D(-1)^{t\cdot v}]-\mathbb E D\,\mathbb E(-1)^{t\cdot v})/(4w)$, at least $(1/r-\delta)/2$ when $\delta<1/r$. Thus this gives a line gap of at least $(1/r-\delta)/(2m)$. A faster reader simply thresholds $\phi$ itself and lists at $\rho=1/r$ when $q\ge16Lr^2$. This variant needs only the multiplicities. The guarantee depends on the public representation giving a polynomial-time computation of those scores and sufficient mass on one solution.

The [actual tests](../experiments/testing_active_scores_on_public_multiplication_tables.py) at `53a57c50` and `0edf4ae2` use the degree-two path $xy=0$, $yz=z$ in each of $k$ triples. Every product across two triples is forced zero. Besides 1 the retained basis consists of $x,y,z,xz$ per triple. Multiplication on these four columns has the following images in each block, with all other blocks sent to zero.

| Multiplier | $x$ | $y$ | $z$ | $xz$ |
|---|---|---|---|---|
| $x$ | $x$ | $0$ | $xz$ | $xz$ |
| $y$ | $0$ | $y$ | $z$ | $0$ |
| $z$ | $xz$ | $z$ | $z$ | $xz$ |

Thus these noncommuting operators are lower triangular. The diagonal labels beyond the zero assignment have supports $x,y,y+z,x+z$ per triple. Here $+$ denotes the binary sum of single-coordinate indicators. The last violates the path. The genuine normalized labels span all $3k+1$ dimensions, so a universally sound singularity test can reject only tag zero. The signed multiplicities retain every real assignment. The script checks the triangular structure through $k=16$. For $k=1$ and $q=64$ only the zero tag was rejected, giving $\beta=45/512$. Directly scoring all normalized words at $1/5$ found five candidates and four passed validation. On the six-variable degree-three [false control](../experiments/checking_noncommuting_borders_on_overlapping_selector_rows.py) the rejected tags were 0 and 20, $\beta=57/1024$, leaving dimension six. The multiplicity test at $1/12$ proposed twelve candidates. All failed validation. These small-field score checks enumerate the labels directly. The growing interpolation budget is separate.

The splitting hypothesis cannot be dropped solely because a correct common left eigenvector exists. On two variables let

```math
 M(t)=t_0 I+\operatorname{diag}(0,t_1(I+E_{12})+t_2(I+E_{21})).
```

The first coordinate gives $v=(1,0,0)$. Every nonzero combination of the last two matrices has characteristic polynomial $(X+1)^2$. Thus $3D$ is exactly the sum of the three **other** normalized characters. Over all eight tags the four correlation sums for $3D$ are $0,8,8,8$. On scalar rows, the mean absolute Walsh score for the genuine label is at most $\delta$ by comparing each other polynomial with $P_v$. This is an unrestricted pencil example. No claim is made that this pencil is generated by the path construction.

## Two failure modes for weak scores

The [line controls](../experiments/when_a_weak_line_gap_selects_a_public_flip.py) at `7eeae8df` use no witness when evaluating the scores.

First score the event that some slot has zero first mask. Ordinarily the probability is $(1+m(q-1))/q^2$, by separating the zero slope and counting the distinct roots when the slope is nonzero. At the conditioned slot its first mask must be nonzero. Each other slot gives one distinct slope creating a zero. The probability becomes $(m-1)/q$, an absolute gap of $(q-m+1)/q^2$. This inverse-polynomial advantage is below the field budget. On two selectors at $q=16,m=5$ the ordinary frequency was $76/256$ and the conditioned frequencies were $2400/9600$ and $2240/8960$, a gap of $3/64$ each.

Second, consider an odd sum of three powers. Include two independent choices with disjoint public label flips $d,e$. For example append two private positive triples to the original formula. On each fix its first variable true and its second false, and vary the third. Use the same real branch and local split choices as above. The changes to the variable and local clause records are computable independently of any solution on the old labels. For a fixed extension $v$ with both new bits zero put

```math
      T=v^{\otimes20}+(v+d)^{\otimes20}+(v+e)^{\otimes20}.
```

This is normalized and satisfies the linear tensor equations. Its field table has nonzero density at most $3\cdot2^{-19}$ by a union bound. Its dense binary weight fraction is at most $3m/2^{20}$. The public score returns $E(d)$ on the first scalar coordinate of slot zero. It needs no knowledge of $v$.

The three coefficient vectors are independent over the binary field. Outside at most $7(L-1)$ exceptional evaluation points all seven nonempty subset sums evaluate nontrivially. Thus at a good first-mode argument the three bits are independent fair bits under the random form, and at a good last argument no nonempty surviving subset cancels. Conditioning all twenty arguments to be good changes any unconditioned event probability by at most $140\delta$. Take $q/L$ tending to infinity.

In the good distribution write $p=2^{-19}$. Each power survives independently with probability $p$. The field table is active on their union, of probability $3p-3p^2+p^3$. For the first axis let $Z=(-1)^{E(d)}$, the product of the signs of the first two powers' scalar bits. Its expectation on the union, **before** normalization, is $-p^2+p^3$. Indeed it has mean zero on every individual event and on the two intersections missing one of the first two powers. It equals one on the first two powers' intersection. Consequently the gap for the printed line score tends to

```math
           \frac{p(1-p)}{2m(3-3p+p^2)}
           =\frac{524287}{1070372528063762}>0.
```
