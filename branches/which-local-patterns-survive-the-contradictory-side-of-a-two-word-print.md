# Which local patterns survive the contradictory side of a two-word print?

December 16, 2026. Family 947, BIAS. The [binary procedure](adding-the-forbidden-patterns-to-find-a-separating-bit.md) succeeds when a sum of local violation indicators exposes a contradiction. Here is a test changing the contradiction. The procedure then returns a fair parity, even though the output it seeks can be one of the original positions. This note gives the precise local properties used to [challenge stronger choices](what-two-word-choices-survive-adaptive-tests-in-different-fields.md). Only the final proper formula is given to a proposed chooser.

## An explicit print

Take $n$ a multiple of four. On $n$ old bits compute the two indicators of the all-zero and all-one label by chains of two-input ANDs. Let $g$ be the AND of their negations. The computation has $`2n-1`$ gates including $g$. A **different** set of $n$ bits $y$ carries an unsatisfiable conjunction $K$ of $`16n`$ clauses, four distinct names apiece. The $y$ are not printed directly. Require $K$ when $g$ is one.

Use the following proper realization. All short clauses are padded with both signs of a distinct existing spare, as in the [earlier guard](why-a-short-certificate-can-reject-every-corrected-cut.md#the-actual-proper-input). Use the three AND clauses for each gate. For each index $i$ print a selector $`s_i`$ and two data positions $`u_{i,0},u_{i,1}`$. Set them all to zero when $g$ is zero. Interpret $`y_i=u_{i,s_i}`$.

For one clause of $K$, let $`b_j`$ be the false value at its index $`i_j`$. For each of the sixteen selector tuples $a$, print four positions $z$, a gate $`t=g\land z_1`$ and a bit $w$. Impose

```math
\begin{aligned}
 &(s_{i_j}\ne a_j)\lor(u_{i_j,a_j}\ne b_j)\lor z_j
       && (1\le j\le4),\\[0pt]
 &\neg t\lor\neg z_2\lor w,\qquad
   \neg w\lor\neg z_3\lor\neg z_4 .
\end{aligned}
```

In the inactive state pin each $z$ to one and $w$ to zero. When active, a violated clause at the matching tuple forces every $z$ and $t$ to one and makes the two last rows incompatible. Thus only the two constant old labels work, each with one extension. The [printer and test](../experiments/guarding_two_constant_words_with_four_literal_clauses.py) use

```math
 N=(3n-1)+3n+6\cdot16\cdot16n=1542n-1
```

positions and $`5392n-5`$ proper clauses counting repetitions.

On small controls we take $64$ independent random partitions into fours and a uniform literal sign per occurrence. The chooser gets independently permuted and complemented positions with every row shuffled. Exhaustion on the original $K$ gives the minima below. The actual words were supplied only to the verifier.

| Core bits | Minimum violated | Printed bits | Proper clauses | Distance of the true words | Six-literal residuals |
|---:|---:|---:|---:|---:|---:|
| 8 | 2 | 12,335 | 43,131 | 22 | 2,048 |
| 12 | 2 | 18,503 | 64,699 | 34 | 3,072 |
| 16 | 1 | 24,671 | 86,267 | 46 | 4,096 |

The binary span excluded **no** activation in each case. Neither propagation pair succeeded at any position. The output matched an independent fair parity on all raw bits, including dummy evaluations by coefficient recovery. Flipping a coefficient where the real words differ pairs every separating draw with a nonseparating draw. The code tests this involution on samples. These small $K$ are outside the following expansion estimate.

## Expanding cores exist

There is an absolute $`\eta\gt0`$ such that for all large eligible $n$ the random construction above can be chosen unsatisfiable with the following expansion. Write $`V(A)`$ for the indices in a set of clause occurrences $A$. Then

```math
 |V(A)|\ge \tfrac52|A|\quad (|A|\le s),\qquad
 s=\lfloor\eta n\rfloor .
```

Indeed the expected number of satisfying words is $`2^n(15/16)^{16n}=o(1)`$. For $j$ selected clauses and a prescribed set of $v$ indices, the probability they all lie inside it is at most $`(v/n)^{4j}`$, by sampling without replacement within each partition. Take $`v=\lfloor5j/2\rfloor`$. The union bound at $j$ is at most

```math
 \binom{16n}{j}\binom nv(v/n)^{4j}
 \ \le\ \big(C\sqrt{j/n}\big)^j
```

for an absolute $C$, by using $`v\le5j/2`$ in the binomial estimate. Choose $`C\sqrt\eta\lt1/2`$. For each fixed $j$ the bound tends to zero, and the summable geometric majorant finishes the argument. In particular each index has exactly $64$ occurrences. This is an existence argument and an efficient randomized draw with probability tending to one. Testing expansion on every draw is unnecessary for a counterexample.

## Closure and extension

Use an integer scale $`D=\lfloor s/10000\rfloor`$. For $`|P|\le100D`$ indices take the **largest minimizer under inclusion** $A$ of

```math
 \Phi_P(A)=|V(A)\setminus P|-\tfrac94 |A|,
 \qquad |A|\le s .
```

Put $`C(P)=P\cup V(A)`$. The empty choice has cost zero. Expansion gives $`|A|\le4|P|`$ and $`|C(P)|\le17|P|`$. Two minimizers have a feasible union, so submodularity makes that union a minimizer too. If $`P\subseteq Q`$, the intersection of their minimizers and their union are feasible, and

```math
 \Phi_P(A\cap B)+\Phi_Q(A\cup B)\le\Phi_P(A)+\Phi_Q(B).
```

Thus their largest minimizers are nested. Every clause wholly inside $`C(P)`$ is in $A$, since adding a missed one strictly decreases the cost.

Every nonempty set $B$ of at most $`s-|A|`$ other clauses has

```math
 |V(B)\setminus C(P)|\gt\tfrac94|B|.
```

Otherwise adjoining it would improve or tie the largest minimizer. In particular the closure is idempotent whenever queried again within range. To see this, the new minimizer includes $A$ by monotonicity, and no nonempty addition can improve or tie. At least $`2|V(B)\setminus C(P)|-4|B|\gt |B|/2`$ outside indices occur exactly once in $B$.

The crucial extension is by **constants independent of the earlier assignment**. For $`P\subseteq Q`$, take the clauses newly included at $`C(Q)`$. Every subfamily has at least its own size in outside indices by the last bound. Match each new clause to its own such index and set that literal true. Arbitrary values at the remaining new indices suffice. This extends every assignment satisfying the smaller internal clauses to one satisfying all the larger ones. Starting from the empty set gives existence. The same argument works for any two nested closures in range.

## Reduction over any field

Work with multilinear functions on binary points. Use a fixed degree-lexicographic monomial order. On a closure, list the monomials increasingly and retain each whose evaluation on its internal solutions is independent of the preceding columns over the field in question. Reduction writes a column in this basis. Thus it never increases degree, sends one to one, and detects vanishing exactly on those solutions.

For nested closures a retained old monomial stays retained. Otherwise substitute the outside constants just constructed into a dependence on earlier monomials. Each becomes zero or an old monomial still earlier in the order. This gives the forbidden dependence on the smaller solution set. Conversely any old dependence persists. Therefore reduction of a polynomial on the smaller closure is unchanged in the larger one.

Define $R$ on a monomial of degree at most $`100D`$ using the closure of its indices and extend linearly. A function on any $`|P|\le100D`$ indices reduces just as it would on $`C(P)`$. In particular

```math
 R(f)=0
 \quad\Longleftrightarrow\quad
 f\text{ vanishes on all solutions internal to } C(P)
```

for such a function. For possibly much wider support but bounded **degree** one has

```math
 R(y_i f)=R(y_i R(f)),\qquad \deg f\le100D-1 .
```

For a single monomial on $P$, compute both sides inside $`C(P\cup\{i\})`$. Each term of the reduced monomial uses indices in $`C(P)`$ and has degree at most $`|P|`$. The closure of its indices together with $i$ is contained in the larger closure, by the strict outside expansion there. Explicitly, if $B$ minimizes for a small subset of a larger closure with internal family $A$, the cost increment of adding $`B\setminus A`$ to $`B\cap A`$ is positive unless this difference is empty. Its new indices include all those outside the larger closure. This proves the containment also when the larger closure itself exceeds the query limit. Local equality of evaluations proves the identity, and linearity completes it.

Consequently $`R(f)=0`$ implies $`R(gf)=0`$ whenever $`\deg f+\deg g\le100D`$. There is no assumption on the number of monomials in this implication.

This is the local reduction method of [Conneryd, Ghannane and Pang, Lemma 4.2 and Appendix A](https://arxiv.org/pdf/2511.17272#page=15), in Boolean truth coordinates. Their Remark 3.2 also explains why an integral operator would give all fields. Here we can choose the basis separately in each field. The construction has to preserve the **same locally extendible patterns** in all of them.

## Real moments with exactly the same local support

There is a real linear functional $L$ with $`L(1)=1`$ and these properties.

- $`L(f^2)\ge0`$ for every multilinear real polynomial of degree at most $`80D`$.
- On any set $P$ of at most $`4D`$ indices it induces a genuine probability distribution, with positive mass on **exactly** those assignments extending to a solution internal to $`C(P)`$.

Degree for real polynomials can equivalently be measured by maximum weight of a sign character in the expansion, by the invertible change $`y_i\leftrightarrow 1-2y_i`$.

For the construction, fix such a set $P$ and any solution on $`C(P)`$. Freeze it. For each clause outside the internal family require the parity of just its remaining literal truth bits to be one, even when one frozen literal already satisfies the clause. Each parity condition suffices for its own clause. We use these equations only to build moments, since they need not have a simultaneous solution.

Write $`a_c`$ for the remaining index mask of clause $c$ and $`\varepsilon_c`$ for the sign prescribed on its character by the parity requirement. Every nonempty sum of at most $`2\,048D`$ such masks has weight greater than half the number of summands by outside expansion, using distinct clauses. Assign the character on a mask $U$ the product of the corresponding signs if $U$ is a sum of at most $`1\,024D`$ masks, and zero otherwise. The representation in this range is unique by taking the difference of two.

Two characters of weight at most $`80D`$ have nonzero product moment only if the representation of the difference uses at most $`320D`$ equations. Hence this relation is transitive and the signs multiply, by adding two representations and cancelling repeats. The moment matrix splits into signed all-ones blocks as in [the first table](why-a-short-certificate-can-reject-every-corrected-cut.md#one-shared-moment-table). This proves positivity for the indicated squares, also after reinstating the frozen values.

Every outside parity has the required sign with probability one on its own coordinates, since its moment is prescribed. Indeed on any set of at most $`80D`$ indices one has a real probability distribution. Each point indicator is its own square, hence has nonnegative mass, and they sum to one. Each distribution satisfies every internal clause of that set almost surely, by the frozen solution or the extra parity. In particular for every set $Q$ of at most $`4D`$ indices, its closure has size at most $`68D`$, so the law on $Q$ cannot use any nonextendible pattern.

Average with strictly positive weights over all starting choices of $P$ and of its internal solution. This ensures the reverse inclusion on every small support. Such an average is for the lower bound, with no claim it can be computed in polynomial time. Compare the more general [Kothari, Mori, O'Donnell and Witmer, Sum of squares lower bounds for refuting any CSP](https://arxiv.org/abs/1701.04521). Here we need support after **each** permitted local pin. The outside parity choice gives it directly.

## What a printed sign becomes

Fix a nonconstant old label. Then $g$ is one, all controller positions are constants, and the $y$ bits are common to all private rows. The following random substitution is used for an entire argument at once. In addition to $y$, use a list of independent binary variables $f$ called free bits.

Choose selectors by independent fair coins, put $`y_i`$ on the chosen data position and a separate free bit on the other. For each clause and selector tuple compare it to the chosen selectors.

- If it matches, put $`z_j=[y_{i_j}=b_j]`$, $`w=z_1z_2`$.
- If it misses, the two halves refer to positions one and two, and positions three and four. When there are mismatches in both halves, with probability one half choose one uniformly in each, making both chosen $z$ bits zero and $w$ a fresh free bit. In all remaining cases choose a single mismatch uniformly, make its $z$ zero, and put $w$ equal to zero for a left choice or one for a right choice. In either case set every other mismatched $z$ to a separate fresh free bit and all matched $z$ to one.

Use independent private coins per clause and selector tuple. Set $`t=z_1`$. All printed clause violations vanish identically, except that on a matching tuple the last row has exactly the corresponding violation indicator of $K$. The [test](../experiments/guarding_two_constant_words_with_four_literal_clauses.py) checks $`7\,888`$ local cases with multiplicities and verifies the residual count on full prints. The free probability for each $z$ is $`25/128`$. There are two mismatches on average, one reserved with probability $`15/16`$ and a second with probability $`9/32`$. Divide the remaining expectation by four. The free probability for $w$ is $`9/32`$.

Consider a parity of any subset of the printed positions. Fold the duplicate $t$ into the first $z$ of its tuple, ignore controllers and selector positions, and cancel duplicate sites. If two copies use the same private assignment, cancel duplicate occurrences across copies as well. The resulting incidence mask on data, $z$ and $w$ sites is fixed **before** making the random choices. It is linear in the original mask. After substitution the sign has the form

```math
 \pm \rho(y)\chi_V(f),
```

where $`\rho`$ is a sign function, and $V$ is the list of free bits it uses. This free mask is linear in the original mask. The sign $`\rho`$ can be the parity sign of many quadratic terms. No real degree bound is assumed for it in general.

For every prescribed collection of $`2^{o(n)}`$ incidence masks the choices can be made so that

```math
 V=\varnothing\quad\Longrightarrow\quad
 \text{fewer than }D\text{ sites in the incidence mask}.
```

Indeed every remaining site is free with probability at least $`1/8`$. Each selector enters at most $`2+5\cdot64\cdot16=5122`$ sites. Each site uses at most four selectors. Among any $D$ sites greedily take at least $`D/20488`$ whose selector sets are disjoint. Their free events are independent, as shared private coins would require shared selectors. The probability none is free is at most $`(7/8)^{D/20488}`$. Every free occurrence has its own bit after folding. The union bound proves the assertion, also for a sufficiently small fixed linear bound on the logarithm of the collection size.

Two consequences of this estimate matter.

1. A product of listed signs with zero free mask, **when its sum mask was included in the test**, depends on at most $`2D`$ core indices. Each retained site uses at most two.
2. For a list of parity readings include every binary combination in the test. Consider the subspace of combinations with zero free mask. The union of the remaining sites over that subspace has size at most $`2D`$. A uniform element includes each site of this union with probability one half, so the size bound follows by expectation. Thus every such relation is determined on **one common set of at most** $`4D`$ core indices.

This second bound will control adaptively chosen readings, even when individual readings and all their running XORs have very large support.

```sh
python3 -B experiments/guarding_two_constant_words_with_four_literal_clauses.py
```
