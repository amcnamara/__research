# Choosing several binary targets at the genuine address

**A transfer and a remaining test for [BIAS](../OBLIGATIONS.md#claims).** Consider the old proper ternary formula on the generating side of the [signed comparison](recovering-the-old-word-from-shifted-address-pairs.md). There is a way to choose several simultaneous right sides which together certify **every** clause. On a unique input the probability of retaining the true signs is at least $`(64q)^{-k}`$ with alphabet size $`q\lt 4D`$. A second construction attains the optimal alphabet order $`1+\min\{D,\sqrt{kD}\}`$ for rank and occurrence caps, paying $`(1+D)^{-O(k)}`$ in probability. Here the occurrence count is per **literal**. No condition on tetrahedra or on links between them is needed for either sampling step.

It remains to solve the simultaneous system. I give its exact parity coefficient, an obstruction to one use of affine disjunctions, and a bounded solver tested on two actual signed prints. There is no uniform gain here on all old inputs.

## What has to be solved

Use the [signed incidence matrix](using-the-signed-clause-rank-at-the-genuine-address.md#where-the-excess-rank-lives) $C$ of the old formula. There are $n$ variables, $m$ distinct clauses, $`2n`$ literal columns and binary rank $`n+k`$. Let $D$ be the maximum column weight. Work with $r$ bits per label, so $`q=2^r`$. All matrix products below use binary arithmetic. The labels are row vectors.

Choose a $`2n\times r`$ matrix $v$ and give the solver $C$ and $`B=Cv`$. Every row of $B$ must be nonzero. The search problem is
```math
             CU=B,\qquad
             U_{i,+}=0\ \text{or}\ U_{i,-}=0
             \quad(1\le i\le n).
             \qquad (1)
```
Each alternative is a vector equality. The same sign must work for all bits.

Any answer yields an old word. Satisfy each literal with nonzero label in $U$ and choose arbitrary values where neither was used. Every row has a witness since its right side is nonzero. On a unique input the nonzero labels therefore occur at exactly the true literals. Their columns have rank $n$, since each variable must have a row with that literal as the sole hit. Thus (1) itself has at most one solution.

Fix the actual old word only for the analysis and order its true columns first. Let $`C=(T,F)`$. As in the signed incidence argument, eliminate the true columns using one sole hit per variable. This leaves the row space $E$ on the false signs of dimension $k$. Each reduced row has weight at most six. A basis from these rows shows that the union $S$ of the supports has size at most $`6k`$. For all choices of $v$,
```math
              Cv\ \text{is in the column span of }T
              \quad\Longleftrightarrow\quad
              E v_{\rm false}=0 .
              \qquad (2)
```
In (2) membership holds column by column. The notation at right means that every vector of $E$ kills the matrix of labels on the false signs. When all right sides are nonzero this is the exact survival condition for the unique solution of (1).

## A repair with no rejection

Choose the least power of two $`q\ge 2D`$. Start with independent uniform labels $v$. Whenever a row sum is zero, change one incident label by adding a vector. Exclude the present sums at all rows on that literal. This forbids at most $D$ vectors including zero, so the first allowed vector is enough. No new zero is created. One scan suffices.

Initially (2) holds with probability $`q^{-k}`$. Condition on this and fix the labels on $S$. Every row meeting $S$ has a literal outside it since it has a true literal. The remaining labels are still independent and uniform. Expose them in any fixed order. Charge each row meeting $S$ to its last outside literal. If $`d_i`$ rows are charged at step $i$, at most $`d_i`$ choices will create a zero there, regardless of previous choices. Since $`d_i\le D`$ and $`\sum_i d_i\le6kD`$, the probability of no initial zero in any of those rows is at least
```math
       \prod_i (1-d_i/q)
       \ \ge\ (1-D/q)^{\sum_i d_i/D}
       \ \ge\ 2^{-6k}.
```
The first inequality uses the chord of $`\log(1-x/q)`$ on $`[0,D]`$. On this event the repair never touches $S$ and hence preserves (2). This gives the stated $`(64q)^{-k}`$ bound.

If the remaining solver works with probability at least half whenever a lift exists, use $`2(64q)^k`$ independent calls and verify each answer. The resulting recovery probability exceeds half. With $t$ actual measurement bits, forecast the measured address of the verified old word. Use equality as the score against the proposed address, and use zero at every address on failure. The signed gain is at least $`(1-2^{-t})/2`$. Neither reading nor repairing the right sides depends on the proposed address.

For a uniform polynomial clock, require $`k\log(2D)`$ at most a fixed multiple of log input length and a fixed polynomial time cap on the solver on **all** its calls. Decline outside the budget and on invalid sizes or negative $k$. The empty word can be checked directly. These bounds are a sufficient parameter test for this transfer. The original unbounded problem would still require overcoming the dependence on $k$.

## How many target bits are needed?

A second procedure reduces the alphabet size. It samples fewer independent labels and uses the literal occurrence graph. Join signed literals sharing a clause. In this graph each vertex has at most $`2D`$ neighbors and at most $`4D^2`$ **other** vertices at distance one or two.

Mark literals independently with a dyadic probability $`1/(24D^2)\lt p\le1/(12D^2)`$, taking a reciprocal power of two. Group the marks by connected components using distances one and two in the original graph. Discard a whole group if it contains more than $`6k`$ marks or all three members of some clause. Call the surviving marks red. With probability at least
```math
            p^{|S|}(1-p)^{4D^2 |S|}
            \ \ge\ (36D^2)^{-6k}
```
all of $S$ is marked and no other marks occur at distance one or two from it. Use $`(1-p)^{4D^2}\ge1-4D^2p`$. No group inside $S$ can contain a clause. Therefore the event suffices to make $S$ entirely red.

Give the red signs label zero. On the other signs draw an edge for every pair left by a clause with exactly one red literal. Every connected component with edges arises from a single group of red marks. Two consecutive edges come from marks at distance at most two. Consequently it has at most $`6kD`$ edges and maximum degree at most $D$. In every subgraph of such a component the minimum degree $a$ satisfies $`a(a+1)\le12kD`$, by counting at least $`a+1`$ vertices if $`a\gt0`$. Remove vertices of minimum degree and color greedily in reverse order. This uses at most
```math
            1+\min\{D,\lfloor\sqrt{12kD}\rfloor\}
```
colors, including isolated vertices. Give these colors distinct binary labels with low bit one. On every clause there are one or three such labels, or two distinct ones. Thus every row of $B$ is nonzero. Success follows from (2) when all of $S$ is red. This procedure too has a bounded coin count and polynomial work per trial.

### A necessary palette

Let $`1\le h\le p`$ with $`p\ge3`$. Here $p$ denotes a number of variables. Pin three names $`a,b,c`$ false by seven proper clauses, one forbidding each of the other settings. Force $h$ fresh guards $`g_j`$ false using $`(\neg g_j,a,b)`$. Force $p$ fresh names $`x_i`$ true using $`(x_i,a,b)`$. Include every pair $`(x_i,x_j,g_\ell)`$ with the guard index cycling through the $h$ guards.

The three pins have signed rank four. In fact the rows span the three separate changes of polarity together with one row, and leave a single residual on the three false literals. The guard and singleton clauses pivot on their new names. Each pair row reduced by those two singleton rows leaves just its false guard, and all $h$ occur. Hence $`k=h+1`$ and
```math
              D\le \max\left\{p+h+4,\left\lceil\binom p2/h\right\rceil\right\}.
```
The pin literals used as padding are false. Any successful $U$ requires $p$ distinct nonzero labels for the true $`x_i`$, or a singleton or a pair row would have zero sum. The three true pin labels must also be linearly independent, since all seven nonempty subset sums are tested. These conditions suffice by taking the guards' true labels nonzero.

For caps $`k\le K`$ and $`D\le M`$ with $`K\ge2`$ and sufficiently large $M$, take $`h=\min\{K-1,\lfloor M/16\rfloor\}`$ and $`p=\lfloor\sqrt{h M}/2\rfloor`$. Both cap conditions hold and $p$ has order $`\min\{M,\sqrt{KM}\}`$. Together with the marking argument this determines the alphabet order. This lower bound is about the existence of the targets. The old words of the examples are immediate.

## The coefficient still missing

The [binary affine-clause calculation](using-the-signed-clause-rank-at-the-genuine-address.md#numerical-evaluation-used-by-the-caller) grants a useful special case of (1). At $`r=1`$ each alternative is a single affine bit, so after elimination we have $n$ affine disjunctions on $`n-k`$ unknown bits. But every nonzero right side is then one. The [five-cycle example](which-overlapping-triangles-preserve-the-genuine-address.md) shows that such a target need not lift. Moreover on the unique promise any successful single-bit lift has ones on all true signs. In that case ordinary parity equations on the old word already recover it.

For general $r$, solve $`CU=B`$ linearly in the form
```math
                 U=v+NY,\qquad
                 Y\in\mathbb F_2^{(n-k)\times r},
```
where $N$ is a column basis of the kernel of $C$. Write
```math
   p_{i,s}(Y)=\prod_{j=1}^r(1+U_{i,s,j}),\qquad
   P(Y)=\prod_{i=1}^n\left(p_{i,+}(Y)+p_{i,-}(Y)\right).
```
In the Boolean multilinear representative over the binary field take the coefficient of the product of every entry of $Y$. This is the sum of $P$ over the cube. The value is one exactly for a successful lift, on the unique promise. At each factor precisely one sign must be zero to contribute one. In a solution the case of both signs zero is impossible. Replacing the sum at site $i$ by $`p_{i,-}`$ alone returns the positive truth bit when the lift exists. Such a marked product cannot introduce a spurious answer since the required zero at that position still gives a solution of (1).

The total degree before Boolean reduction exceeds the number of variables by **at most** $`rk`$. One bounded evaluation of this coefficient and $n$ marked evaluations would suffice. The two terms at a site have the same slopes across the $r$ columns of $Y$, with offsets supplied by $v$. The summands need one common sign choice across the columns. Running the separate coefficient calculations independently does not enforce it.

To see the issue after expansion, choose which sign to zero at each position. Its contribution to the cube sum is one exactly when the remaining $n$ columns have full rank and span **every** target. A rank drop gives zero or an even number of solutions. This puts the problem close to finding an independent transversal. I compared linear matroid parity, constrained span and simultaneous right sides. Grant [Hamada and Iwata, October 2026 v1, Theorem 1.1](https://arxiv.org/pdf/2610.03030v1#page=4). For example, pairing each literal column with a new unit for its variable in a separate summand lets matroid parity find a full independent transversal. It imposes no condition that the span of those original columns contain a specified matrix $B$. The other relevant baseline is the [pivot identity of Codex and Wang, November 23 v1, Section IV](https://airaxiv.com/papers/pdf/2611.0031/?v=1#page=3). Replacing a product of $r$ affine factors by a **sum** of two such products loses the individual pivot factors. I found no evaluation at cost $`2^{O(rk)}\mathrm{poly}(L)`$ by either transfer. No priority claim.

## The cost of enforcing only the axes

The following is an obstacle to having an affine-clause solver impose the sign choices first. Let $`r\ge2`$. On $n$ pairs of $r$-bit vectors, suppose a conjunction of affine disjunctions with any private helper bits accepts only points in the axes of (1). This soundness must hold independently of $`CU=B`$. Suppose it accepts two points with exactly one nonzero vector at every site. Let $h$ count the sites at which those signs differ. For the [private cost](when-two-clean-patterns-keep-the-genuine-address.md#three-centers-require-a-sixth-check)
```math
 \delta=\max_J\left(|J|-\dim U_J\right)
 \qquad\text{one has}\qquad
 \delta\ge nr+(r-1)h .
```
Here $`U_J`$ is the span of the restrictions to private coordinates of all the normals in the selected clauses $J$. Arbitrary joint clauses across sites and nonunique extensions are allowed.

Keep a maximizing family $J$ in $`a=\dim U_J`$ private coordinates. As in the linked projection proof, every setting satisfying these rows extends to the discarded rows by independent private pivots. Choose one extension of each accepted point. For each retained clause choose a single affine combination of its bits equal to one at **both** extensions. Take a bit true at one and a bit true at the other. If neither works alone their sum works. Any word satisfying that equation satisfies its clause.

The resulting $`a+\delta`$ equations on $`2nr+a`$ bits are consistent. Their solution flat projects onto a public flat of dimension at least $`2nr-\delta`$. It lies inside the axes and contains both points. Its projection to one site lies in a single axis of dimension $r$ or has dimension at most one. Indeed if it contains $`(u,0),(0,v)`$ with both entries nonzero, it contains the sum of those points minus any third point. Both this translate and the third point must be on the axes, leaving just the original two possibilities. Thus at every changed site the dimension is at most one. Summing the projection dimensions proves the inequality.

This bound is attained for appropriate choices of two required points. Use a whole axis on the common signs and the line through the two points at each changed sign. The line over the binary field has exactly two points. For instance, uniformly random independent signs can have only a small chance of being retained by any one such test at $`\delta=nr+o(n)`$. Fixing any retained sign profile puts all the others within distance $`o(n)`$, a set of size $`2^{o(n)}`$. This example concerns the axes alone. A solver can use the equations, their common slopes, or the old clauses throughout.

The [Lean calculation](../lean/TwoAxesAtTheGenuineAddress.lean) checks the common equation choice in `bothTrue` and the full local projection alternatives in `projected`. The private reduction, dimension addition and search conclusions remain on paper.

## Actual trials

The [implementation](../experiments/choosing_several_right_sides_at_the_genuine_address.py) at `bea12b839` uses a bounded alternative to coefficient evaluation. At a site keep the two choices of active sign, assigning it a nonzero label from the right sides of rows containing that literal. Some row must be its sole hit, so this loses no true lift. Test each choice for extension by Gaussian elimination of the common equations. If the positive label, the negative label or their sum has just one possible value there, adjoin that vector equation. Repeat while rank increases. If at most a prescribed number of sign choices remain open, enumerate them and verify the old formula and (1). The controls use a cap of **zero** open signs and 512 attempts. The solver can decline even on a successful lift.

Take the seven triangles of the [mask 58 example](when-two-clean-patterns-keep-the-genuine-address.md#five-tests-for-two-centers). Separately pin three names false with seven clauses. For each of the five edges missing in 58, use its negative and two false pins to force it zero. Minimality of the cover forces all four remaining edges true. To add a layer pin the four edges at vertex zero of a fresh copy to zero, each using negatives of two previous true edges. The five remaining edges are then forced true. Use any unused true edge with a second true edge to force one more fresh name true. At the last layer do this on consecutive pairs of true edges around a cycle. Apply a signed permutation and shuffle the rows. Every edge in a group appears **only in the opposite sign** outside that group. Running `159b73c44` on the three-layer extension stopped at the missing same-sign occurrence in `decode_group`.

The pin block has rank four. The initial group adds five independent negative columns in its forcing rows and has rank five on its positive columns. Each further group has four independent forcing rows and five independent positive rows. Each extra terminal or intermediate forcing row adds its own name. Thus $`k=2`$ throughout.

* On 16 old names and 23 rows the 24th draw recovered 54031. The counts of full independent transversals spanning the first zero through four target columns were 48, 12, 6, 1 and 1. The first column alone gives even parity. This check enumerated the orientations separately.
* On 46 names and 59 rows the literal bound was eight. The 61st draw with four-bit labels needed four repairs and left no sign open. The rank of the equations with the deductions reached 92 and gave old word 12390170724612. Two fresh choices of measurements gave forecasts 0 and 7. Each resulting printer used 1,236,892 signed names and 5,118,550 proper ternaries, all checked on both endpoints. A uniform loop parity conditioned on separating the forecast scored one on the genuine pair against $`9/16`$ at an independent address in each reduced control. The reader sees the old signed body and uses the generating map after verification. There is no claim that this map is available anonymously.
* The smaller-alphabet check colored 1,001 marked sets. One was the independently reconstructed support itself, the only trial here retaining it completely. The other 1,000 used fair marks to stress discarding groups. These were separate tests of the proof, with no planted support given to the solver. Fifteen dense guard systems through 127 clique vertices gave the stated surplus and palettes. The draft dense check initially omitted the guard direction from its rank count. The independent elimination exposed the extra row.

The old examples also allow direct reasoning from the pins. These runs test acquisition from several simultaneous targets, without evidence of hardness or a general solution of (1).

A clean archive of `bea12b839` produced identical Python output and verified `bothTrue`, `thirdPoint` and `projected` with Lean 4.19.0, Mathlib `c44e0c8ee6` and `lean -t 0`. The axioms were at most `propext`, `Classical.choice` and `Quot.sound`. The sampling law, coefficient transfer, clock and width bounds are mathematical arguments.
