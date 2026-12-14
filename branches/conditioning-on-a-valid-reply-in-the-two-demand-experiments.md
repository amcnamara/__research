# Conditioning on a valid reply in the two demand experiments

**The forced-bit price survives conditioning.** With the [single live equation](one-forced-demand-answer-under-a-private-exchange.md) on the two joined bodies, even expected query cost on the promised draws has order $`DN`$ for a solver with error at most one third on each promised input. We charge classical queries or coherent queries with observed stopping times. The route uses the maximum removed mass only once. A finite instance shows why one cannot condition the short views and still claim exact equality.

## Which mark is shared?

At either prime let $u,v$ be the two first left sides and $x,y$ their neutral targets. The public replacement is
```math
 u=x+5+\beta,\qquad v-u=y-x .
```
Adding the rows restores the second trial with exactly the same mark. All other equations remain on their own coordinates. The full cover set therefore equals the Cartesian product at that mark, including empty factors. In the [numbered layout](one-private-demand-block-behind-a-numbered-clause.md) the header supplies $`1-\beta`$ in place of $`1_{q=5}`$ on the left at prime $q$. Their difference moved to the right is $`5+\beta\bmod q`$. This public polarity recovers the requested answer, even when signed copies on private rows change. Nothing specifies which of the two publicly known source answers is the surviving one.

The [direct comparison](../experiments/checking_the_forced_answer_before_and_after_the_shared_unit.py) first enumerates every nonzero residue triple modulo fifteen separately for each body. For required answer $h$ and enable $e$ use $`r=1-h`$ and
```math
 x+y=\beta-r,\quad y=ez\pmod3,\qquad
 x+y=\beta-r+1,\quad y=1\pmod5.
```
Here $`x,y,z`$ are the three coordinates of a body. Independently merge corresponding entries of the printed matrices by $`(u,v)\mapsto10u+6v\bmod15`$. For each half group all $`14^3`$ triples by four-residue column sum and join complementary lists against the changed right side. The actual six-tuples on live row zero coincide with the two original sets concatenated at each mark.

| Left and right enable | Counts on row zero | Moving the unit to row two |
|---|---:|---:|
| 00 | 0, 0 | 0, 196 |
| 01 | 140, 0 | 140, 196 |
| 10 | 0, 140 | 0, 196 |
| 11 | 140, 140 | 140, 196 |

Counts are in mark order zero, one. Row two is the subtracted row in zero-based numbering. The changed control leaves the first body neutral, losing the simultaneous test. Multiple words with one feasible mark are promised.

## Removing exceptional inputs

Let $`p_i`$ be the chance of output one in experiment $i$ for a given short algorithm, with $`|p_1-p_0|\le a`$. Remove any mass $`d_i\lt1`$ from each law and write $`u_i`$ for its conditional output probability. Then
```math
 |u_1-u_0|\le
 \min\left(1,\frac{a+\max(d_0,d_1)}{1-\min(d_0,d_1)}\right).
```
For the forward difference,
$`(1-d_1)u_1-(1-d_0)u_0\le a+d_0`$.
When $`d_0\le d_1`$, add $`(d_1-d_0)u_1\le d_1-d_0`$. Otherwise subtract $`(d_0-d_1)u_0\ge0`$. Exchange indices for the reverse direction. No expansion into monomials after conditioning is required.

Write $`\epsilon`$ for the upper bound on failing to produce exactly the mark of the experiment. The [masked row agreement](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md) and fixed signed address map give the short-test hypothesis **before** removal. For
```math
 L=(N/2048+1)(K-d+1)-1
```
use $L$ classical or $`\lfloor L/2\rfloor`$ coherent calls. Here $d$ without a subscript is the source block count. With fixed good anchors take $`a=0`$. With sampled public anchors take $`a=2\cdot2^{-N/1024}`$. Each body has the same agreement on every shorter selection including its quinary data. Multiplication across independent bodies preserves it even if all queries concentrate on one body. For adaptive reads expand each transcript separately. For coherent reads apply the [polynomial method of Beals and coauthors](https://arxiv.org/abs/quant-ph/9802049) to response indicators. An XOR call is linear in these indicators, hence the probability uses at most twice the number of calls. Charge bad public anchors on the final bounded probability. We use the same private rows throughout an execution.

Two conditionings matter.

1. Keep only draws with the correct forced answer. Each deletion mass is at most $`\epsilon`$. Put $`\eta=(a+\epsilon)/(1-\epsilon)`$. The conditional output gap is at most $`\eta`$, whereas a solver with per-input success at least $`2/3`$ requires at least $`1/3`$. This is impossible for $`3a+4\epsilon\lt1`$, precisely the parent margin.
2. Keep all valid draws. Some may force the other answer. If the invalid fraction was $`d_i`$, the remaining misoriented fraction is at most $`(\epsilon-d_i)/(1-d_i)\le\epsilon`$. The conditional gap of a correct solver is at least $`1/3-4\epsilon/3`$ since the correctly oriented fraction earns success at least $`2/3`$. The upper bound still applies with these actual deletion masses. At the printed parameters even the common bound $`\eta`$ lies strictly below this lower bound.

There is a stronger cost consequence for the second law. First use the first conditioning. Cut the solver off immediately before the next call beyond its short budget $B$, returning an independent fair bit on this branch. Let $`f_i`$ be the conditional probability of that branch and $`c_i`$ the original success. Truncation reduces success by at most $`f_i/2`$. Thus
```math
 (f_0+f_1)/2\ge c_0+c_1-1-\eta\ge1/3-\eta .
```
In the second conditioning the correctly oriented fraction on each side is at least $`1-\epsilon`$. Averaging with equal prior **after** conditioning separately on each side, the expected cost on valid inputs is at least
```math
 (B+1)(1-\epsilon)(1/3-\eta)
 =(B+1)(1/3-4\epsilon/3-a).
```
This uses an actual stopping flag on a finite clock extended to every input, with arbitrary replies permitted outside the promise. An always-issued coherent call counts in full. No coherent branch amplitude is treated as a fractional call. The original $`4HJm`$ retrieval and exhaustive computation give the upper bound in the query model.

## Attaining the conditioning loss

Extend each miniature by two new coordinates $`t_1,t_2`$. Choose three uniform additive shares $`s_0,s_1,s_2`$ with sum $e$ modulo three. Replace the ternary second equation by
```math
 y=s_0 z+t_1+t_2,\qquad t_1=s_1 z,\quad t_2=s_2 z .
```
At five add $`(1+g)t_1=1,\ t_2=1`$ with a public bit $g$. Every old cover has one extension since these coordinates have nonzero quinary values. Give each body its own independent shares conditional on its enable. Use $`g=0`$ on the right. On the left give $g$ in the following table of equally weighted triples, ordered as left enable, right enable, public bit.

| Experiment | Four triples including repetitions |
|---|---|
| Zero | 010, 010, 011, 111 |
| One | 101, 101, 100, 000 |

Both unconditioned laws have a fair public bit. Even given that bit any two distinct shares have the uniform product law, and all other entries are fixed. This covers adaptive two-entry reads and one coherent call with the entire quinary side supplied. In each experiment the last triple fails the promise. Removing it leaves public-bit means $`1/3`$ and $`2/3`$. This attains the exact conditional bound with $`d_0=d_1=1/4,\ a=0`$ on the distributions. The bit need not be right on each individual input. This small affine test makes no distance or rate claim.

The checker verifies all 21 pairs of the six varying ternary positions including repeats against the complete public signal. Each law has 324 draws, 243 valid. All pre-removal histograms agree. Every conditional histogram pair has total variation $`1/3`$. A separate eight-atom check of the scalar inequality gives 24,336 comparisons with 94 nontrivial equalities at zero initial gap.

## Growing parameters and the margins

Retain the [two upper and lower sections](certifying-linear-check-support-at-both-demand-primes.md), with the revised parameters of the [forced-answer construction](one-forced-demand-answer-under-a-private-exchange.md). For $`n\ge4`$,
```math
\begin{aligned}
 d&=14n+8\binom n3,\quad D=256d,\quad m=4000\lceil\log_2(D+1)\rceil,\quad N=Dm,\\[0pt]
 g&=D/16,\quad s=99m/100,\quad Ks+r=3N/400-(n+1),\quad 0\le r\lt s,\\[0pt]
 J&=K+1+d,\quad H=D-d-J-1 .
\end{aligned}
```
The lower space costs $`N/500+gm/125=N/400`$, so the old variables, scalar and upper digits complete exactly $`N/100`$ per body. Rounding gives $`3D/400\le K\lt19D/2500`$ since $`3N/40000\ge s+n+1`$. Thus $`64J\lt D`$ and $`K-d\ge23D/6400`$. The older shortcut $`K\ge2d`$ need not hold. Interpolation of the planting polynomial needs only $`K-d`$ free coefficients and the sparse anchor proof still has $d$ extra anchors. In fact $`N/2048`$ is integral and $`(3^s-1)^d\ge2^{3sd/2}`$ beats the anchor count $`2^{8N/2048}`$ by the stated margin.

Row subtraction preserves the span. Restrict a nonzero check to one nonzero body. Interpolation requires more than $g$ active blocks if the lower functional is nonzero, and otherwise more than $K$ if the upper functional is nonzero. These exhaust the possibilities because the small inner space is annihilated. The revised inner dual thresholds cost exponents $`15/8192+8/32768+1/2000\lt3/1000`$ and $`12/960+8/4096+1/2000\lt15/1000`$ in the parent sparse count. Hence support exceeds
```math
 \min(gm/8192,Km/960)=N/131072=2N/262144.
```
On four names the integer lower bound is 10,773 sites among 2,703,360,000. The two excluded call counts are 54,780,082 and 27,390,041.

For the independent body take $`\lceil119D/250\rceil`$ tests, available since $`H-2K,\ 128d-1-K,\ 127d-J-K`$ all reach this threshold by the displayed bounds. The message dimensions without and with upper terms are at most $`26N/10000`$ and $`101N/10000`$, using $`d+1\le N/10000`$. In the next table $`A,B`$ are their numerators for the two primes, $`cm/100`$ is the number of digit tests per block, and $`1-1/v`$ is the preconditioning digit survival. With both active, their sections overlap on at least 98 percent of the digits. With just one active, the opposite middle word on its zero pads has at least 10 or 20 percent zeros, losing at most one percentage point outside the active section.

| Active | $A$ | $B$ | $c$ | $v$ | Certified $j$ |
|---|---:|---:|---:|---:|---:|
| Both | 101 | 101 | 98 | 15 | 64 |
| Three | 101 | 26 | 9 | 3 | 25 |
| Five | 26 | 101 | 19 | 5 | 10 |

After paying $`2^{2D}\le2^{5N/10000}`$ for nonzero conditioning, each row costs less than $`2^{-jN/10000}`$. The exact integer comparison is
```math
 (3^A5^B2^{j+5})^{250}(v-1)^{11900c}\lt v^{11900c}.
```
All three clear the required numerator nine. With no active upper terms every old simultaneous zero persists. These bounds apply to the old envelope, so no second charge for another trial mark is needed.

On the planted side set each old variable to $`\beta-1`$ and include the all-ones source shift. For zero mark the possible active clause residues are $`-2,1,4,7`$ and for one they are $`1,2,3,4`$. Neither list hits zero modulo fifteen with or without the inactive increment ten. The old exclusions and requested coordinate also survive. The [planting and finite clock](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md) then give the parent bound
```math
 \epsilon=3\cdot2^{-9N/10000}+H/3^s+2\cdot2^{-N}.
```
Here the middle term charges a polynomial root on a private point and the last term charges the two incomplete cycles. In particular $`H\lt D\lt2^{s/4}`$, $`s\ge59400`$, and both $`\epsilon`$ and $a$ are below $`2^{-60}`$. This verifies both conditional comparisons. The statement concerns the algebraic unique-mark promise. It does not place the two experiments inside the narrower class where both bodies must separately be sound SAT reductions.

## Reproduction

Run `python3 -B experiments/checking_the_forced_answer_before_and_after_the_shared_unit.py` at `d71c309e8`. The parameter checks cover source sizes four through 1029. The signed clause address map and full private word reconstruction are granted. [ConditionalDemandAdvantage](../lean/ConditionalDemandAdvantage.lean) at `907efc299` checks `change` and `furtherCall` under the stated scalar assumptions. With Lean 4.19.0 in the project mathlib checkout run `lake env lean --trust=0 -DwarningAsError=true /absolute/path/to/ConditionalDemandAdvantage.lean`. Both axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`. The affine construction and algorithmic interpretation are outside these two lemmas.
