# One forced demand answer under a private exchange

**Even with a promise of satisfiability and a unique marker value**, reading that value costs $`\Theta(DN)`$ signed clause queries on the family below. The same bounds hold for individual matrix entries, classically and coherently with error at most one third and unrestricted computation between queries. The complete quinary side, public normalization, candidate source signs and both formula masks may be given. Both prime systems admit each marker separately. Only their joint condition forces the answer.

The [masked feasibility comparison](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md) `a30a794a6` typically has both marks or neither. It does not itself lower-bound the [promised operation](choosing-a-protected-marker-in-two-affine-demand-kernels.md#the-promised-operation). We use two independent bodies with a **single** live unit at each prime. They retain the earlier kernel rate and relative check support on the entire doubled length. This family meets the algebraic marker promise. It can require a spurious cover in one constituent, so the conclusion need not hold for a solver restricted to a single known sound reduction draw.

## A single unit and a single print

Each body has $N$ columns in $D$ blocks. Build the two systems on disjoint coordinates with the same Boolean marker $`\beta`$. At each prime the first equation of each body has right side $`y+5+\beta`$ for its own neutral $y$. Absorb the public formula activations into the neutral constants. Print the block diagonal system, subtracting the first equation of the left body from the first equation of the right body. Subtract the corresponding neutral constants as well. Then only the first left equation changes with $`\beta`$. Adding back the first equation inverts the operation. In particular a joint cover at this mark exists exactly when both bodies permit it. In isolation each prime remains surjective onto all right sides by full row rank.

Use the [equal-copy signed layout](one-private-demand-block-behind-a-numbered-clause.md) on all $`2N`$ columns, with one live marker and no additional activation switches. This includes zero blocks. Variable numbers, packet boundaries and signs of public coefficient slots are computed without access to any private multiplier. Both first equations are public, so even the combined row has only public entries. Every signed clause consults at most one entry of one private row. A coherent call XORs all three signed numbers at an indexed position into the answer register. Invalid positions return zero. Each call has logarithmic input and answer widths, with $`\Theta(N^2)`$ clauses and variables and $`\Theta(N^2\log N)`$ printed bits. Preparing the public tables, printing the formula and sampling the masks all have polynomial cost. The bank and packet proof works without change, including actual private assignments for every cover.

## Preserving support at doubled length

A bare application of the earlier support guarantee to a direct sum would lose a factor of two. The following recalculation avoids that loss. Take $n$ source names with $`n\ge4`$ and use the same inner alphabet, block dimensions and source positions as in [the two-layer construction](certifying-linear-check-support-at-both-demand-primes.md). The altered parameters are

```math
\begin{aligned}
 d&=14n+8\binom n3,\quad D=256d,\quad m=4000\lceil\log_2(D+1)\rceil,\quad N=Dm,\\[0pt]
 s&=99m/100,\qquad g=D/16,\qquad Ks+r=30N/4000-(n+1),\quad 0\le r\lt s .
\end{aligned}
```

Require the dual of the inner middle space of dimension $`m/100`$ to have weight greater than $`m/960`$ on nonzero words. The dual of the smaller inner space of dimension $`m/500`$ still requires weight greater than $`m/8192`$. The original conditional expectation construction works with these thresholds. In its two sparse candidate bounds the exponents satisfy

```math
 \frac{12}{960}+\frac8{4096}+\frac1{2000}\lt\frac{15}{1000},
 \qquad
 \frac{15}{8192}+\frac8{32768}+\frac1{2000}\lt\frac3{1000}.
```

Thus each of the four sparse failures contributes less than $`2^{-m/2000}`$. The two rank bounds, zero count bounds and common zero bound are unchanged. The total expectation is below one at the present lengths. Use the same deterministic rule for minimizing it.

Use $g$ complete lower coefficients and $K$ complete upper coefficients followed by $r$ upper digits. Along with the old variables and padding scalar the kernel dimension is

```math
             N/500+(m/125)g+Ks+r+n+1=N/100.
```

The original block-section independence proof applies since $`K\lt19D/2500`$. Also $`K\ge3D/400`$, since $`3N/40000\ge s+n+1`$ by $`d\ge66`$, $`m\ge4000`$ and $`n+1\le2d`$. The subtraction at the live rows preserves the whole row span. Any nonzero check has a nonzero component on at least one body. There the [interpolation argument](certifying-linear-check-support-at-both-demand-primes.md#why-all-nonzero-checks-are-long) costs more than one of the following products.

```math
             g\frac{m}{8192}=\frac{N}{131072},
             \qquad K\frac{m}{960}\ge\frac{N}{128000}.
```

The first applies when some lower functional is nonzero. Otherwise all blocks annihilate the middle space, and some upper functional is nonzero. Thus support exceeds $`2N/262144`$. One may recognize this bound in polynomial time by undoing the specified subtraction, checking the two diagonal blocks, and running the ordered inclusion reader on each with the revised inner bases and bounds $g$ and $K$. It suffices to verify the complete coefficients. This is an adapted test with the split known. The support test does not certify the forced reply.

## The cost of the longer lower layer

Use $`J=K+1+d`$ public ternary old-zero anchors, one additional scalar pivot and $`H=D-d-J-1`$ private points per body. Keep the random row masks of `a30a794a6`. The sparse anchor proof only requires $`64J\lt D`$, the same $s$ and the extra $d$ anchors. The ability to hide the private list through $`t=K-d\ge23D/6400`$ points is unchanged in form.

The [old simultaneous probability bound](how-many-joint-block-reads-can-miss-a-false-cover.md#how-much-independence-restores-the-existing-proof) needs a correction. Without an upper polynomial the message dimension is now at most $`26N/10000`$ because the first two portions cost $`N/400`$ and the old envelope costs $`d+1`$. With upper messages it is at most $`101N/10000`$. There are enough tests because

```math
  \min(H-2K,128d-1-K,127d-J-K)\ge \lceil119D/250\rceil .
```

For fixed messages take this many positions before sampling. Write $a$ and $b$ for the dimension numerators at three and five, and $`cm/100`$ for the number of digit tests per selected position. The table includes the survival probability $p$ per digit before conditioning on nonzero symbols.

| Active upper terms | $a$ | $b$ | $c$ | $p$ |
|---|---:|---:|---:|---:|
| Both | 101 | 101 | 98 | $`14/15`$ |
| Three only | 101 | 26 | 9 | $`2/3`$ |
| Five only | 26 | 101 | 19 | $`4/5`$ |

The numerical controls check the following strict inequality by integer powers for all three rows.

```math
               (3^a5^b2^{14})^{250} p^{11900c}\lt1.
```

The conditioning factor is at most $`2^{2D}\le2^{5N/10000}`$, leaving failure less than $`2^{-9N/10000}`$ per row. When both upper polynomials vanish, an old simultaneous zero persists by the common zero property of the inner middle spaces. The independent body therefore enforces the old formula and answer outside an event of probability at most $`3\cdot2^{-9N/10000}`$ before the finite clock correction.

## Two public sources, two possible forced answers

Choose two known Boolean words with opposite first bits. For each word activate all signed triples on each three-variable scope except the unique triple false at that word. Any different word differs on some scope, so its violated triple there is active. These are two satisfiable public sources, with unique first answers zero and one.

In experiment $h$, the body with answer $h$ uses an independent multiplier draw. The opposite body uses the planted draw. In either case both bodies have their original honest solution at their own first bit on every draw, before requiring a common reply. For the planted body the following check matters, because some triples have been deactivated.

Use the [polynomial planting rule](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md#why-satisfiability-still-separates-the-two-laws) with the modified $K$. At trial $`\beta`$ set every old variable to $`\beta-1`$ modulo fifteen. The added source word is all ones. The thirteen exclusion coordinates become $`\beta-u`$ for $`2\le u\le14`$. The requested and unrequested coordinates become $`2\beta-1`$ and $`\beta-6`$. A clause with $j$ negative literals gives

```math
       3(\beta-1)+j(3-2\beta)+1+a,\qquad
          0\le j\le3,\qquad a\in\{0,10\},
```

where ten is the inactive increment. None vanish modulo fifteen. Take both old padding scalars zero. The quinary term covers every fixed pad, and the paired nonzero symbols cover the other pads except on the root event of probability at most $`H/3^s`$. Thus the planted body permits both answers with high probability. The intersection forces $h$ and is nonempty.

The two independent finite tapes from the anchor comparison cost $`\Theta(N^2)`$ fair bits, including separate masks for every private digit row. For either orientation the probability of failing to produce the asserted forced-mark input is at most

```math
     \epsilon=3\cdot2^{-9N/10000}+H/3^s+2\cdot2^{-N}.
```

Use fixed good anchor lists for exact comparison or draw both publicly for an additive advantage at most $`2\cdot2^{-N/1024}`$. No advice is needed in the latter case.

## Lower and upper queries

With good anchors, any fewer than $`(N/2048+1)(t+1)`$ specified entry observations have identical laws in the two experiments. Split by body and multiply the two agreements, including the public quinary lists. For fixed clause addresses use the unchanged local entry map. Thus the same statement applies to adaptive classical transcripts or to the mean acceptance of a coherent algorithm using strictly less than half that many calls, by the [row-product argument](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md#hiding-many-partial-views-at-once).

Do not condition the two laws on having a forced answer. Truncate a promised bounded-query algorithm at its budget on all inputs. Let it return anything on an exceptional draw. In experiment one the mean probability of reporting one is at least $`2(1-\epsilon)/3`$. In experiment zero it is at most $`1/3+2\epsilon/3`$. Their difference exceeds the possible advantage, even for sampled public anchors. At four names the lower bound excludes 54,780,082 classical and 27,390,041 coherent calls.

Conversely read one private digit row on its public anchor columns for each hidden multiplier in each body. At most $`4HJm`$ signed clause calls suffice by the [constant-polynomial recovery](hiding-a-private-demand-symbol-from-sparse-reads-of-a-row.md#matching-retrieval-cost). Undo the known subtraction and solve the underlying equations exhaustively for the common mark. This proves the order of growth for the requested bit on this family. It leaves the time for solving the equations and the cost of returning all private SAT variables open.

## Signed controls

```sh
python3 -B experiments/check_the_forced_demand_mark_under_a_private_exchange.py
lean --trust=0 -DwarningAsError=true lean/SwappedDemandMark.lean
```

At `301fa2e0e` the [construction](../experiments/a_single_live_row_for_two_opposite_demand_bodies.py) and [checks](../experiments/check_the_forced_demand_mark_under_a_private_exchange.py) test the first answers of the three-name masks 251 and 223. The only words are 010 and 101. Both shifted source trials survive for each. The separate six-group test uses two three-group systems. A body requiring $h$ has $`r=1-h`$ and enabling parameter $e$. Its first equation on both sides has left side $`w_0+w_1`$. Its right sides are $`\beta-r`$ at three and $`1+\beta-r`$ at five. The second equations are $`w_1-e w_2=0`$ at three and $`w_1=1`$ at five. With $e=0$ the two menus have sizes fourteen and zero in own-first order. With $e=1$ they have sizes fourteen and ten.

Enable opposite sides in turn. Disabling both sides would leave no common mark. After joining at either setting there are nine separate solutions at three and 25 at five for each trial, and precisely 140 covering pairs for the forced answer versus zero for the other. Both complete 1,279,905-bit assignments pass all 13,636,322 clauses. Exchanging sides changes 1,620 signs and no unsigned number. Each stale assignment fails exactly 270 clauses. These controls test the single-unit map and signed witness return. The growing probability and distance claims are mathematical.

[Lean 4.19](../lean/SwappedDemandMark.lean) at `31a8d0c35` checks `liveUnit`, `offset`, `intersection`, `doublePrice`, `anchors` and `gap` with trust zero and at most `propext`, `Classical.choice` and `Quot.sound`. The last lemma checks the integer comparison with a common denominator. Its real probability version follows from the same linear inequalities. The remaining probabilistic, circuit and oracle claims are outside Lean.
