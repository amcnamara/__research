# Choosing a protected marker in two affine demand kernels

**A solver for one forced bit in these affine systems would recover an arbitrary SAT witness.** Use the same two coefficient matrices for all queries to a given formula. Each system has a solution at each prime separately for either trial. The bit is forced by simultaneous nonvanishing on common positions. The growing construction retains the [certified linear minimum check support](certifying-linear-check-support-at-both-demand-primes.md) and kernel rate $`1/100`$ at both primes.

With earlier replies allowed in the affine offsets, one sequential search works without isolating a unique witness. With only a single live query and all other positions neutral, use isolation before asking for the bits in parallel. Each such query changes sixteen ternary clauses in the signed base print. A bounded-error uniform quantum solver in either model would put SAT in BQP and so give $`P=NP`$ under the external premise $`P=BQP`$. This is a transfer to a specified solver. Its existence remains open.

## The promised operation

The public algebraic input consists of two ordered matrices $`A_3,A_5`$ with the same $N$ columns and two affine right sides $`a_q+\beta c_q`$, one per prime, on a common Boolean marker $`\beta`$. The live change $`c_q`$ is one unit vector. On each query exactly one value of the marker is promised to admit words satisfying

```math
 A_q w_q=a_q+\beta c_q \quad(q=3,5),
 \qquad (w_{3,j},w_{5,j})\ne(0,0) \quad(1\le j\le N).
```

A solver need only return this bit. No uniqueness of the two words or of any private filling is assumed. It suffices to solve the generated subclass on inputs satisfying the promise. Use a uniform polynomial clock on every string, fresh calls, and success at least $`2/3`$ on each promised input. The same reduction applies to the images of the signed printer and of the protected regular lift below. No external chart or source witness needs to be given to such a solver.

In the [earlier homogeneous comparison](a-common-zero-after-reindexing-the-two-demand-systems.md), a disjoint pair gave an alternative to a known sign. Here the two alternatives are both affine. No sign is supplied or used by the reduction. Fixing a dummy control to zero in the header is independent of the correct answer.

## One coordinate per request

Start with a Boolean formula on $n$ variables with $c$ clauses of lengths one through three. Use tautologies or additional fixed variables so that $`d=14n+c\ge66`$. Larger circuits have the usual deterministic gate extensions. Use arithmetic modulo fifteen, hence independently modulo three and five. Write a positive literal as $`x_i`$, a negative literal as $`1-x_i`$. Construct the following old affine coordinates at both primes.

* For each variable take $`x_i-u`$ for $`u=2,\ldots,14`$.
* For each clause take the sum of its literals.
* For each variable reserve a final coordinate, initially $`x_i-6`$. Querying $i$ replaces this coordinate by $`x_i+\beta-1`$. To retain a previous answer $b$ put $`x_i+b-1`$ instead.

The two field assignments merge by the Chinese remainder theorem. The first coordinates require each merged value to be zero or one. On such values the clause sum is between zero and three, so it avoids zero exactly when the clause is satisfied. Neutral reserved coordinates are never zero. An active one avoids zero exactly when its Boolean reply equals the variable. This proves both directions including the case of many simultaneous previous decisions. At either prime the equations alone have a solution for **any** proposed decisions. One may set every $`x_i`$ to zero and take the affine output without requiring joint coverage.

The choice of six controls both printed changes. It is zero modulo three and one modulo five. The neutral coordinate thus has residues $`(x_i,x_i-1)`$. If one replaces just its ternary component, the coordinate passes when $`x_i=0`$ or $`\beta=1`$. If one replaces just its quinary component it passes when $`x_i=1`$ or $`\beta=0`$. Each isolated test loses one direction of the equivalence.

Let $`e_i`$ denote the unit vector on the reserved coordinate for variable $i$, and let $`p_q`$ denote the neutral affine offset. The active translation is $`(5+\beta)e_i`$. The corresponding directions add for previous replies. The coefficient spaces are unchanged. The vectors $`e_i`$ are independent modulo the linear image of the variables at each prime. Every vector in the intersection vanishes on the first thirteen positions of every variable, so its variable increments vanish too.

## Preserving the sign at large minimum support

Apply [the two-layer construction](certifying-linear-check-support-at-both-demand-primes.md#two-evaluation-spaces) to these $d$ coordinates in place of the old graph edges. The first $d$ old symbols, including translations, are arbitrary in its envelope $`U_q`$. Keep the same padding and its free scalar at each prime. Repeat the old affine offsets constantly within their blocks, with zero padding. Set both scalar variables to one for a forward lift. The old linear dimension is now $`h=n+1`$. The kernel padding, nested inner spaces, random multipliers and retained upper-row count are as before. Print an annihilator basis for each resulting kernel. The length is $`N=Dm`$ where $`D=256d`$ and $`m=4000\lceil\log_2(D+1)\rceil`$. Both kernel dimensions are $`N/100`$ and every nonzero check has support greater than $`N/262144`$ on **every draw**.

The [probability argument](certifying-linear-check-support-at-both-demand-primes.md#pricing-the-new-pairs) bounds the existence of a covering pair with any nonzero upper polynomial, allowing all first-block symbols at both fields, all padding scalars and the larger common prefix of upper rows. Its failure probability is at most

```math
 \epsilon_N=3\cdot2^{-9N/10000}+2^{-N}.
```

Thus with probability at least $`1-\epsilon_N`$, the following holds simultaneously for every tested translation, including every adaptive history. Any covering pair must have both upper polynomials zero. Each remaining block perturbation belongs to the local middle space. An old simultaneous zero would persist somewhere in its block, so the old words must cover all positions. Conversely every old satisfying assignment gives a covering pair with all additional messages zero on **every** draw. A good draw is needed only for the reverse direction, and its success does not require detecting it.

Continue writing $`e_i`$ for the repeated block indicator. All the new auxiliary rows together have zero intersection with $`U_q`$, since they would vanish on all zero padding blocks, forcing the upper polynomial to vanish, and the middle space has no nonzero constant. Thus the $`e_i`$ stay independent modulo the enlarged kernel. The annihilator maps them to independent columns. Row-reduce their evaluations to an identity at the top and zeros below, once per formula. This changes no check space. Each query now adds $`5+\beta`$ to just right-side row $i$ at each prime, and the earlier choices add their corresponding constants to separate rows. The affine offsets before this change are $`A_q p_q`$. The reader still verifies the large support under arbitrary row changes.

The growing map costs polynomial time even with explicit matrices. In particular the inner search is $`2^{O(m)}`$ and the random part uses $`O(N)`$ bits. The small tests below use the $d$ old coordinates directly and do not perform this asymptotic enlargement.

## Actual clauses and the two separate field trials

The [writer](../experiments/one_common_pair_of_checks_for_all_affine_marker_queries.py) uses 133 signed sites per coordinate and the two banks of sixty tokens. If $T$ sites are positive, then $`60\le T\le73`$. The desired residue is $`T-59`$, equivalent to $`T+1`$ modulo fifteen. It ranges from one through fourteen, so the two prime words lift exactly when they cover. Choose the indicated count of positives in each pool. Distinct destinations for each bank are available.

Let $`\lambda`$ be the last header control, fixed to zero. Append the literals $`\neg\lambda,\lambda`$ to each signed block of 133 sites, giving length 135. The block contributes $`T+1`$, its complement gives the negative of that contribution, and signed repetitions implement centered coefficients. Each check begins with $q$ signal positions. The first is the reserved literal with neutral value $`o_3=0`$ or $`o_5=1`$. Use $`\lambda`$ at three and $`\neg\lambda`$ at five. For neutral right side $y$ use the other positions to add $`(-y-o_q)\bmod q`$ ones and pad with zeros. The complete signal sum vanishes modulo $q$ precisely at the desired right side.

In row $i$ replace the first literal by the negative marker. This adds $`1-\beta-o_q`$ on the left, hence $`5+\beta`$ modulo $q$ on the right. For a retained reply $b$ replace it by the fixed literal of value $`1-b`$. Link successive packets using $q$ fresh signals and their complements. The [signed completion](a-common-zero-after-reindexing-the-two-demand-systems.md#extension-and-tied-pools) applies since the negated link contributions cancel and a zero total permits the last packet. Each shifted edge uses exactly two proper clauses for every one of its $q$ colors. The reserved input position appears once in each of these and nowhere else. Other positions carrying the same inactive constant are left untouched. The active query changes exactly six and ten base clauses, one literal in each. Retaining a zero changes only the six ternary-field clauses and retaining a one only the ten quinary-field clauses. All other templates and variable indices stay fixed. These are edit counts before regularization.

For either marker the separate prime solution above can be placed in the interval. For residue $w$ choose $`T=60+((w-1)\bmod q)`$ and any subset of that size. Both banks have sixty destinations. Fill the chosen prime's tori exactly. At the other prime use the [moving-defect projection](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md#from-the-graph-to-numbered-ternaries), with the control signs fixed in advance. The repeated constants are fixed signals and introduce no owner. Each packet has at most fifty shifts as required. This gives the trial field witnesses. Varying the residues throughout each affine space and exchanging any positive and negative site in one group proves equality of the projected rows, with their constants. At both fields together a genuine full SAT word must also obey the simultaneous nonvanishing test by the real token bounds and the packet totals.

For any satisfiable query with a forced mark, use the [protected third-order lift and exact regularization](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#the-two-source-bounds). At final length $B$ the genuine short representative has weight at most $`B/8`$ and every marked kernel difference weighs more than $`B/4`$. The difference set is nonempty. At the other trial retain a legal token placement with arbitrary shift controls and use moving defects in both prime systems. Their odd denominators give the opposite binary linear lift, as in the [marked difference argument](searching-for-a-shared-signed-row-can-be-harder-than-reading-the-marker.md#protection-and-an-explicit-layout-rule). This transfers the bit to the ordinary regular syndrome input. The base writer uses $`O(N^2)`$ variables and clauses. The final polynomial enlargement is the earlier theorem. The literal score below concerns the base writer only.

## Two ways to obtain a witness

**Adaptive search.** Make one common reduction draw for the input formula. Query each variable in turn, keeping earlier replies as constants in their own rows. Use fresh solver executions at every call. Amplify by independent majority to error at most $`1/(16n)`$ on promised inputs. The number of repetitions is $`O(\log(n+1))`$. Even on an invalid instance run under the same clock and interpret any unusable output as a fixed bit.

Condition on a good draw and a satisfiable formula. Given any history still admitting a satisfying extension, at least one live answer is feasible. If exactly one works, the conditional failure probability is at most $`1/(16n)`$ by the per-input guarantee and fresh calls. If both work, every Boolean answer preserves an extension. There is no appeal to how the solver behaves on these calls. By a first-failure bound the chance of losing a genuine extension is at most $`1/16`$ on a good draw. The single additional cost for the entire search is $`\epsilon_N`$. Verify the final witness on the source. This prevents every false acceptance, even on an unlucky draw or a sequence of unpromised calls. The argument strengthens the [forced-bit descent](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) by keeping the two coefficient matrices fixed while modifying only the indicated affine entries.

**Parallel queries with no previous decisions.** A source with just the two satisfying words 000 and 111 can produce separate replies 001. To prevent this use [Valiant–Vazirani isolation, Theorem 1.1](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=3) before drawing the two matrices, as in the [earlier witness reduction](a-ternary-root-prediction-for-the-only-positive-sat-clause.md). For clarity, try all numbers of hash bits from one through $`n+1`$, using a fresh uniform affine binary map at each length and requesting zero hash. Impose the hash by parity gates with deterministic private extensions. The input variables here are the $n$ original source bits. If their satisfying set has size $s$ greater than zero, length $`\lceil\log_2 s\rceil+1`$ has expected number $`\mu`$ of selected solutions between one quarter and one half. Pairwise independence bounds the second factorial moment by $`\mu^2`$. Subtracting it from the first moment gives isolation probability at least $`\mu-\mu^2\ge3/16`$.

For each hashed formula take one fresh common draw. Query each original bit with every other reserve neutral. All queries on a good isolated instance are promised and agree with the one witness except for probability at most $`1/16`$ after amplification. For the correct hash length the success probability per round is at least $`(3/16)(15/16)^2\gt1/8`$ since $`\epsilon_N\lt1/16`$. Verify every answer against the original formula. Sixteen independent rounds suffice for bounded error. Query generation is nonadaptive and polynomial, including every hash length and circuit extension. No condition on the output at other hash lengths is used.

In either model a randomized classical solver puts SAT in RP. A bounded-error quantum solver puts NP in BQP. Conversely, on promised affine inputs one can ask the NP question whether sign one has a covering pair. The forward implication, combined with $`P=BQP`$, would solve the conditional objective **if** the quantum solver is built. This reduction does not supply one.

## Numbered checks

```sh
python3 -B experiments/check_affine_marker_queries_on_signed_demand_rows.py
python3 -B experiments/check_a_live_marker_after_frozen_affine_replies.py
lean --trust=0 -DwarningAsError=true lean/AffineDemandMarker.lean
```

The [independent coset counts](../experiments/check_affine_marker_queries_on_signed_demand_rows.py) solve each augmented field matrix with its constant entry fixed to one. They enumerate the two affine spaces and count combinations with disjoint zero sets. For every subset of the eight possible clauses on three distinct variables the result equals the source count after imposing the requested bits. In 768 single queries, 45 force each sign, 675 permit both and three permit neither. The [prefix test](../experiments/check_a_live_marker_after_frozen_affine_replies.py) gives 734 forced, 769 flexible and 289 empty calls among 1,792, with exactly the 1,024 legal final words across all sources. It also checks the 001 failure without isolation.

On the formula excluding every word but 010, the small writer has 49 groups, 46 independent equations per prime and 742 packets. Each of the two neutral words, three queried words and two additional words after retaining previous replies passes all 39,588,550 signed base clauses on 2,977,257 named bits. On both trial values the sparse packet projections agree with both intended affine spaces, including their constants. The three one-bit queries change disjoint sets of sixteen clauses relative to neutral. The sequential prefixes change 16, 22 and 32 clauses in total from neutral.

| Queried position, zero based | Forced bit | Failed row with stale neutral zero | Failed row with stale neutral one |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 3,818 | 1,954,623 |
| 1 | 1 | 40,508 | 2,156,413 |
| 2 | 0 | 77,198 | 2,358,203 |

Each stale word fails exactly one clause, numbered from one. The failure at stale zero is in the ternary field, the failure at stale one in the quinary field. Stale here means keeping the entire previously valid neutral assignment. Even the right marker needs private data changed.

The writer was signed at `c84c1cc2d`, the first scores at `50e0b660d` and the combined adaptive archive at `6f3396e70`. [Lean 4.19](../lean/AffineDemandMarker.lean) checks `residue`, `binary`, `clauseLaw`, `reserve`, `half`, `join` and `adapt` with trust zero and at most `propext`, `Classical.choice` and `Quot.sound`. These statements cover local residue tests and the logical answer conditions. The isolation and support estimates, growing construction and regularization use the arguments above. The full regular matrices and the growing asymptotic codes were not materialized.
