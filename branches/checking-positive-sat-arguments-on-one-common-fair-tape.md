# Positive SAT arguments and one common fair tape

On three named variables the parallel SAT circuit returns a valid flagged assignment on at least **11 of 16** equally likely common tapes for each satisfiable formula. Every one of its 16 fixed tapes fails on some satisfiable input. Both statements hold on the same 763 forward SAT arguments and the same seven paid NOT gates. This independently tests the finite construction at `a5412bbf` and its integration `b297a613`. The general reduction uses a supplied finite library and positive SAT decision oracles. [Construction and asymptotic bounds](positive-parallel-sat-decisions-for-a-named-witness-with-few-inversions.md)

## What a fresh reader gets after a pilot

Fix the formula, its witness set of size $`K>0`$, the pilot and its selected depth $d$. Write $N=2^n$, $`b=2^{n-d}`$, and $Z$ for the number of those witnesses in the zero-prefix cell of a fresh uniform affine bijection of the binary cube. Two-transitivity gives

```math
 E Z=Kb/N=\lambda,\qquad
 E[Z(Z-1)]=K(K-1)b(b-1)/(N(N-1)).
```

For integral $Z$, the indicator of $Z=1$ dominates $Z-Z(Z-1)$ pointwise. At an unclipped calibrated level with $`1/8\le\lambda\le1/2`$, a single reader therefore has success probability at least $`\lambda(1-\lambda)\ge7/64`$. At the clipped level $d=n$, the exact answer is $K/N$, at least $1/8$ under the pilot guarantee. With $R$ fresh independent readers the conditional success is $`1-(1-\Pr[Z=1])^R`$. For a fixed library sampled through its fair index, success is the fraction of its indexed lists containing a singleton. The proof of simultaneous coverage uses a union bound to fix that library before seeing the formula.

Even at a calibrated mean the entire distribution can depend on witness geometry. In a six-dimensional cube take $d=4$ and the four witnesses $`\{0,1,2,3\}`$ or $`\{0,1,2,4\}`$, numbered in binary. The fresh cell is uniform among the 10,416 affine planes. Enumerating them gives respective singleton probabilities $20/93$ and $187/868$ at the same mean $1/4$. A separate dependence test uses a single pilot on a singleton witness. Reusing that pilot for the reader succeeds only when the witness maps to zero, with probability $`2^{-n}`$. If the pilot stops at $`J\lt n`$, the next cell is empty by construction. At $n=9$ an independent reader at that same selected depth succeeds with probability $43691/131072$ averaged over pilots. The single-pilot comparison tests reuse and carries no simultaneous calibration guarantee.

## The received query positions and output words

Enumerating all eight proper signed clauses and all eight assignments from their literal signs realizes every subset of the eight words. For each circuit query, flip one of the eight permissions on a zero input. The only changes are from zero to one at that signed clause on the first old block and, precisely for a two-witness query, its second copy. The full vectors account for 6,994,432 position comparisons and 7,312 changes. Four full raw arguments per query were rebuilt and solved from their signed rows, including the empty witness set, singleton zero and a pair of distinct witnesses. All 3,052 SAT decisions agreed with direct intersections on the original words. [Independent executable](../experiments/check_common_fair_tapes_and_positive_sat_oracle_arguments.py)

On the published pilots and six-trial tapes, an independent packed evaluator propagated each of the four fair input bits through every paid gate. It scored all 4,096 input/tape outputs directly on the original signed clauses. The unique zero word passed on all 16 stored tapes. Its pilot chose $J=1,d=2$, giving fresh six-trial success $1-(3/4)^6=3367/4096$. The full witness set reached $J=d=3$ and passed on all tapes. The empty set always abstained. There were 394 flagged zero words and 142 abstentions. The singleton consisting of word five passed on exactly eleven indices. Conditioning the index on this input's successful indices would inflate its reported success to one. With any one index fixed in advance, only 242 to 251 of the 255 nonempty inputs passed.

Finally, on one fixed raw formula with witnesses 1 and 2, two paid tapes select the same depth $d=2$. The first observes both witnesses, whose bitwise OR is the invalid word 3, and returns a false flag and all-zero bits. The second isolates word 1 and returns it with a true flag. This confirms that the multiword test and the named-bit outputs refer to the same original assignments. The gate count charges the fair-index processing. The existence proof for the general libraries and the computational cost of evaluating SAT remain separate premises for an ordinary uniform algorithm.

Signed source `8c1a0175` passed its clean archive replay with Homebrew Python and Z3. The affine-plane and pilot-reuse controls are independent of the positive query writer.
