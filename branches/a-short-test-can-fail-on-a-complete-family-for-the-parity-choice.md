# A short test can fail on a complete family for the parity choice

December 16, 2026. Family 947, BIAS. Grant the [public corrected-cut implication](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice), including the [independent review](what-a-separating-parity-with-a-constant-correction-would-compute.md). A chooser receives a proper ternary formula with exactly two unknown words and must output a random parity with a correction on at most a fixed $h$ positions. It must beat probability one half of separating the words by an inverse polynomial on **every** such input. The function and the bound on its form concern all assignments, including dummy assignments.

**Restriction to the family below preserves this whole operation.** In one direction the input is still a proper formula. In the other, a uniform polynomial-time chooser for this family, with the same kind of worst-case promise, would give one on every proper formula. All members of the family at large sizes defeat the [adaptive test in different fields](what-two-word-choices-survive-adaptive-tests-in-different-fields.md), at its stated support, degree and depth budgets. Thus failure of that test can coexist with the full difficulty of the proposed operation.

There is also an actual escape on some of those inputs. Use the exactly-two promise by seeking **two verified words**, without certifying the infeasibility of any other branch. The [program](../experiments/transferring_a_corrected_cut_through_an_inactive_guard.py) does this on the earlier three failed shuffles, then on a set of signed variants. This escape has no guarantee on an arbitrary source.

## Preserving the entire cut

Let $F$ have $d$ names and $m$ proper clauses. With the promise we may take $`d\le3m+1`$ because at most one name can be unused. Let $n$ be the least multiple of four at least $`\max(d,m)`$. Use $n$ old positions and a fresh bit $g$. Take the [four-literal core and private arms](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#an-explicit-print) at this $n$ with a contradictory expanding $K$, **removing the old controller circuit**. The bit $g$ now serves as the activation on its own.

When $g$ is zero, pin the last $`n-d`$ old positions to zero. For each clause $`a\lor b\lor c`$ of $F$ use the following fresh bit and row.

```math
 t=g\lor c,\qquad a\lor b\lor t .
```

The OR uses a negated AND on complemented inputs. Expand every binary clause by both padding signs as before. The counts of positions and clauses in this variant are

```math
 N=1540n+1+m,\qquad M=5382n+2(n-d)+6m .
```

All actual solutions have $`g=0`$ by contradiction of $K$. There is exactly one extension per source solution. Every new bit in that extension is a **constant or a signed copy of a single old bit**. In particular one must avoid a general verification circuit whose internal values can vary nonlinearly even on solutions. An arbitrary parity of such intermediate values would no longer give a parity with a bounded correction.

For the lower bound, $`g=1`$ leaves **all** old labels available to the formal substitution. The padding positions are then arbitrary and each new $t$ is one. Thus the argument for preserving many labels through the adaptive binary questions applies without change. The private sites, their free probabilities, and the local core calculations are identical. Distinct formal labels give differing raw positions even if the difference is just a padding bit. This is why we allow those padding bits to vary when active. Any permutation and complementation of the variables preserves the argument. The bound still concerns certifying a margin by the specified means, even if a different procedure knows both actual solutions.

For the positive transfer, let the inactive setting define a map $W$ on **all** old words $x$, filling each new position by the specified constant or signed copy even if $x$ violates some source clause. With any known signed relabelling, write

```math
 W(x)_j=c_j+b_j x_{i(j)}
```

over the binary field, taking $`b_j=0`$ for constants. Given a returned cut with linear coefficients $a$ and correction $`\phi`$ on $J$, use

```math
 a'_u=\sum_{j:i(j)=u} a_j b_j,\qquad
 \phi'(x)=\sum_j a_j c_j+\phi(W(x)).
```

The resulting cut agrees exactly with the returned one on $`W(x)`$ for every $x$. Its correction uses at most the positions in $`i(J)`$. One can discard all constant arguments and tabulate the new correction on the distinct remaining ones. Repetitions and opposite signs need no additional site. With dummy access alone on a frozen tape, use [the earlier finite differences](../experiments/adding_a_local_correction_to_a_public_parity.py) on the larger input or on this composition. Both cost polynomial time for fixed $h$. This operation is performed by the reduction that made the print. The proposed chooser receives **no** chart.

## How small an error is needed

A random draw of the core is good with probability tending to one. That fact alone would not protect an inverse-polynomial advantage against a chooser which systematically errs outside its promise. We give the bounded sampling cost.

Use the [partition construction and its union estimate](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#expanding-cores-exist). To generate each of the $64$ random partitions, give each item an independent uniform integer key of $`4\lceil\log_2(n+1)\rceil`$ bits and sort it. If there is any tie, decline the attempt and return a fresh fair parity on the original formula. The tie probability is $`O(n^{-2})`$. Conditional on no ties the orders are independent and uniform. Draw all occurrence signs independently as well.

Choose a fixed positive integer $J$ and explicitly test all subsets of at most $J$ clauses of $K$ for the expansion inequality. If one fails, again return a fresh fair parity. This costs $`n^{O(J)}`$. The total probability of a screened expansion failure tends to zero. The probability of an **unscreened** expansion failure is at most

```math
 \sum_{J\lt j\le\sqrt n}(Cn^{-1/4})^j
   +\sum_{j\gt\sqrt n}2^{-j}
   =O\big(n^{-(J+1)/4}\big).
```

Here the second sum bounds the remaining terms up to the expansion cutoff and was then extended to infinity. The probability of a satisfiable core is exponentially small. This uses no decision algorithm for unsatisfiability or for expansion at the full requested scale.

The printed description length is $`O(n\log n)`$. Suppose the promised chooser has excess at least the inverse of a fixed power of that length. Choose $b$ fixed so that $`e=n^{-b}`$ is a lower bound for the excess for large $n$. Choose $J$ with $`(J+1)/4\gt b`$. This is one fixed algorithm for the proposed exponents, with no advice varying with the input. Run the chooser once on an unscreened draw, capping its polynomial clock even on a malformed promise. Normalize any output to a cut with the required form, using a fixed cut on failure. On a good instance this does not change the guarantee. All steps have polynomial worst-case clocks including sorting, dummy calls and the full print.

The probability of a good forwarded draw is eventually at least $`3/4`$. The probability of a bad forwarded draw is at most $`e/2`$. Screened draws have exactly half success since the old words are distinct. The resulting unconditional excess is at least

```math
 \tfrac34 e-\tfrac12(e/2)=e/2.
```

This is inverse polynomial in the original length. Finitely many small sizes can also be solved by enumeration. Thus it would suffice to construct the promised chooser even just for the canonical prints with the stated good cores. This gives no chooser merely from knowing the implication.

[CollapseInactiveParityGates.full and screened](../lean/CollapseInactiveParityGates.lean) verify the signed pullback, bound on the correction support, full-cube equality and the finite weighted probability comparison. The sampling estimate and bit clocks above are separate arguments. The Lean search for a signed projection with repeated positions found no directly applicable prior declaration in the local index. The proof uses the cardinality bound for a finite image and finite sum interchange in Mathlib at `c44e0c8ee6`. Lean 4.19 checked both theorems at trust zero with the standard axioms.

## A way around the negative test on some genuine inputs

A certificate ruling out every distinct pair of solutions with the **same** output would suffice to choose a position. It can be wasteful under the promise. Two complete verified solutions with **different** outputs suffice as well. There is no need in the latter computation to prove that the other branch of a guessed activation is contradictory.

The public test first shortens pairs of padded clauses and counts occurrences in the resulting binaries. It tries the two signs of a most frequent position, starting with the value that reduces more binaries. After propagation it adds the elementary ternary-binary resolvents and opposite-sign reductions of the [binary rule](adding-the-forbidden-patterns-to-find-a-separating-bit.md#a-test-executable-on-the-clauses). At every remaining position it tries each bit. If **both** trials yield complete assignments satisfying the supplied rows, it returns the chosen position. On failure one can again use an independent fair parity. No call needs a supplied word. There are at most two outer signs and twice the number of names in trial propagations per sign, all polynomial.

On the [three shuffles that defeated binary detection](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#an-explicit-print), this choice returned positions $333$, $466$ and $125$ respectively, after checking both assignments on all the original clauses. All three succeeded by proposing the inactive state. For these chains, knowing an old site precludes one constant pattern and the fixed inactive bit requires the other. The remaining implications can then determine every gate. No part of the algorithm makes an inference on the active branch from these values.

Next use proper sources that are directed implication cycles, including permuted, complemented and reordered versions, with the new gate per clause. A padding site can occur more often than the guard. The first site and guard in the first unswitched print have $`28\,766`$ and $`26\,704`$ occurrences respectively. Using the recovered binaries instead of raw occurrences identifies a more useful pivot. Both signs of the guard were tested after independent scrambling. The true pairs below use the low bit first for old position one. Here the solution pair is determined independently in the verification step.

| Old bits | Core bits | Printed bits | Clauses | Old pair | Physical position on each signing | Corresponding old positions |
|---:|---:|---:|---:|---|---|---|
| 4 | 8 | 12,329 | 43,112 | 0 and 15 | 1,537 and 127 | 3 and 4 |
| 6 | 12 | 18,493 | 64,668 | 24 and 39 | 1,065 and 960 | 5 and 5 |
| 7 | 16 | 24,655 | 86,214 | 28 and 99 | 426 and 192 | 6 and 1 |

The six returns and six additional dense cuts per print were tested on every old word. The additional cuts include corrections addressing a copied variable, its original, the guard and a further old bit. All $`2\,912`$ comparisons between physical evaluation, direct pullback and dummy recovery agreed. The small cores are contradictory by explicit verification on all their assignments. They do **not** meet the large-size expansion test at level two. The bounded sampler code separately checks a tie, an expansion rejection and one small forwarded draw. Its small cutoff is for execution testing only.

```sh
python3 -B experiments/transferring_a_corrected_cut_through_an_inactive_guard.py
cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/CollapseInactiveParityGates.lean
```

For arbitrary $F$ there is no reason the inactive case should yield both assignments by propagation. The test above uses the promise to avoid the impossibility proof. It still needs to find both words. The transfer and the proof-system limit leave open what can be computed directly from the proper clauses. Neither BIAS nor either class objective is proved.
