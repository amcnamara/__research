# Adding the forbidden patterns to find a separating bit

December 16, 2026. Family 947, BIAS. This [uniform rule](../experiments/adding_binary_indicators_before_choosing_the_public_bit.py) receives the number of names and the proper clauses alone. It can decline internally, in which case it returns a fresh fair parity. Every other return is a single raw position which certainly separates the two words under the [exactly-two promise](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice).

The rule **always finds** such a position on the [guarded cycle](why-a-short-certificate-can-reject-every-corrected-cut.md#the-actual-proper-input), regardless of the numbering and signs of the positions. On that same family every ordering of the [earlier rule](choosing-a-parity-by-compressing-the-local-clause-tables.md) loses the required advantage, and polynomial lists with the stated sparse real certificate cannot even match the fair baseline. This changes the actual choice on these inputs. It does not settle the general operation.

## A test executable on the clauses

Identify each literal with its truth bit. Collapse any two triples differing only in the sign of one name to their common binary clause. Keep all these binaries, omitting triples subsumed by them.

Seek a literal $g$ occurring in at least $40$ binaries. From triples

```math
 (t\lor\neg g\lor\neg u),\quad
 (\neg t\lor\neg v\lor\neg w),\quad
 (u\lor A),\quad(v\lor B),\quad(w\lor C),
```

where $A$, $B$, $C$ are disjunctions of two literals, record the implied clause $`\neg g\lor A\lor B\lor C`$. Require all eleven names distinct. The implementation filters for the binaries $`\neg t\lor g,\neg t\lor u,g\lor u,g\lor v,g\lor w`$. The filter can discard useful inferences. The implication itself follows from just the five triples.

For a common $g$, form the binary polynomials of the violation indicators of the six-literal residuals, one per distinct residual. Use their exact squarefree coefficients, at most $64$ per row. If the **constant one** belongs to their linear span, infer $`\neg g`$. Indeed otherwise every violation would be zero. The first version simply tests whether all these indicators sum to one. The full program uses Gaussian elimination if that fails.

Propagate the resulting units. On the surviving rows resolve ternaries against binaries once, keeping proper triples. Only pivot on a binary literal occurring in at most eight binaries. Repeat the opposite-sign collapse. Try the surviving positions one by one, propagating both values separately by unit resolution. Accept a position if each branch either conflicts or determines all the remaining names. Testing both signs of large occurrence positions early allows a cache. Any literal reached in a nonconflicting incomplete propagation can itself reach only a subset, so cannot finish.

Accepting certifies at most one solution per branch. With exactly two solutions the returned bit separates perfectly. On decline use an independent uniform parity of **all** raw positions. The dummy evaluator is the reported linear form everywhere on the cube.

These are polynomial operations. Even unrestricted enumeration of all five-row witnesses takes polynomial time. In the span test the matrix width is at most the number of squarefree terms of degree at most six. The propagation trials per position cost at most the number of occurrences times a polynomial indexing cost.

One may express each step before the trials by polynomial calculus over the binary field. Resolving to a clause of width at most seven uses only its variables and the pivot. Multiply premise violations by missing factors to get the two parts of the resolvent violation according to that pivot. The linear combination of residuals is used with the common guard factor. In the Boolean quotient these operations cost degree at most eight. Each propagation after pinning the trial bit also uses only constant degree.

## Why it works on the guarded cycle

Use the signed names before relabelling in the [printer](../experiments/guarding_each_old_clause_against_a_certified_key.py). Each old clause has its own violation bit $g$ and a private graph. For every forbidden pattern at one vertex and each selector tuple there are three outer triples with output literals $u$, $v$, $w$, a gate $`t=g\land u`$ and the central triple. The binary pins and AND implications give the filter exactly as required. The private graph gives more than $40$ relevant binaries per controller.

A padded binary and its mate recover that binary. With the printer's first available old name as padding, the private ternaries above have no padding mate. Their supports use three private names or a controller and two private names. Every padded binary has at least one old name. Nor does a recovered binary subsume these five triples. The only other uses of each outer output in unpadded triples are its displayed gate or central use. Each outer triple has its private output. In particular **all intended residuals are present**. This is sufficient for the span calculation even if extra consequences are present.

Each such residual is indexed by one star, its three selector values and the forbidden effective triple. These rows are distinct because the labelled data sites specify the branch at each edge and the graph has distinct vertex stars. For any fixed Boolean assignment, at each vertex exactly the residuals with the actual three selector values could fail. Exactly one fails if the effective parity is wrong, and none otherwise. Consequently the sum of all intended violations in the binary field equals

```math
 \sum_{\text{vertices }v}\left(c_v+\sum_{e\ni v} y_e\right)=1 .
```

Here $y$ uses the selected data bits, without adding a printed variable, and $c$ gives the charges. Every edge contribution cancels. Thus the program derives every $`\neg g`$. All private sites are pinned.

The remaining controller for one old clause $`a\lor b\lor c`$ has $`q=\neg a\land\neg b`$ and $`\neg q\lor c`$. The unpadded output triple for $q$ has no opposite-sign mate on its three names. Each binary implication from $q$ reverses both the output and one input sign compared with the triple. The second AND output triple uses both controller positions. Its only possible matching padded support is the implication from $g$ to $q$, which reverses both controller signs. Thus both output triples survive shortening. Padded implications with the same three names can recover the original binaries, since each uses the same output and one of the other names as padding. They add no further requirement.

Resolving $`\neg q\lor c`$ against $`q\lor a\lor b`$ recovers the old clause. Each such $q$ has only three negative occurrences in the surviving binaries. The old clauses in pairs give the binary implications around the cycle, so both trials at an old bit propagate to the entire old word. Then the two-input gates propagate as well. Any position accepted earlier already suffices.

## Checks after changing the print

The program independently permutes the old clauses and their literal order before printing the two ANDs. It then permutes every position, switches signs, and shuffles every proper row and its internal order. On the following controls the candidate always has one true word on each side. The positions are one-based. They depend on scan order.

| Old names | Side | Printed names | Supplied rows | Residuals | Excluded activations | Returned position |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 3 | 38,200 | 140,992 | 9,216 | 16 | 5,695 |
| 5 | 4 | 42,425 | 156,580 | 10,240 | 10 | 23,257 |
| 3 | 3 | 14,325 | 52,872 | 3,456 | 6 | 6,699 |

The first run in the original scan order gave position $236$. Ordering by remaining incidences and retaining failed literals speeds up the declined trials. Both versions give a separator. The row counts include repetitions. The verifier uses the true words only after the decision and also checks arbitrary inputs, including a reconstruction from dummy evaluations at zero and all singletons.

Now in each copy add an extra activated six-literal test on three edges which do not form a star. Use the same private outer and central construction, with pinned inactive gates. This is redundant on every genuine solution. It changes the sum by a nonconstant violation indicator. At $`23\,915`$ names and $`88\,270`$ clauses the full-sum rule gave zero exclusions in ten groups and no qualifying propagation pair. Taking the span gave all ten exclusions from $`5\,770`$ residuals and position $`3\,444`$ separated the actual pair.

```sh
python3 -B experiments/adding_binary_indicators_before_choosing_the_public_bit.py
```

The binary cancellation is the familiar characteristic dependence of a charged graph. Compare [Berkholz and Grohe, Sections 5 and 6, in particular Theorem 6.2](https://arxiv.org/pdf/1607.04287#page=16) on the different-characteristic degree obstruction and [integer overlap in the earlier public layout](integer-overlap-at-a-switched-parity-on-the-public-blocks.md). The work needed here was to obtain useful violations on the proper signed print and carry them through to the actual two-word choice. A low-degree refutation on a supplied unlifted graph alone would not furnish that choice.
