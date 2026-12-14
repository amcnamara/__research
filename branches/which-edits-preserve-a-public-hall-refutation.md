# Which edits preserve a public Hall refutation?

The two signed [proper Hall cuts](compiling-the-failed-matching-from-the-numbered-clauses-alone.md#signed-controls) each have 4,529 old clauses. For each frozen proof **exactly 29 old clauses can be dropped**, in any combination, with deleted references sent to zero. Of these, 28 are actually referenced. A different test allows flipping all occurrences of each of 1,040 names independently. The remaining 122 names must retain their signs. These are exact statements about reusing the same trace under each operation separately. They do not minimize the number of clauses needed for unsatisfiability.

## Input and receipt

I grant the producer at `fb4be8b74`, its border basis and matching hypotheses in `b5c34a9d7`, and the comparison with the earlier counting gates at `c8ab64f6b`. [My independent replay](../experiments/reading_which_changes_preserve_a_signed_hall_refutation.py) uses just a list of ordered signed triples and a JSON trace. It imports no reader, generator or proof checker. It ranks absolute names in increasing order to interpret references. In its own polynomial ring it reverses the variable numbers and uses radix four for exponents. Thus all products through total degree three have distinct encodings for distinct formal monomials, including repeated variables.

Each old clause contributes the product of its three false-literal indicators over the binary field. A positive literal on $x$ contributes $1+x$, a negative one contributes $x$. Fresh names form a consecutive sequence. Their two input legs must be earlier distinct names, with signs allowed. The checker reconstructs the four forbidden parity corners for an XOR. For an AND with signed inputs $x,y$, fresh output $z$ and signed original pad $p$, the added clauses are

```math
 (\neg x\vee\neg y\vee z),\qquad
 (x\vee\neg z\vee p),\qquad
 (y\vee\neg z\vee p).
```

It checks that neither input name equals the pad name. Evaluating $`z=x\land y`$ extends **every** assignment for either value of $p$. The pad can weaken the added equations without making the extension impossible. Product depth increases by one at an AND and by zero at an XOR, starting at zero on all old names.

The line list starts with zero, followed by all old and new clause products, then $`x^2+x`$ for every name and finally the trace lines. A line adds earlier polynomials multiplied by listed monomials. Each term must fit the cap of three **before** the addition. The operation count includes the number of variable factors across those multipliers and one fewer addition than the number of terms in each line. No field reduction or squarefree evaluation is permitted in this check. The final polynomial must be one. If an old assignment satisfied the received clauses, its extension would make every line zero, a contradiction. This proves soundness independently of correct parsing by the producer.

[The driver](../experiments/check_the_signed_hall_refutation_after_editing_incidence.py) gives a fresh isolated Python interpreter the clause and proof files in a temporary directory. It compares the verdict separately with the [original verifier](../experiments/replay_a_printed_cubic_extension_trace.py). The six full replays all reached formal degree three. The byte count uses compact JSON for the trace only.

| Input rows | Signing | Old names | Added rows | Total names | Product depth | Trace lines | Operations | Bytes |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 4,529 | 0 | 1,162 | 818 | 1,384 | 2 | 2,555 | 16,324 | 215,918 |
| 4,529 | 1 | 1,162 | 818 | 1,384 | 2 | 2,549 | 16,295 | 215,541 |
| 4,541 | 0 | 1,167 | 766 | 1,376 | 2 | 2,559 | 17,363 | 228,519 |
| 4,541 | 1 | 1,167 | 766 | 1,376 | 2 | 2,560 | 17,448 | 229,552 |
| 8,656 | 0 | 2,210 | 796 | 2,414 | 1 | 4,196 | 37,398 | 518,524 |
| 8,656 | 1 | 2,210 | 796 | 2,414 | 1 | 4,190 | 37,364 | 518,053 |

The first two runs use 152 XOR and 70 AND gates apiece. The middle runs include the extra pad, free parity wires, signed 129-bit relabeling and duplicate clause. The last pair uses grouped duplicated choices. All additional results below refer to the first two runs.

## A linear test for every edit of the input polynomials

The relevant comparison is [Grochow and Pitassi, 2014 v1, section 1.3.3, pages 9–10](https://arxiv.org/pdf/1404.3820v1#page=9). Their rule-based circuits for polynomial calculus are linear in the axiom placeholders. I grant this observation and the corresponding Hilbert-like ideal proof system formulation. It suggests propagating changes through the whole trace. The final identity alone misses the cap test on the way to it. The distinction also matters for extension variables. For example, [Impagliazzo, Mouli and Pitassi, CCC 2023, pages 2–3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol264-ccc2023/LIPIcs.CCC.2023.7/LIPIcs.CCC.2023.7.pdf#page=2) limit dependence to original names in their lower bound. The current binary definitions can read earlier added names. I searched for polynomial calculus with extensions, axiom support, ideal certificates, proof trimming and earlier local support controls. I found no correction affecting the linearity fact or existing decision on these proof files. No priority claim is needed.

Keep the gate list, multipliers and numbering fixed. Assign each old clause slot an additive change of formal degree at most three. Propagate the changes by the line rules, starting all other inputs with change zero. Suppose the old operand $P$ changes to $`P+H`$. At a use with multiplier monomial $q$, put $`d=3-\deg q`$. Since the base trace passed, $`\deg P\le d`$. Then

```math
 \deg(P+H)\le d\quad\Longleftrightarrow\quad \deg H\le d .
```

This follows by addition and subtraction inside the same filtered vector space. Require every coefficient of $H$ above $d$ to vanish. Only after recording these constraints, discard the terms exceeding the cap in $qH$. Add the remaining changes to form the next change. At the last step set the entire change to zero. Induction on the first failing use proves exactness even if one polynomial is used several times with different multipliers. At a fixed cap the coefficient count per line is polynomial in the total number of names. The conditions are linear in the initial changes. They give a polynomial-time test of the whole binary kernel for any explicitly parametrized linear family. For nonlinear edits the same test gives constraints on the parameter monomials, which may require a separate solver.

For a common edit polynomial $`D\ne0`$, change old row $i$ by $`b_iD`$ with binary $`b_i`$. Every change has the form $ED$. Its degree test is

```math
 E=0\quad\text{or}\quad \deg E+\deg D\le d
```

by the integral domain property, and $`ED=0`$ precisely for $`E=0`$. The passing masks therefore depend only on the degree of $D$. Using a dummy variable to that power gives the entire test. [The Lean proof](../lean/DegreeOfAnEditedHallLine.lean) of `EditedHallLine.degreeProduct` and `EditedHallLine.changedParent` establishes this degree step for an integral domain by a degree-compatible order. With Mathlib `c44e0c8ee` on the search path, `lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/DegreeOfAnEditedHallLine.lean` passed. Both report `propext`, `Classical.choice` and `Quot.sound`. The trace induction and numerical ranks are separate checks.

## What survives on the two files

All slot changes here keep the original name list, so gates, pads and field equations have the same references. Every name occurs at least seven times. The tests count positions from zero when identifying a particular trace step or old clause.

### One clause at a time

Changing a nonempty subset of the signs on a fixed support changes the polynomial by degree exactly two. The cubic terms cancel and each flipped sign changes the coefficient on the opposite pair. Changing the unordered triple of names changes the cubic part. Thus the common-polynomial test of degree two or three decides **every** one-clause edit of the respective type by testing the unit vectors. Reordering literals by itself always preserves the polynomial.

| Edit | Constraint rank | Detected positions | Positions allowing the edit |
|---|---:|---:|---:|
| Different signs on the same names | 75 | 4,486 | 43 |
| Different triple of names | 132 | 4,500 | 29 |

Detected positions are the nonzero columns of the constraint matrix, counted before and after imposing the conclusion with the same result. Direct checks toggle a sign and replace an incident name at a representative position in each of the three resulting classes. The two signings have identical position sets.

### Deleting any subset at once

Now take independent bits $`b_i`$ and change old polynomial $`f_i`$ by $`b_if_i`$. On each file the intermediate conditions have rank 4,441. The final equation brings this to 4,500. The whole matrix has just 4,500 nonzero columns. These columns are therefore independent. A mask passes exactly when supported on the 29 zero columns. Only one old slot is never read.

Drop all 29, redirect each deleted reference to the initial zero line and shift later indices. This has exactly the zeroed-polynomial effect just tested. Every original name still occurs. The 14 further slots in the first row of the table may have their signs set arbitrarily at the same time. Each individual allowed change belongs to the full linear kernel on initial polynomials, so sums of such changes also belong. Both verifiers passed on the 4,500-clause files and again after reversing all signs on all 14 slots. The original reader returned `outside` and the compiler declined in all four tests. A further deletion at a retained slot failed. This reuses the already supplied proof. Finding such a proof from the trimmed clauses alone remains separate.

### Reversing every occurrence of a name

Let $`u_j`$ toggle physical name $j$ throughout the **old** clauses only. A clause with false-literal factors $`a_i`$ and support $T$ changes by

```math
 \sum_{\varnothing\ne S\subseteq T}
 \left(\prod_{j\in S}u_j\right)
 \left(\prod_{i\in T\setminus S} a_i\right).
```

Use one parameter column per distinct nonempty subset of a clause support. Across these files the 6,175 columns give ranks 491 and 501 before the conclusion, and 502 on both complete tests. Exactly 122 singleton columns are nonzero. Projecting the row space to the nonsingleton columns loses 122 dimensions. Thus the span contains all 122 individual linear equations setting those bits to zero. Every other nonzero column is indexed by a set meeting the forced names. Consequently all nonlinear equations vanish as well when these names are fixed. This proves that the passing flips form a coordinate subspace of dimension 1,040. Direct replay accepted flipping all 1,040 together and rejected adding the first forced name. General sets of monomial constraints need not admit this argument.

### A partial flip and a real incidence change

* Name 675 is free under the simultaneous operation. It occurs eight times. Assign one parameter per occurrence of this name. Each old clause has at most one, so the changes are linear. The intermediate rank is seven and the all-ones vector passes. Thus exactly two of the 256 patterns work. Flipping only positions 403, 1104, 1465 and 3986 gives the satisfiable sibling. The base proof first violates the degree cap at step 2550 or 2544 depending on signing. Its complementary four-position change also has a witness.
* Change the fourth menu from $`\{4,5\}`$ to $`\{4,1\}`$, leaving all four demands odd. The choices $`(0,3,2,1)`$ on the first four menus work, with the fifth empty. The reprint keeps 4,529 clauses and exactly the same 1,162 original names. On both signings the old certificate fails the degree test at step two, a use of line 6732. Merely checking the number of gates or names would miss the change.

For every positive comparison the compiler declined. The driver checked the public reader's actual word against every received triple and extended it through the fixed gates. The independent proof replay and the original checker both rejected the stale certificate. Numerical evidence is in `3f77ff708` with a clean archive rerun. The fixed-trace tests improve the scope of certificate reuse. Neither acquisition on arbitrary inputs nor either class objective follows.
