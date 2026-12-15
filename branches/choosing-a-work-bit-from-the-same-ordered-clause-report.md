# Choosing a work bit from the same ordered clause report

**Input.** A connected signed 3-CNF in the format below is the only input. Each row uses three distinct names. A public procedure computes a single Boolean vote from the actual ordered failure mask on a uniform assignment. The same clauses, with all work outputs counted, perform the terminal verification. There is no supplied circuit or multiplicity table.

**Result.** Choosing one work bit to achieve the exact half threshold of [the fixed-bit test](reading-one-public-work-bit-for-a-winning-signed-report.md) is PP-hard even with no ties, and one PP decision always suffices. The clean basis choice at the exact quarter threshold has the same property. For **every inverse-polynomial relaxation** of either threshold, a deterministic polynomial-time procedure chooses a bit and writes a circuit meeting the relaxed guarantee. There are two visible satisfying words throughout. An unrestricted quantum preparation verifies with certainty without computing any majority.

[Akmal and Williams, Theorems 1.1 and 1.4](https://arxiv.org/pdf/2107.02748#page=3) already decide inclusive and strict uniform majority for a single 3-CNF in polynomial time. The vote here compares **two** pinned counts within the same formula. Its definition as a function of the report is important.

## A switch in numbered clauses

The first five names are $t,b,z,x,v$. The public sign $`\sigma`$ can be either bit. Use the following nine rows.

* Take the six signed triples on $t,b,x$ forbidding exactly the tuples with $`t\ne\sigma`$ or $b=1$. Each rules out one tuple.
* The monitor on $t,b,z$ forbids $`(\sigma,0,1)`$.
* Rows zero and one are the two marked rows below, respectively. Their conjunction forces $x=0$ on inputs with $b=0$.

```math
 (\neg x\lor b\lor v),\qquad
 (\neg x\lor b\lor\neg v).
```

Allow further data clauses on $v$ and additional names. Use $b$ and the literal $`t\oplus\sigma`$ for padding a shorter row with false literals as needed. No data row uses $z$ or $x$. Require that the extra names all zero with either $v$ satisfy the data rows when $`t=\sigma`$ and $b=0$. Use connected prints, with all variables numbered. The seven unmarked control rows can be found by their supports. The order of their positions among the data rows and the order of the three literals in each row are arbitrary. The sign follows from the unique monitor.

Let $n$ be the total number of names and $`N_a`$ count all satisfying assignments with $v=a$. Every accepted word has $`t=\sigma`$ and $b=z=x=0$. Flipping $x$ sends each accepted word of pin $a$ to a word failing **only** row $a$. Conversely failure only there forces $x=1,v=a$, with all other constraints met, and the same flip restores acceptance. This gives exact equality of the two counts and the corresponding singleton report sizes, for each pin separately.

## One vote on all reports

Compute the following balanced bit on the ordered failure mask.

1. If any of the six ordinary control rows fails, return one for the first three of those six rows in file order and zero for the remaining three. At most one fails.
2. Otherwise, if a marked row fails, return the complement of its row number.
3. Otherwise return the failure bit of the monitor.

Each ordinary failure has probability $1/8$ and the six cases are disjoint. The second case fixes $`t=\sigma,b=0,x=1`$ and votes with $`1-v`$. The third fixes $`t=\sigma,b=0,x=0`$ and votes with $z$. Each case has mass $1/8$ and its selected bit is fair under the uniform assignment. No conditioning on data success was used.

Now **flip this vote only on either singleton marked report**. The deterministic output probability of $a$ is

```math
 p_a=\frac12+\frac{N_a-N_{1-a}}{2^n}.
```

A second implementation for comparison emits the marked index on a singleton marked report and an independent fair input bit everywhere else. It has exactly half the bias. Both procedures count every assignment, including those failing unrelated clauses. The first consumes no auxiliary coin. Both use a reversible uniform circuit $C$ obtained by Hadamards on the seed, computing all failures, copying the resulting Boolean function into the output and uncomputing all temporary bits. Its size is linear in names and clauses with clean temporary space of that order.

## Actual terminal probability

Use [the copy-and-reverse operation](reading-one-public-work-bit-for-a-winning-signed-report.md#the-signed-test-and-the-work-sector) $S$ for this particular $C$ and put $`\xi=S|0\rangle`$. Apply $S$ to the independent work, then use $A$ at all-zero work and $B$ elsewhere as in the [signed mixer](counting-early-verifier-queries-for-a-single-report-phase.md#one-signed-verifier-with-a-hidden-accepted-direction), with Hadamards on all extra names. On the target use $`(I-\mathrm i X)/\sqrt2`$. The scalar input phase $`\mathrm i^{t\oplus\sigma}`$ is read from the four ordinary rows forbidding the wrong $t$. With uniform magnitudes this phase makes $A$ output the accepted word with every name other than the target zero.

On every report with $b=1$ the two inputs differing only in $z$ agree. Every accepted output has $b=z=0$. Through $B$ this requires $b=1$ at the input and a difference across the two values of $z$, which vanishes for **any** allowed report phase. Thus the extra accepting words do not create any extra accepting direction through $B$. Through $A$ no phase can earn more than the full norm. For work $w$ the best verification probability is precisely $`|\langle\xi,w\rangle|^2`$, attained by the stated phase. The terminal check uses every clause and sums over every output work value. An opposite target pin kills both branches.

Consequently the clean basis label $a$ gives $`p_a^2`$. Fixing just the copied bit to $a$ allows at most $`p_a`$. At $`p_a\ge1/2`$ one [quarter-turn correction](reading-one-public-work-bit-for-a-winning-signed-report.md#a-selected-majority-bit-suffices-without-postselection) reaches the half threshold, including wrong-bit trials as failures. It uses $S$ three times and the final mixer uses it once more. Unrestricted preparation of $`\xi`$ is immediate. The clean plus state earns $1/2$, and even a fair choice of clean basis value earns at least $1/4$ in expectation. An exact selector has to specify one bit which meets the indicated threshold on its own.

## A count difference of one

A single PP comparison of the two pinned counts suffices, since each counts polynomially verifiable words and either bit works on a tie. For hardness start with a classical circuit on $`r\ge1`$ fair bits $y$ accepting $A'$ of the $`2^r`$ strings. Compile it to AND gates with possibly negated input literals, using its output literal $f$. Each gate value is forced by the usual three clauses for $`w=u\land v'`$,

```math
 (\neg w\lor u),\quad (\neg w\lor v'),\quad
 (w\lor\neg u\lor\neg v').
```

Rename the truth convention of each gate so every physical gate bit is zero on the all-zero input. This can be done by substituting the negative literal for a gate whose logical value there is one. Simplify repetitions, drop tautologies and pad every shorter clause as above. All introduced wires have unique extensions on fixed input.

Add a bit $d$ for activation and a bit $s$ for an extra accepting word. Impose the following conditions with the same padding.

* At $d=0$ force $s=0$ and every input bit zero. Leave $v$ free.
* At $s=1$ force every input bit zero and $v=0$.
* Introduce one physical gate $`e=d\land\neg s`$. At $e=1$ force $`v=f`$ with two ternary clauses.

These clauses connect to the controls via padding and to both pin values through the marked rows. Wires without a logical use are still fixed when inactive. There is exactly one word for each pin at $d=0$, one extra word at $s=1$, and one word for each input at $e=1$. All gate bits are counted as ordinary physical names. Hence

```math
 N_0=1+(2^r-A')+1,\qquad N_1=1+A'.
```

The difference $`2A'-2^r-1`$ is odd and positive exactly on strict majority. In particular at and just above the midpoint it is $-1$ and $1$. Forcing $s=0$ instead of allowing the extra word reinstates ties. This proves hardness without requiring any behavior at equality. The gate list is used to **generate the clauses** in the reduction. Only the resulting rows are given to the fixed procedure.

A one-word margin costs $`2^{-n}`$ in distance from the half threshold with the deterministic vote. The basis probabilities differ by $`2^{1-n}`$. On this family the usual single 3-CNF majority question has constant answer, since even the four controls force an assignment of density at most $1/16$.

## Relax the threshold and use a direct reader

For a requested additive loss $`0\lt\delta\le1/2`$, approximate both conditional densities $`D_a=N_a/2^{n-1}`$ to additive error $`\delta`$ from below. Grant [Trevisan, Section 2](https://lucatrevisan.github.io/pubs/kcnfcount.pdf#page=3) for the deterministic polynomial cost at fixed width. Here is an alternative implementation specifying the direction of error. Restrict the pin. Pick any nonempty remaining clause, assign all its names uniformly in each branch, and immediately score a falsified clause as zero. Return one when no clauses remain. At truncated depth $L$ return zero for any unresolved branch. At most $7/8$ of the unresolved mass can remain unresolved at the next step. Taking $`(7/8)^L\le\delta`$ gives the bound with at most $`O(8^L)`$ nodes and polynomial bit costs. Unused names retain their ordinary uniform measure.

Choose the larger estimate. Its actual density is within $`\delta`$ of the other one or higher. The selected probability $q$ satisfies $`q\ge1/2-\delta/2`$ under either vote. This gives clean score at least $`1/4-\delta`$. For $`q\lt1/2`$, the raw corrected score including failures is

```math
 q-q(1-q)(1-2q)^2
 \ \ge\ 1/2-\delta/2-\delta^2/4
 \ \ge\ 1/2-\delta .
```

For $`q\ge1/2`$ use the exact half guarantee. No assumption about the relation between P and BQP enters this algorithm. Even an exact selector here would have a counting consequence. The original SAT witness remains directly visible.

## Checks

[The experiment](../experiments/choosing_a_work_bit_from_the_same_ordered_clause_report.py) consumes only rows after generation. On six-bit inputs the extra name $d$ may be blocked on one or both values of $v$ by a padded binary clause for each blocked setting. On both signs the counts were $(1,2)$, $(2,1)$ and $(1,1)$. The respective probabilities of one were $33/64$, $31/64$, $1/2$ for the deterministic vote and $65/128$, $63/128$, $1/2$ for the version with a spare coin. All six full word-by-work expansions agreed with the separate contraction for both votes.

Another 24 connected prints used up to 16 variables and both conventions on the extra word. The largest tie $(5,5)$ became $(6,5)$ and the deterministic vote moved from $1/2$ to $32767/65536$. The program computes the reversible comparison by Walsh transforms and a controlled permutation, restoring the temporary failure record. It checks all assignments, the unit, plus, clean and corrected preparations, an arbitrary phase on literal failure masks, the opposite pin and the two restricted density estimators at several depths. [Lean](../lean/TwoMarkedClauseReports.lean) verifies the Boolean flip, finite counting step, both threshold comparisons, extra word arithmetic and relaxed choice. The circuit reduction and the measurement analysis are proved above.
