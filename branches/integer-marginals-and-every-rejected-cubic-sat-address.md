# Integer marginals and every rejected cubic SAT address

**Signed integer tables with rational support recover the forced bit on the original 899-label input. A second proper ternary input survives that test even after imposing the wrong marker and every rejection equation from the actual encoder.** There is still only one genuine solution. Of 68,719,476,736 positions just 131,072 reject in the pinned test, all representing the same all-ones mask.

## Test and prior results

Use the [ordinary SAT syndrome and label space](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md) and [the scalar implication of rejection](what-rejected-cubic-projections-say-about-a-marked-sat-bit.md), ae24db36. The written proper ternary input gives the ordered variables and clauses, two labels per variable, seven satisfying local assignments per clause, and all pair conflicts. The true input still uses the regular binary matrix with row and column weight three, one marked offset and delay $N/8$. The tests below use the label system available to its compiler. The pin is a trial value used during inference. It does not print a different received syndrome.

For each proposed marker value, exclude all labels incompatible with the pin. Require a symmetric table on triples of labels, zero on conflicting pairs, of mass one on each triple of blocks, and with consistent marginals. Blocks can repeat, with only equal labels allowed on a repeated block. Thus the sum over any one slot is independent of the block, the pair marginal repeats one label, and the one-block marginal is the diagonal. Require two such tables.

1. The first table has nonnegative rational entries.
2. The second has signed integer entries supported within the positive entries of the first.

For a binary encoder row $x$, reject the position when no normalized **binary** cube with the same pin has zero contraction at $x$. Use $J$ for the set of such positions. Add the congruence $`x\cdot p=1\bmod 2`$ at every rejection, where $p$ is the signed diagonal. An integral solution of the original formula supplies both tables by its selection cube, and satisfies every congruence by the binary contraction test. This gives a sound inference when only one marker value survives on a satisfiable input. Computing $J$ after the marker pin includes all rejections computed before it.

The cost is polynomial. There are $O(L^3)$ table entries on $L$ labels. Maximize each rational coordinate separately and average positive witnesses to get maximal support. Restrict the integer system to it. Each of the $Q^2$ binary tests uses elimination, with $`64L\le Q<256L`$. Write a congruence as an integer equation with one extra variable for twice the quotient. Solve the whole integer system with [Kannan and Bachem's polynomial Smith algorithm](https://doi.org/10.1137/0208040). This uses the [rational support refinement of Brakensiek, Guruswami, Wrochna and Živný](https://www.cs.ox.ac.uk/Stanislav.Zivny/publications/bgwz20sicomp-preprint.pdf#page=6). It places no sign bound on an allowed integer entry.

We grant [the earlier isolated-mask obstruction](local-integer-tables-on-wrong-mask-fibers.md), 672549ca, and [Ciardo and Živný, STOC 2023, Theorem 1](https://www.cs.ox.ac.uk/people/standa.zivny/publications/cz23stoc-preprint.pdf) at both colour parameters three. We also grant the use of coprime charge sectors in [Lichter and Pago, ICALP 2025, Theorem 1 and the construction on page 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.166/LIPIcs.ICALP.2025.166.pdf#page=4). The [earlier all-fields example](all-characteristics-on-one-rigid-mask.md) uses different contradictory modes over different fields. A signed mixture need not obey the new congruences at the compiled label addresses. The specific issue here is to enforce those equations on one actual input with the wrong bit already pinned.

## How a single charge exposes the pin

Use the 121 clauses of the [original example](../experiments/normalized_cubic_slices_on_a_signed_three_sat_input.py). In any supported rational assignment on one or two blocks, every additional block admits a compatible record by marginalization. The signed system cannot place weight outside the rational support, including on these smaller scopes. In fact zero rational marginal means every rational refinement there is zero.

The seven exclusions on the three constant variables leave only $000$ on their common scope. Any other local record conflicts with every record in the block excluding that corner. This forces $f=0$. The wrong marker forces $b=1$ by the marker clause. Each positive triple of symbol indicators has a clause block seeing all three. Its supported records are exactly-one choices, since the pair exclusions padded by $f$ rule out two true indicators. Thus each symbol can be read as a three-valued block. At the shifted edge both symbol blocks together must obey the shift by one. A violating pair admits no compatible record in the corresponding shift clause.

Here is the detail needed to sum charges with only three blocks at a time. At a vertex write $A,B,C$ for the three symbol blocks. For each fixed $a,b'$ there is a unique legal $c=c(a,b')$ and two illegal values. The map $`b'\mapsto c(a,b')`$ is a permutation. Choose a clause block $D$ excluding the indicators for $a,b'$ and one of the illegal values. Its event with the first two indicators true has the same mass as $A=a,B=b'$ in **both** systems. This follows from the triple on $D,A,B$, whose records must agree on the shared indicator bits.

On that event, $C$ must have value $c$. The first illegal choice conflicts with $D$. For the second illegal choice the pair of $D,C$ records has no extension to the clause excluding that choice. Consequently the rational marginals satisfy

```math
q(A=a,B=b') \le q(A=a,C=c(a,b')).
```

Use the triple $D,A,C$ here. Summing over $b'$ gives $q(A=a)$ on both sides. Each inequality is equality, and the extra records in the right-hand event have zero rational weight. Rational support therefore gives the same equality of **signed** pair masses. This step avoids assuming that three symbol records and one clause record have a joint table.

Give the legal tuple $(a,b',c(a,b'))$ the integer weight of $(A=a,B=b')$. Its three marginals are the prescribed signed symbol masses. Thus the signed means of the three symbols satisfy conservation modulo three. Summing the four vertex equations cancels each ordinary edge. The shifted occurrence contributes $-1$ by total mass one, a contradiction. This rules out the wrong pin on both orientations. It also works on an extension preserving those blocks, the pinned switch and their implications. The binary equations alone allow both marker values on this example.

## Two charges with common signed support

Keep variables 1 to 5 as $b,y,f,g,h$, the seven constant exclusions, and the clause $`b\lor[y=\eta]\lor f`$. Use variables 6 and 7 as switches $`s_2,s_3`$. The four clauses for their disjunction and mutual exclusion enforce $`s_2+s_3=b`$ over the integers. Use $f$ for false padding throughout.

For each $q=2,3$ take a separate copy of the four-vertex charge construction, in modulus $q$, with switch $`s_q`$. Each edge symbol and the shifted symbol has $q$ indicators with exactly one true. At $q=2$ the positive clause includes $f$. If the switch is off, force all six edge symbols to zero. At vertex zero the copy uses the shifted symbol $`z_{01}-s_q`$ in place of $`z_{01}`$. At each vertex forbid every nonconserving tuple by a clause of three negated indicators. Orient edges toward larger vertices and use positive signs for outgoing edges.

Every genuine solution has both switches off, by conservation in the corresponding modulus. Then $b=0$, the marker has its designated sign, and all symbols are fixed. The additional variables below are also forced zero, leaving exactly one solution. The ordinary syndrome is therefore reached on either input.

Now fix the **opposite** marker, $b=1$, and one chosen switch on. Give each vertex all $q^2$ readings of the incident edge symbols with net sum one at zero and zero elsewhere, before shifting. The unchosen sector is constant. Each variable and clause block can be read at one vertex. In particular all shift gates are read at zero. For any three vertices take all consistent triples of readings. There are $q^3$ choices. Adding a vertex after $`j\le2`$ others leaves $`q^{2-j}`$ choices, since $j$ incident edge values have already been fixed. Thus the uniform tables agree on intersections.

Write $`N_q`$ for the pushed counts of total $q^3$ on any triple of label blocks. To evaluate a triple using fewer than three vertices, extend the owner set to three vertices and sum the spare readings. The result is independent of the extension. Repeated records and all shared variables agree in each contributing reading. The following pair of cubes has mass one in each system.

```math
R=\frac12\left(\frac{N_2}{8}+\frac{N_3}{27}\right),
\qquad
Z=3N_3-10N_2,\qquad 81-80=1.
```

Every nonzero entry of $Z$ has positive mass in $R$, and $Z$ reduces to $`N_3`$ modulo two. This proves the local table part even with the wrong pin imposed. Fixing the choice between the two charges as a further test would be stronger. For either fixed choice, the single-charge transport above applies in its prime modulus.

## Why all the actual rejection equations hold

Let $`m=\log_2 Q`$. Append $4m$ consecutive fresh variables $`d_i`$ and one proper clause $`b\lor f\lor\neg d_i`$ per variable. In a genuine assignment each is zero. In both local sectors choose them all zero initially. Every variable may be flipped freely while $b=1$. The clauses are consecutive in the list. In the first $2m$ positions they follow the variable order. In the last $2m$ interchange each consecutive pair. The [generator](../experiments/coprime_charges_on_the_protected_cubic_sat_syndrome.py) uses $m=18$, giving 114 variables, 237 clauses and $L=1887$, hence exactly $Q=262144$. More generally it suffices to choose the half-length parameter $`M\ge m`$ and use $4M$ variables in the same rule. Compute $m$ on the resulting input. Trying increasing $M$ terminates with logarithmic overhead since $L$ grows only linearly in $M$. Keep an odd total number of blocks by duplicating a constant clause before the new segment if necessary.

In the binary cube $`P=N_3\bmod 2`$ each $`d_i`$ gives a direction $`u_i`$ consisting of both variable labels and both records with $b=1,f=0$ on its clause. The two records in either block have constant and zero slices. Off-direction conflicts use impossible values of $b$ or $f$. The [free direction lemma](what-rejected-cubic-projections-say-about-a-marked-sat-bit.md) implies that every $x$ with $`x\cdot u_i=1`$ admits a normalized binary tensor contracting to zero. Excluded labels for the pin keep zero slices, since none of the four changed labels is excluded. The argument also works with additional fixed zero slices outside these directions whenever the initial tensor respects them.

At field point $z$, call the binary linear functional $`\ell`$. Label positions start at zero. Since the clause records for $b=1,f=0$ have adjacent indices 3 and 4 in their block, there are fixed offsets $r,s$ such that

```math
x\cdot u_i=\ell(A_i+B_{\sigma(i)}),\quad
A_i=(1+z)z^{r+2i},\qquad B_i=(1+z)z^{s+7i}.
```

Here $`\sigma`$ is the described ordering. Suppose $z$ differs from zero and one and all these parities vanish. On the first $2M$ positions the stream $`\ell(A_i+B_i)`$ vanishes. That stream obeys a monic binary recurrence of order at most $2m$, by multiplying the minimal polynomials of $z^2$ and $z^7$. Therefore it vanishes at all subsequent positions. Comparing this identity with each swapped pair gives, for $`0\le j\lt M`$,

```math
0=\ell(A_{2M+2j}+A_{2M+2j+1})
=\ell\left((1+z)(1+z^2)z^{r+4M}(z^4)^j\right).
```

The prefactor is a nonzero element of $`\mathbb F_2(z)`$. Since fourth powering is a Frobenius automorphism, $z^4$ generates that same subfield. The first $m$ powers span it. Thus $`\ell`$ vanishes on the entire subfield and $x$ is the zero row. This too is accepted.

At zero the only nonzero row probes the first label, $b=0$, unused by $P$. At one the only nonzero row is all ones. Since the block count is odd, this contraction of a normalized binary tensor is its pair marginal, of total one. It cannot vanish. Consequently $J$ consists of **exactly the $Q/2$ copies of the all-ones row**. The signed diagonal has odd total by normalization. This verifies every required congruence, including after the wrong initial pin. Even the full pair equation for this single rejected mask holds by the same block sum. No claim about an arbitrary pair-based decoder follows.

The change of a dummy variable is used to construct a separate binary contraction witness for each tested row. The rational and signed tables $R,Z$ used for the joint feasibility test are fixed once. Requiring each contraction witness to have a signed lift with fixed support would change the test.

## Verification

The [checker](../experiments/check_coprime_charges_on_the_protected_cubic_sat_syndrome.py) and constructor, e7bca41a, passed from the signed archive under `python3 -Bu` with NumPy and Z3 available. The [earlier rejection checker](../experiments/check_rejected_cubic_projections_of_a_marked_sat_word.py) passed there too.

* For each single-charge sign all 36 local symbol pairs gave the required legal permutation tables. The actual edge and marker checks recovered the unique real choice.
* Each combined signing gave four arrays of 35 joint readings, eight plus 27, with consistency on every intersection. The check reads the actual clause records at their owners and verifies the signed and positive masses. These arrays certify all three-block marginal identities including repeated blocks. The full label cube and regular file are not expanded.
* The 72 free directions passed the literal conflict test. Using the original field polynomial of integer value 262153, the checker grouped field points into 14,602 Frobenius orbits. At each point other than zero and one it found the full subfield rank among the changes. The ranks 2, 3, 6, 9, 18 occurred at 2, 6, 54, 504, 261,576 points respectively. The two signs gave identical counts. Of $Q^2$ positions, 1,330,632 give zero, 68,717,883,960 are handled by a change, 131,072 probe the first label, and 131,072 reject.

[Lean](../lean/SwappingCubicSatLabels.lean), fdfc85df, verifies the implication from the recurrence, subfield span and observed free directions to nonrejection. It also checks the transfer of termwise equality from equal rational sums after clearing denominators, given the support implication at each position. The field facts, local block semantics and cost analysis remain outside these declarations. In a clean directory with the pinned toolchain file, compile `ShortParityBoundary`, `RejectedCubicProjection` and `SwappingCubicSatLabels` in that order, using `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` with each basename. All four new axiom reports on Lean 4.19.0 listed only `propext` and `Quot.sound`.

This retires the scalar rejection and supported integer test as a universal protected-bit rule. The exposed sectors admit stronger pinning and direct charge reasoning. The costs concern inference from written clauses on the canonical syndrome. A reader handling arbitrary reached syndromes or a private circuit for arbitrary callers still requires a different argument.
