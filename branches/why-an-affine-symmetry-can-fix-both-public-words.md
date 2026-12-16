# Why an affine symmetry can fix both public words

December 16, 2026. Family 947, BIAS. The [conditional clause action](challenging-the-flip-by-copying-contradictory-guards.md) found a separating address without learning either solution, even after the failure of every certified translation by their difference. Here we can block **all** such affine actions at once, including after affine questions, on a family retaining the full [corrected parity choice](two-public-words-with-a-local-correction-to-the-cut.md).

This is about a particular way of justifying a choice. The required program is free to propose an ordinary raw bit directly. On both small tests that shortcut works.

## The attempted guarantee

In a proper formula all clauses have three distinct names. Number all positions including auxiliary ones. On a path to a real word a proposed method can fix the answers to at most $q$ binary affine questions. Allow arbitrary adaptivity and no restriction on how the method found this path. Use binary polynomial calculus through degree $D$ on the input clause violations and the affine equations of the path. That is, functions on Boolean points have their squarefree representatives. Use arbitrary linear combinations and multiply lines of degree below $D$ by single variables. The degree bound is on the whole derivation.

The method looks for an affine transformation $T$ of the positions satisfying two conditions.

1. Its linear part is injective on the simultaneous homogeneous kernel of the questions on this path. In particular any invertible affine transformation qualifies.
2. For each input clause with violation indicator $f$, the polynomial $`f(T(X))`$ belongs to that proof space. There is no requirement that it be another input clause, or that $T$ preserve the path.

**Result.** Extend an arbitrary old proper formula as below. On each path satisfying the conditions, $T$ fixes **each real word reaching that path**. The proof needs no map on the reverse path and no inverse certificate. Thus even on a path reaching just one of two words the method cannot obtain an exchange. It remains possible to guess an answer without the stipulated proof, or to use an action after projecting away positions.

There are older ways of breaking symmetries in proof systems. For example, [Szeider, Lemma 17 and its proof in Section 9](https://ac.tuwien.ac.at/files/pub/Szeider05e.pdf#page=17) constrains homomorphisms of links into a constructed formula. [Gaevoy, MFCS 2026, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol386-mfcs2026/LIPIcs.MFCS.2026.97/LIPIcs.MFCS.2026.97.pdf) prevents small symmetries from moving the main clauses in a resolution comparison. Grant those results. Neither comparison supplies an exchange on two real words by arbitrary affine substitution with low-degree proofs on a chosen leaf. Conversely this argument gives no lower bound on length for those resolution systems. No priority claim.

## A private formula and a switching test

Use an unsatisfiable proper triple system $K$ on $n$ variables $Y$ such that

```math
 D\ge3,\qquad
 W_D(K)\cap P_2(Y)=\{0\}.
```

Here $`W_D`$ is the proof space above and $`P_2`$ consists of polynomials of degree at most two. We prove existence below. Use the same $K$ for every copy.

A copy has a guard $g$ and private $Y$, pinned to zero if $g$ is zero. For each ordered clause $`(a,b,c)`$ of $K$ compute one new bit $`t=g\land\neg a`$ and impose $`\neg t\lor b\lor c`$. Print the three defining clauses for the AND. Pad all short clauses by taking both signs on the required distinct spare positions. Thus a copy has $`B=1+n+|K|`$ names. In a real solution every one of them is zero.

In the proof let an **active** copy have $`g=1`$ and calculate its new bits at a formal $Y$. Each coordinate is affine in $Y$. Each violation after substitution is zero or an input violation of $K$. In particular these active settings are never mistaken for solutions.

A useful rule follows. Suppose a substitution of the printed names is affine in one common $Y$, keeps the path equations and takes each clause violation to zero or an indicator from $K$. It carries every proved equation into $`W_D(K)`$. Indeed linear combinations commute with it and each multiplication can be written using the constant part and the individual variable multiples within the same degree. In particular, **a proved equation whose image has degree at most two must vanish identically**, on the entire private cube. We will use substitutions that also choose some extra bits as affine functions of $Y$.

## Groups of different sizes

Take $m$ old positions, numbered from zero in this description. Give each old bit $i$ and value $b$ two groups. For $`s=4m`$ their indices in increasing-size order are

```math
   j=2i+b,\qquad s-1-j .
```

Both groups bear the same literal $`[X_i=b]`$. At an old word $x$ call the $`2m`$ groups whose literals are true available. This is only an indexing convention. The literal can hold while all its guards are zero.

In group $j$ put $r$ disjoint pairs of copies. With each pair of guards $`(g_0,g_1)`$ associate $`p_j`$ additional bits, called the free positions of this pair. Impose the following.

- Each guard and each free bit implies the group's literal.
- Each free bit implies $`g_0\lor g_1`$.
- Two guards from different groups cannot both be one.

These are proper after padding. Retain the old clauses. Every old word satisfying them extends uniquely, with every new name zero. Nothing about the groups need be supplied to a prospective bit chooser.

Let $`a=q(n+1)`$. Define bounds

```math
 L_j=(r-a)p_j-q-m,\qquad U_j=r(2B+p_j).
```

Use parameters satisfying

```math
 \min L_j\ge2,\qquad
 2\min L_j\gt\max U_j,\qquad
 L_i\gt U_j\quad(i\gt j).
```

For instance take $`r=4s(a+1)`$, $`A=4(B+m+q+1)`$ and $`p_j=A(s+j+1)`$. For adjacent indices the difference is at least $`rA/2-q-m-2rB\gt0`$ because $`2sa\le r/2`$. Also $`2L_0-U_{s-1}\ge rA-2(q+m)-2rB\gt0`$. The minimum bound is immediate. The number of names is $`m+\sum_j U_j`$. There are quadratically many guard exclusions at most and only a constant number of other clauses per printed position.

## What remains after the questions

Fix a word reaching the path, with old part $x$. Let $y$ be the old part of its image under $T$, a real word by the proof condition. Fix one available input group $j$. Set the other groups to zero throughout. The following variations of group $j$ need only take the clauses to equations on $K$.

Regard each activation as contributing a column to the change of the path answers. Each entry in that column is the affine function of $Y$ obtained using the active rather than the zero string. No other copy's contents enter it. Thus the coefficient matrix for these changes has rank at most $a$. Choose independent pivot columns. Discard for the moment the pairs touched by any pivot, at most $a$ pairs. Prescribe the **same** two-bit value $h$ to every untouched pair. Keep other nonpivots zero and set the pivots by linear elimination so the path changes vanish identically. The resulting guard vector depends linearly on $h$ and vanishes at zero.

On the free positions of untouched pairs take the kernel $`E_j`$ of the questions, restricting the questions to just these positions. Its dimension is at least $`(r-a)p_j-q`$. Use zero on all other free positions. At any of the three nonzero values of $h$, any vector from $`E_j`$ is permitted, even one chosen affinely in $Y$. Every untouched pair has a guard on. The old literals hold, the cross-group prohibitions hold, and only violations of $K$ can remain. These are valid substitutions for the preceding rule. Arbitrary signed permutations cause no change to the argument since only differences enter the probe calculation.

## The rank comparison

Let $M$ be the linear part of $T$. For a nonzero $h$, look at the output while varying $`e\in E_j`$. Each output bit is an affine function of $Y$ plus a linear form on $e$, with the same linear form for all $h$. Injectivity and dropping the $m$ old output coordinates leave rank at least $`L_j`$ in the other outputs.

**All nonzero forms in those other outputs must be in one group.** If two independent forms occur in distinct groups, solve their two equations to make both corresponding output bits one. This can be done with $e$ affine in $Y$, using a right inverse to the two forms on $`E_j`$. Under that substitution the output implications force at least one guard in each of these groups for **every** private $Y$.

Here is the full justification for that last assertion. Binary output clauses are available after summing over the two padding signs, and under the substitution their violations have degree at most two. Hence each holds identically. A private bit at one implies its guard is one, including a gate output by the defining implication. A free bit at one reduces its guard disjunction to a binary whose violation likewise has degree at most two. Two different groups forcing guards on contradict the binary cross-group prohibitions. The substitution therefore cannot exist. Over the binary field any two distinct nonzero forms are independent. With rank at least two this proves concentration in one group, say $`f(j)`$. It is fixed by the linear part and $`E_j`$, independent of $h$.

**This output group is available at $y$.** If its old literal has a nonzero linear part on $`E_j`$, select an output form there independent of it. The same two-equation substitution can make the output bit one while its literal is false. This contradicts the guard and sign implications. The literal thus has no linear part on $`E_j`$. Making one nonzero output form one now proves the literal true identically, even with $`e=0`$. This holds for all three nonzero choices of $h$.

At each fixed private $Y$, with $`e=0`$, the full input is affine in $h$, since the active strings are fixed differences switched by linear functions of $h$. The output literal is affine as well. Its value at $`00`$ is the binary sum of its values at $`10,01,11`$, hence is one. At zero we are back at the actual input word. This gives the asserted availability on its actual image.

**No index can change.** The rank in the destination gives $`L_j\le U_{f(j)}`$. If different groups $i$ and $j$ had the same destination, apply $M$ to $`E_i\oplus E_j`$. The sum is still inside the homogeneous path kernel, so injectivity would require at least $`L_i+L_j`$ dimensions in that destination after dropping the old positions. This exceeds its size. There is no need to activate both sources at once. Thus $f$ is an injection from the available indices at $x$ into those at $y$. It cannot decrease an index. These finite sets have the same cardinality and, by the reverse ordering, the same sum $`m(s-1)`$. Every index agrees. The indices below $`2m`$ determine the old word. Consequently $`x=y`$, and the uniqueness of the all-zero extension gives equality on the entire print.

[MirroredActivationCapacities.ranked](../lean/MirroredActivationCapacities.lean) checks this final inference from the individual and combined dimension bounds. It uses the two copies of each index and one forward map. Algebraic substitution, the rank bounds themselves and the printer are handwritten.

## Cores at growing widths

Here is the triple version of the [local reduction](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#closure-and-extension). Let $n$ be a multiple of three. Take 24 independent uniform partitions into triples and independent signs, so there are $`8n`$ clauses. The expected number of satisfying words is $`2^n(7/8)^{8n}`$, exponentially small. With probability tending to one, for an absolute positive $`\eta`$ and $`u=\lfloor\eta n\rfloor`$, the variables touched by each subfamily $J$ obey

```math
 |V(J)|\ge(15/8)|J|\quad (|J|\le u),\qquad
 |V(J)|\ge 2|J|\quad (|J|\le16).
```

For $`j=|J|`$ and $`v=\lfloor15j/8\rfloor`$, a union bound for failure of the first test is at most

```math
 \binom{8n}j\binom nv(v/n)^{3j}
 \le \big(C(j/n)^{1/8}\big)^j .
```

The probability term uses sampling without replacement in each partition. Choose $`\eta`$ small enough for a summable geometric bound. For the second test take $`v=2j-1`$ instead and use that $j$ is fixed. This costs $`O(1/n)`$ in total.

Take $`D=\lfloor u/1000\rfloor`$ at sufficiently large $n$. For a variable set $P$ of size at most $D$, take the largest minimizer $J$ by inclusion of

```math
 |V(J)\setminus P|-(7/4)|J|,\qquad |J|\le u,
```

and close $P$ to $`C(P)=P\cup V(J)`$. The empty competitor and the expansion bound give $`|J|\le8|P|`$. Unions of two minimizers are feasible. Submodularity gives a largest minimizer, and comparing an intersection and union at nested initial sets gives monotonicity. Every internal clause is included since adding it would improve the objective. Any nonempty further family $H$ within the size limit has

```math
 |V(H)\setminus C(P)|\gt(7/4)|H|
```

by maximality. Thus for nested closures, the added clauses have a matching into the new variables, by applying this inequality to each subfamily. Setting the matched literals true and all other new variables to fixed bits extends **every** earlier legal assignment. This also proves nonemptiness starting at the empty set. Moreover if a small set is contained in a larger closure its own closure is contained there too. Any portion of its minimizer outside the larger internal family would have that strict positive incremental cost, since the new variables include all indices outside the larger closure.

Reduce a monomial of degree at most $D$ on the solutions inside the closure of its indices, using the earliest independent columns in degree-lexicographic order. Reductions are unchanged when moving to a larger closure. A new dependence for an earlier retained column would restrict to a dependence on earlier columns by the fixed extension above. Old dependencies persist. Thus reduction $R$ defined on each monomial separately extends linearly, detects vanishing for polynomials supported on one small set and respects multiplication in the form
```math
 R(X_i f)=R(X_i R(f)),\qquad \deg f\lt D .
```
For the identity, work one monomial at a time in the closure of its indices and $i$. Reduced terms have no larger degree and the closures of their indices with $i$ stay inside that closure. Every violation of $K$ reduces to zero. Therefore its whole proof space reduces to zero.

Reduction acts as the identity on degree at most two. For each monomial of that degree its closure uses at most 16 clauses. For any pair of variables of the closure, every subfamily can be matched outside the pair. For one clause use its three distinct names, and for at least two clauses use the second expansion bound. This makes that pair freely variable on a square with every other value fixed. Any vanishing quadratic thus has coefficient zero on that pair. The same argument with one free position and then nonemptiness removes linear and constant terms. The needed hypothesis follows.

## Cost of restricting the public choice

This construction is polynomial in the old length and $q$ for any fixed polynomial bound on $q$ in the old length. Choose $n$ of order the old length. The number of guards grows along with the number of affine questions resisted. There is no claim of tolerating an arbitrary polynomial in the **enlarged** length.

For a uniform reduction to BIAS on these promised prints, use the [bounded sampling and rejection argument](a-short-test-can-fail-on-a-complete-family-for-the-parity-choice.md#how-small-an-error-is-needed). Draw a single $K$ for all groups. Reject sort-key collisions, check the second expansion condition entirely and check the first on all subfamilies through a fixed $`J_0\ge16`$. Use fresh fair parity for a rejection. The rejection probability tends to zero. By the first bound, splitting the sum at $`\sqrt n`$, the unscreened failure probability is

```math
 O(n^{-(J_0+1)/16})+2^{-\Omega(\sqrt n)} .
```

Choose the fixed screening size after the promised bias exponent and the polynomial enlargement. Thus this error is eventually smaller than half the inverse-polynomial excess required of the proposed procedure. Cap the procedure and normalize its answer even outside the promise. Pull the answer back on every input by inserting the inactive constants. This respects the correction budget and dummy evaluations. The good forwarded draws have probability at least three quarters for large enough inputs, so at least half the promised excess remains after charging the bad draws. Finitely many small lengths can be handled by direct enumeration. This gives the full two-word operation if a procedure is found on the restricted family. In particular this proof does not give the missing procedure.

## Tests on the signed formulas

The [program](../experiments/testing_unequal_private_dimensions_on_two_signed_words.py) uses a six-variable $K$ with exactly one clause on each of the twenty triples. The number of violations ranges from one to six on the full cube. The independent truth-table third differences give the identity matrix. No nonzero sum reduces the degree below three, so there is no line eligible for multiplication in degree three. This proves the required hypothesis **at degree three** for these tests.

The old input has six proper clauses permitting only the two constant words on three bits. The first test covers all three old positions. The second uses only the first position to index its groups. It suffices there since its value determines the real word. The rank accounts for all three old output positions.

| Questions | Groups | Pairs per group | Positions | Proper rows | Simultaneous assignments scored | Address from raw frequency |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 12 | 1 | 13,527 | 42,378 | 38 | 4,180 |
| 1 | 4 | 81 | 228,666 | 1,035,267 | 14 | 97,531 |

The zero-question widths are $`58(13+j)`$. Each adjacent rank inequality has one unit of slack. The one-question widths are 484, 589, 704 and 830, with lower bounds 35,812, 43,582, 52,092 and 61,416 and capacities 43,578, 52,083, 61,398 and 71,604. The selected dense question separates the two real words, so both leaves are tested. The mathematical bound covers **every** such question. The program checks one. For each available group and each reached sign, three private controls preserve the question and fail exactly the number of active copies times the violations of the chosen private string. Only the two actual assignments pass. The printed addresses above were found by maximizing occurrence counts including padding, with no signs, payload chart or assignments needed for selection. The shortcut has no general guarantee.

**Why the reversed order is necessary to this argument.** At 415 names and 1,462 rows use just one group per value of the first position, with free widths 123 and 181. The strict lower and upper bounds are 120 and 178 versus 177 and 235. On the leaf with first bit zero, complement the three old bits and swap the smaller group's positions with the corresponding positions in the larger group. Leave the extra free positions of the larger one alone. This is an actual permutation of the cube. The old names are forced zero on that leaf by the six clauses, and the larger group's positions are forced zero as well. These pins are available in degree three, by summing failures on the restricted old cube and propagating through the implications. After those pins the two proper clause sets agree up to order and repetitions, as checked directly. Thus the image failures are derivable there. But a trial at the opposite label with an extra free bit set loses four rows after the transformation instead of two. The trial alone is not a proof lower bound. The missing implication in the one-order argument is that a one-way increasing injection on two **different** sets of indices need not be the identity.

```sh
python3 -B experiments/testing_unequal_private_dimensions_on_two_signed_words.py
cd ../math && lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/MirroredActivationCapacities.lean
```

Lean 4.19 reports only `propext`, `Classical.choice` and `Quot.sound` for `total`, `recover` and `ranked`. This leaves open direct methods without these certificates, maps with substantial loss of dimension and genuinely nonlinear exchanges. It does not prove a lower bound for an unrestricted solver or either complexity class objective.
