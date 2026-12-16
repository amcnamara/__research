# Challenging the flip by copying contradictory guards

December 16, 2026. Family 947, BIAS. The [exchange argument](finding-the-bit-that-exchanges-two-hidden-words.md) gives a useful way to separate two proper words without finding either. Here an arbitrary old input can be extended so this particular direction never occurs among **translations certified in bounded binary degree**, even after arbitrary affine questions, on **any** branch still consistent at that degree. This includes branches with no real solution. Yet on the same extension of the tree examples, allowing shifts that depend on other bits recovers a **perfect** public position.

The second operation uses no information about the old solution, its names, the private system or the relabeling. The first result does not preclude directly guessing the answer, ignoring auxiliary positions, or inferring it by another method. We give both results since one quickly rules out a wrong interpretation of the other.

## Adding complementary tests to every old bit

Let $F$ have $m$ positions and precisely two solutions. Take the [contradictory four-literal system](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#expanding-cores-exist) $K$ on $n$ positions with $`16n`$ clauses and no binary polynomial-calculus refutation through degree $`2D+2`$, with $`D\ge3`$. A sufficiently small positive linear scale in $n$ works by the [reduction over any field](which-local-patterns-survive-the-contradictory-side-of-a-two-word-print.md#reduction-over-any-field). We use the ordinary rule multiplying equations of degree strictly below the cutoff by one variable. Exact squarefree simplification is free.

Repeat the following disjoint additional names $r$ times. Each copy has the same ordered $K$. Keep the old formula in full.

- Give the copy one activation bit $g$ and $n$ private bits $Y$. Pin $Y$ to zero if $g$ is zero. For each clause of $K$ compute the OR of the first two literals and that of the last two. When active, require the disjunction of these two outputs.
- For each old position $`X_j`$ give the copy two products
```math
 p_j=g X_j,\qquad u_j=g(1+X_j).
```
  When active require at least one and forbid both. Thus the products have further uses.
- Print standard gate clauses and pad each binary with both signs of another existing name. Use arbitrary signed permutations of the positions and arbitrary row order.

In every solution the copies are inactive. Each is then a fixed string independent of the old word. Each old word still has exactly one extension. Its exchange direction has zero entries on all the new positions. The numbers of positions and proper clauses **added per copy** are

```math
 B=1+33n+2m,\qquad 178n+12m.
```

## No certified translation by the true difference

Take any path of at most $q$ binary affine questions, including the chosen answers. Let $W$ be the binary polynomial-calculus space through degree $D$ from the full print and those affine equations, treating the latter as linear. Call the path open if $`1\notin W`$. Suppose

```math
 r\gt q R,\qquad
 R=\dim\mathrm{span}\left\{
    \text{coordinates of the active string plus the dormant string}
 \right\}.
```

Here the coordinates are functions on the unrestricted old and private cubes. The two strings are added bitwise. The active string evaluates the printed gates on arbitrary $X$ and $Y$ with $`g=1`$, whether or not the guarded clauses hold. This definition always gives
```math
 R\le\min\left(B,1+m+n+\binom n2\right).
```
Indeed all auxiliary coordinates are constants, old literals, private literals or quadratic functions of the private bits. The rank is invariant under sign changes of names, with the inputs transported accordingly.

**Claim.** On an open path the translation by the true direction cannot even take all original violation indicators into $W$. In particular it cannot stabilize any subspace of $W$ containing them. The argument applies to each path separately with its actual questions. It needs no restriction on how the questions or pivots were selected.

Suppose it does. Take one changed old bit $X$ and its product $`p=gX`$ in any copy. Unpadding after passage to $W$ is allowed by addition. Comparing original and translated failures for $`\neg p\lor X`$ and $`p\lor\neg g\lor\neg X`$ puts $p$ and $`g(1+p)`$ in $W$. Together with the original failure $`p(1+g)`$ their sum is $g$. Thus all guards are zero in the proof. Ordinary propagation derives the inactive constants on all other private names at the same cutoff. A unit consequence suffices to substitute its value in any one printed clause by addition of multiples of degree at most three.

On the old cube take the system through degree $D$ $U$ from $F$ and the path equations with the inactive constants inserted. We have $`1\notin U`$ since every old derivation from these equations is available in $W$. This step does not assume that the old equations have a common solution on this path.

Now form one column per copy. It gives the change in **all** the path questions if just that copy becomes active, as a tuple of functions on the same $X$ and $Y$. The rank is at most $`qR`$. A nonempty set of columns therefore sums to zero. Activate exactly those copies with the **same** private assignment $Y$, keeping the rest inactive. Every path equation still has its same old expression. This argument is about formal substitutions. The new strings need not satisfy $K$.

The substitution rules out the derivation of any chosen active $g$ as zero. Here are the degree details. Let $V$ be the degree $`2D+2`$ space on $K$. Denote the vector space of Boolean polynomials of degree at most $i$ in the indicated variables by $`P_i`$. Substitute in a proof line and map into

```math
 \big(P_D(X)/U\big)\otimes \big(P_{2D+2}(Y)/V\big).
```

Old and path equations vanish. Product and gate equations hold identically and every remaining activation test becomes zero or an original violation of $K$. The kernel condition is stable under each permitted proof multiplication. In detail, a line before multiplication has bidegree at most $`(D-1,2D-2)`$. Choose bases in each factor adapted to its respective kernel intersected with this smaller space, extending to bases adapted to the whole kernel. A tensor mapping to zero is a sum in which each term has at least one factor in the respective kernel, still inside the smaller spaces. Each printed variable substitutes to an affine function on $X$ or a polynomial of degree at most two on $Y$. Multiplying that factor preserves membership if it was in the kernel, by one or two legal multiplications and linear combinations. Membership in the other factor is unaffected. The image of one is nonzero since both quotients retain the constant. The chosen activation maps to one, a contradiction.

One can also allow multiplication at input degree $D$ when the simplified result still has degree at most $D$, using that same convention for $U$ and $W$. For a private multiplier, the two spare private degrees suffice. For an old multiplier, first expand in any basis of the private quotient. Each old coefficient lies in $U$, and each multiplied coefficient still has old degree at most $D$ by the degree bound after simplification. The enlarged old rule applies coefficient by coefficient.

For any fixed polynomial number of questions in the **old** length, these bounds cost polynomial enlargement. This remains a complete family for the [original chooser](two-public-words-with-a-local-correction-to-the-cut.md#the-operation-that-would-suffice) in the following sense. A uniform inverse-polynomial advantage on every such promised print suffices on arbitrary old two-word inputs. Choose $n$ of order the old length and choose enough copies by the displayed bound with $B$ in place of $R$. Use the [screened draw](a-short-test-can-fail-on-a-complete-family-for-the-parity-choice.md#how-small-an-error-is-needed) just once for the common $K$. Compute the fixed screening exponent after accounting for the new polynomial length and the promised advantage. The unscreened failure then has probability smaller than half a lower bound on the promised advantage. Retract the answer on the old cube by inserting the inactive constants, also on dummy words. This preserves the fixed support bound. All screened-out cases use fresh fair parity. There is no advice about the actual draw. No assertion of high degree on the small tests below is needed.

## An actual choice escaping that calculation

The useful change is to let a private product flip by its own guard. We still want the **returned** cut to read just one address. Conditional symmetries of subproblems are familiar, for example [Gent, McDonald, Miguel and Smith, page 2](https://sites.cs.st-andrews.ac.uk/people/ipg1/papers/CondSymm04.pdf#page=2). Grant that notion of symmetry completely. Here the program must find a common action from the numbered formula, without learning the conditions on the two true words.

The [chooser](../experiments/choosing_an_address_by_conditional_clause_symmetries.py) proceeds as follows.

1. Resolve opposite twins and remove subsumed triples. On each inclusion-maximal scope take the table of assignments satisfying **all** rows inside it, including shorter rows. Take all affine equations implied by each table and put their union into one linear system $A$. Skip a table if every assignment compatible with $A$ on that scope belongs to it. Feasibility at each of its at most eight local patterns is tested by elimination.
2. Try as control set $C$ the empty set, each equal-frequency class of positions in the recovered binary rows, and each one of those positions singly. For each choice consider shifts fixing $C$. The shift of any other position $i$ is
```math
 v_i(X)=a_i+\sum_{j\in C,\ j\sim i} b_{ij} X_j ,
```
where adjacency means co-occurrence in a maximal scope. The map $`X\mapsto X+v(X)`$ is its own inverse. Enforce the homogeneous parts of $A$ on the vector $v$ identically, by setting coefficients equal to zero.
3. In a retained table fix its local controls in all ways. On each nonempty slice enumerate the subgroup of translations of the other local bits preserving that slice. Require the restriction of $v$ to belong to this subgroup for all external control values. Use every annihilating parity of the small subgroup. Equating coefficients after inserting the local controls is sufficient and linear.
4. For one position at a time, test if its change can be the constant one. On success return that raw bit. On complete failure return fair parity. All steps are polynomial, with no search through the assignments to $C$.

Each computed action carries solutions to solutions because the equations cover both the retained tables and $A$. A constant one on a position moves every solution, so the returned address separates with certainty by the promise. No activation must be classified as feasible. In particular a wrong frequency guess never contributes a negative excess. This algorithm uses a stronger witness of separation than is necessary.

Take the [hidden tree inputs](finding-the-bit-that-exchanges-two-hidden-words.md#a-family-with-hidden-payload) with distinct payload scopes as in the control. The flip on all tags already works on the old maximal tables except for the asymmetric row, which $A$ implies. Indeed the two rows on each edge are interchanged and the auxiliary affine gates are unchanged. The old directions preserve all other affine hulls too. Let $C$ consist of the guards. Keep the old flips and toggle both products on a changed old bit by their guard. Fix everything else. On a product table, when inactive both gates stay zero, and when active the output changes with its input. On the extra paired tests an active pair is complemented together. All these local motions preserve the full tables. They also annihilate each local affine equation identically, since each value of the guard is locally attainable at such a table. Clauses confined to private gates remain unchanged. Under sign relabeling the change by a complemented guard simply includes a constant term.

In the control with $`m=23`$, the recovered binary frequency of a guard is $`n+2m`$ from the pins and product implications. Old bits have binary frequency $`2r`$, OR and product outputs two, and private inputs 65 from their occurrences and their pins. At $`n=8`$ the guards are exactly the frequency-54 class when $`r\ne27`$. The same argument works at growing sizes with these frequencies distinct from the guard frequency. It relies on the absence of additional binary incidences in the chosen old payloads. The upper guarantee does not extend to arbitrary payloads by that count alone.

## Verification

The [paired controls](../experiments/adding_many_private_products_to_a_public_exchange.py) first repair all eight single-gate failures by taking just the payload input of that gate as a control, identified by the linear search. One, two and seven new copies were then tested. The largest has 2,200 names and 12,013 clauses. There are 154 nonconstant coefficients. On the one- and two-copy controls we checked the failure of the constant-shift test directly.

In the [two-question test](../experiments/hiding_guard_changes_from_two_affine_questions.py) each copy has 311 positions. The switch functions have rank exactly 60 by their squarefree coefficients. In particular 120 copies can be addressed by two masks so that **no** synchronized nonempty subset preserves both masks as identities. Just give each mask a separate group of 60 copies, reading one different independent coordinate per copy. This checks the limit of this particular cancellation, not all possible fake assignments.

At 121 copies, 37,654 positions and 205,813 proper rows the chooser received only the signed shuffled input. It used 121 controls, 1,309 constant changes and 2,662 nonconstant coefficients. It exchanged both genuine words, with a known always-toggled position. For the separate cancellation test, a first dense question split the two true words. Two different second masks gave nonempty synchronized sets of sizes 62 and 57 on the respective branches. Two questions keeping both true words together gave 53. We checked 3,840 changes of one-copy strings and twelve full signed assignments after changing the chosen copies. They kept both answers and lost exactly the count of violated core clauses times the number of activated copies. These are **not** further satisfying assignments. The small core is contradictory by exhaustion, with at least two violations. It need not meet the large expansion or degree hypothesis.

```sh
python3 -B experiments/adding_many_private_products_to_a_public_exchange.py
python3 -B experiments/hiding_guard_changes_from_two_affine_questions.py
```

The rank, closure and runtime arguments are handwritten. This comparison gives neither a worst-case lower bound against an arbitrary bit proposer nor an all-input procedure for BIAS. The next issue is whether an exchange can always be found among proved affine actions when the extra positions can depend on several independent conditions.
