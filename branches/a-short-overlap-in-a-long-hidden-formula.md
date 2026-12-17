# A short overlap in a long hidden formula

**A smaller cost in [BIAS](../OBLIGATIONS.md#claims).** In the [mixed-clause search](where-a-mixed-clause-can-change-the-hidden-address.md) we can drop the size bound on connected hidden components for the following family. Require the same minimum signed rank on the actual old word and the same visible program. Let $F$ be the wholly hidden clauses. Suppose that after excepting some rows of **unsigned rank** at most $b$, the rest have maximum occurrence $D$ and satisfy the following condition for a positive integer $h$. Every nonempty selection of $r$ remaining rows has unsigned binary sum of weight at least

```math
                              \max(3,r/h).                              \qquad (1)
```

Here $h$ is an expansion parameter, independent of the allowance for correction taps. For cut width $w$ and input length $L$, the generating-side search takes

```math
                   2^{O_{D,h}(w+b)}\mathrm{poly}(L).                     \qquad (2)
```

It needs neither the exceptions nor a certificate of (1). The algorithm measures its cost at each cut. A bounded-degree forest in the clause-variable incidence graph of $F$ qualifies with $`h=1`$ and $`b=0`$. In fact in a forest with $r$ selected triples and $c$ nonempty components they meet $`2r+c`$ names and at least $`r+2c`$ names occur just once, by counting incidences.

One connected input below has 383 hidden names. At the same cut the earlier test marked all 383 and this one marks just three. No construction producing (2) at polynomial cost from arbitrary unique old clauses is known here.

## Mark individual names

Use the [temporary coordinates](where-a-mixed-clause-can-change-the-hidden-address.md#temporary-coordinates) at each cut. Recall that a mixed row on a hidden literal $x$ supplies a unit $y$ on the left and the sum of that same unit and the literal on the right. There is one fresh coordinate per such row. The left can also supply its unit optionally when its visible part hits, which at truth is done just at double hits.

Write $A$ and $E$ for the full unsigned spans of the two sides, both containing the unsigned row span $C$ of $F$. Write $`W=(A\cap E)/C`$, of dimension at most $w$. Use the following publicly computable set $T$.

* Include every unsigned vector supported on at most **two old names and three temporary names** whose class lies in $W$.
* Include every such preimage, even of zero. Mark the union of their supports. The old part of the union is $Z$. At most $`3w`$ temporary names are marked, by choosing representatives of a basis for the image of $T$. Core rows never change a temporary coordinate.

This is polynomial by direct enumeration. Equivalently, at small width, enumerate $W$ and look up all old singletons and pairs by their remainders modulo $C$, including the empty set in the lookup.

Group prefixes by the same tracked hits as before using these marks. Pin only $Z$ at the cut. On ordinary rows drop those hit by a true pin and erase the false pinned occurrences. This includes core rows. Write $`C'`$ for the new unsigned core span and $`\lambda=\dim C-\dim C'`$. On tracked mixed rows use the stored prefix hit and move the remaining condition to the right. On other mixed rows drop the pair at a true hidden pin, or use opposite temporary signs at a false hidden pin, exactly as in the [residual calculation](where-a-mixed-clause-can-change-the-hidden-address.md#the-residual-calculation).

## Why a broken core still works

The earlier proof used that the projection $p$ erasing pinned and removed coordinates maps $C$ onto $`C'`$. Here only $`C'\subseteq p(C)`$ is guaranteed. We need the following more local property at the true choices.

For every **surviving** generator, take the opposite part of its expansion in the modified critical basis before projection. Its unsigned projection belongs to $`C'`$.

To see this, recall that each old name has a pivot row on which just its own literal hits. If it has an active mixed unit, use one such unit as its pivot, implemented by its two vectors, with the right vector as the modified pivot and the left unit as a separate pivot. The old signed expansion of any active clause sums the pivots of its true indices. These facts and the [side assignments](where-a-mixed-clause-can-change-the-hidden-address.md#marking-a-public-set) put each opposite part in $`A\cap E`$. We now keep track of which core rows are used to shorten that part.

1. For an ordinary surviving row, the old contribution is a partial sum of the pivots at its true indices. The modification adds at most three temporary units in taking that part. Outside the core there are at most two true indices. The old contribution is zero, a single pivot or the whole row. In the core, replace a partial sum on two or three indices by its complement using **that very core row**, leaving at most one pivot.
2. If the one pivot left is a core row, subtract it too. Its old index is true on the surviving generator and therefore unpinned. That pivot has no other true index. Hence it survives as well.
3. This leaves at most two old coordinates and at most three temporary ones. For a surviving split vector the opposite part already has this size. In particular a second active mixed unit at the same old name uses the designated right pivot and at most two temporary units. For a tracked active unit use its right generator before removing the temporary coordinate.

All core subtractions used surviving rows. The short remainder is in $T$ so is killed by $p$. This proves the local property. The [transport of parts](where-a-mixed-clause-can-change-the-hidden-address.md#the-residual-calculation) only used agreement on surviving generators. In particular no removed sole split pivot is used by another generator. The projected basis on the remaining indices works exactly as before. Applying [`PrivateMixedCoordinate.descend`](../lean/PrivateMixedCoordinate.lean) shows that the residual unsigned intersection at truth is precisely $`C'`$.

After quotienting by $`C'`$ the **available** residual intersection has dimension at most $`w+|Z|+\lambda`$, provided the residual sum is full. Indeed if $d$ temporary coordinates are removed, the ambient dimension before quotient drops by $`|Z|+d`$. The left available rank drops by at least $d$ because it had those units. Neither side gains rank. Subtract $`\dim C'`$ instead of $`\dim C`$ in the intersection count. This proves the bound even when core clauses are deleted.

Keep the same [exterior representatives and verification](where-a-mixed-clause-can-change-the-hidden-address.md#compressing-and-verifying). The clock uses the maximum of $`w+|Z|+\lambda`$ over cuts and pin guesses, times a constant in the exponent. For polynomial truncation check width and $`|Z|`$ before expanding the guesses, and check the actual remaining intersection before constructing exterior vectors. On the covered unique sources the verified old word gives address equality score with signed difference $`1-2^{-t}`$ at $t$ measured bits. A failed computation scores zero. No NO input can supply a verified answer.

## How many preimages can occur?

Choose at most $w$ members of $T$ forming a basis after projection to the image, and a basis from the exceptional rows. Let $S$ contain just their old supports. Then $`s=|S|\le 2w+3b`$. Every $`v\in T`$ can be added to some combination of the first basis to give an element of $C$. After subtracting a combination of exceptional basis rows, this is the sum of a set $`P_v`$ of remaining core rows. Its odd support is contained in $S$ and the at most two old names of $v$. Fix one such representation per vector. These are mathematical choices only.

Greedily collect sets $`P_v`$ that contribute at least $`8h`$ previously unseen rows. Let $a$ sets be collected and $M$ be their union size. Take their binary sum with independent fair coefficients. Each row of the union occurs with probability one half, since it belongs to at least one of the selected sets. Every sum has odd support of size at most $`s+2a`$ in the old names. By (1) even the largest resulting row set has at most $`h(s+2a)`$ members. Thus

```math
                 8ha\le M\le 2h(s+2a),\qquad M\le 4hs.                  \qquad (3)
```

This charges the union, including shared long derivations, regardless of dependencies among their coefficient vectors.

Start from $S$ and the names on these $M$ rows. For an arbitrary $`P_v`$, remove all collected rows from it. Fewer than $`8h`$ remain by maximality. Every connected component of the remaining rows meets the starting set. Otherwise its odd support could use only the at most two old names of $v$, since no other part of the representation uses any name there. This contradicts the first term of (1). Every old name of $v$ outside $S$ is used in its representation, by inspecting that coordinate. It follows that all of $Z$ is within $`8h`$ steps of the starting set in the graph joining names of a remaining core row. Here the graph uses the nonexceptional core, of maximum degree at most $`2D`$. In particular

```math
        |Z|\le (1+12h)s(1+2D)^{8h},\qquad
        \lambda\le b+D|Z|.                                           \qquad (4)
```

For the rank loss, every nonexceptional row missing $Z$ survives unchanged. At most $`D|Z|`$ of those rows meet it. The exceptional rank covers the rest. This proves (2). The same argument works with the [submodular tree approximation](how-two-hidden-literals-shorten-the-address-search.md#acquiring-the-cuts) on independent explicit blocks. Its width change is by a constant factor and (4) holds at every cut.

The minimum weight term in (1) matters. In the [four-step jump construction](how-many-signs-can-one-hidden-direction-carry.md#one-direction-per-crossing-color), all $`q_{4j}`$ have the same projection. Their pair sums are zero in the quotient and can involve arbitrarily many names at width one. This defeats the present bound even when each name has only two core occurrences. It does not preclude a different search.

## A connected trial

Start with the [three disjunctions](where-a-mixed-clause-can-change-the-hidden-address.md#long-dependencies-on-the-signed-input) on chains of $l$ steps each, with $`l\ge 4`$. Put one extra right copy of the left unit requiring the first input, padded by false visible literals. Connect each output to the following input, even between chains, with a new wholly hidden clause containing those two names and a fresh private one. Give the two old occurrences signs that are false at the prescribed unique control word. This choice is made by the test generator alone. Each new name is then forced, and adding the rows preserves the minimum signed rank by its independent new coordinates. The core incidence graph is now one tree, with $`12l-1`$ names, and every name has degree at most two there.

At the cut the new rows have private pivots and do not identify old coordinates. The right copy gives one new direction with no temporary coordinates. The other three directions use all $l$ temporary coordinates of their respective chains. Only the first-input class and zero can occur in the short test. A representation of the first-input class on at most two original names differs from the input unit by a core sum of weight at most three. The forest bound allows just one row if nonzero. The first input meets only its own triple, so exactly those three names are marked. The connector out of that triple can survive shortened. A proof that only allows intact components would miss this case.

[The trials](../experiments/a_short_overlap_in_a_long_hidden_formula.py) and [the option `fine=True`](../experiments/splitting_a_mixed_clause_at_the_actual_address.py) are at `222e84464`. The solver uses the old clauses and arity and obtains the two blocks from repeated supports, with no generation data for the search.

* All 16,384 sums in a 14-row path gave the predicted weight by runs. On 300 choices of short reference sets, 3,000 sampled collections of their derived relations gave the exact half-union identity. The largest observed marked set had 16 names.
* The same 2,100 enumeration controls as for the whole components passed, including recovery of all 11 covered unique cases. On the connected chains of lengths 4 and 32, the earlier pin counts 47 and 383 became three at width four, with one core row lost and one shortened.
* Both length-ten inputs had 125 names and 135 old clauses. Forecasts 23 and 25 each gave success one on the genuine pair and $`9/16`$ over the uniform 32 replacements in the reduced loop test. Both endpoints passed all 5,790,054 shuffled signed ternaries on 1,404,828 names per trial.

The clean signed archive reproduced the Python output. [Lean](../lean/AUnionOfCoreRelations.lean) verifies the involution in `half`, the union charge in `charge` and the numerical implication in `greedy`. Lean 4.19.0, Mathlib `c44e0c8ee` and `-t 0` reported only `propext`, `Classical.choice` and `Quot.sound`. The short representations, graph argument and search correctness are mathematical arguments.
