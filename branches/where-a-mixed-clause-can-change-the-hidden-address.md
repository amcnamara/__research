# Where a mixed clause can change the hidden address

**A signed search on the genuine source.** Keep the [minimum remaining signed rank](how-two-hidden-literals-shorten-the-address-search.md#the-two-ranks) and public block program. Join hidden names when they occur together in a wholly hidden clause. With component size at most $B$ and cut width $w$, the search takes

```math
                 2^{O(Bw)}\mathrm{poly}(L)                             \qquad (1)
```

bit operations, including the program in $L$. Isolated names count as singletons. We can replace $`Bw`$ in (1) by $`w+z`$, where $z$ counts just the hidden names marked at the worst cut below. There is no bound required on the number of mixed clauses individually omissible at full rank. The earlier argument bounding this number with no hidden core fails already at $`B=3`$.

This gives the generating side of [BIAS](../OBLIGATIONS.md#claims) the true address on the stated unique inputs at polynomial cost when the exponent is logarithmic. There is no general choice of the program, hidden set and ranks here. A [linear hidden core of unbounded component size](how-many-signs-can-one-hidden-direction-carry.md) can carry a large alphabet across even one direction.

## Temporary coordinates

Work over the binary field, always using the full list outside the visible program. The hidden names form $U$, with $`u=|U|`$. For each row keep only the hidden literals, as a signed vector in the literal coordinates. Adding opposite coordinates gives the unsigned vector. Once the program sets the visible bits, only rows missed by visible literals are active.

We use the following [facts about the two ranks](which-hidden-clauses-survive-the-visible-choices.md#the-remaining-rank).

1. On a unique word, at minimum signed rank $u$, both active ranks equal $u$. Pick for every hidden name $i$ a critical row $`p_i`$ with just its literal true. Such rows exist by flipping one bit. Every active signed row is the sum of the $`p_i`$ indexed by its true literals because restriction of this basis to the true columns is the identity. This argument survives pinning any subset of the hidden bits at their actual values. Delete the rows hit by pins. Every unpinned critical row survives, and every surviving row still has its expansion on the remaining indices.
2. Conversely, equality of the two ranks and absence of empty active rows suffice for existence, even with deficient unsigned rank. Take a basis of the unsigned columns and expand a full-rank minor in choices of signed literals. A nonzero term spans all signed columns and therefore hits every active row. The other names can be filled arbitrarily.

At a program cut separate the wholly hidden rows $F$, the left-only rows $I$, the right-only rows $J$, and the mixed rows meeting both visible sides. There are $e$ wholly visible mixed rows and $m$ other mixed rows. Each of the latter has a **single** hidden literal $`x_j`$. Introduce a new name $`y_j`$ for it in this calculation only. Write $`[x]`$ for a signed literal unit. Use

```math
          a_j=[y_j]\quad\text{on the left},\qquad
          b_j=[y_j]+[x_j]\quad\text{on the right}.                    \qquad (2)
```

The signs at $`y_j`$ agree. These are linear vectors, never additional clauses imposed on a witness. Each side supplies its vector when its visible part misses. A left hit permits the left side to supply its vector optionally. At the true choices use this option just for a double hit. Thus each new name has at least one vector and has both exactly when the original mixed clause was active. When both occur their sum gives the original unit. A vector alone supplies an independent extra dimension in both matrices.

Let $A$ be the available unsigned span of $`F,I`$ and all $`a_j`$, and $D$ the analogous span of $`F,J`$ and all $`b_j`$. Write $C$ for the unsigned span of $F$. Require full unsigned rank on the list. This gives $`\dim(A+D)=u+m`$. By the [cut dimension formula](how-two-hidden-literals-shorten-the-address-search.md),

```math
  w_0=e+m-u+r(F\cup I)+r(F\cup J)-r(F)
      =e+\dim((A\cap D)/C),                                         \qquad (3)
```

where $r$ counts unsigned rank. The first expression counts all visible incidences in the usual quotient of row units by the original unsigned columns. For the second, each side separately adds $m$ free coordinates. At most $`w_0`$ mixed rows are hit at truth since even giving the two sides all of $`I,J`$ leaves at least $`u-r(F\cup I\cup J)`$ active mixed rows necessary. In particular no prefix hitting more than $`w_0`$ mixed rows is needed. The optional choices in (2) take at most $`2^{w_0}`$ trials per prefix.

## Marking a public set

Modulo $C$ the unsigned space is a direct sum over the hidden components, with one additional singleton per temporary name. In $`(A\cap D)/C`$ mark every component used by any vector on at most five components. At most $`5(w_0-e)`$ components are marked. A basis chosen from the short vectors covers all their supports. This computation can enumerate all vectors of the overlap. No assumption is made that individual name units remain nonzero modulo $C$.

Guess the values of all old hidden names in marked components. Call this set $Z$. Also group the prefixes by their hits on the $e$ wholly visible mixed rows and on mixed rows with a marked temporary name. These are at most $`5w_0`$ bits of extra information.

Here is why this marking works. Begin with the actual split rows from (2) **before** any pins. Use this modification of the critical basis.

* For each old name with an active mixed unit, select one such unit as its old critical row. In the modified basis use the right vector $`b_j`$ at that unit in its place. Keep every other old critical row, giving a core pivot to either side and each other pivot to its own side.
* When both vectors occur give $`a_j`$ to the left as the pivot of $`y_j`$. Otherwise take the sole vector as that pivot on its side.

The modified rows are bases in both the signed and unsigned spaces. Indeed the old mixed pivots are obtained by adding back their temporary units, and the extra pivots are independent over the old space. For a left row its right part in this basis lies in the two active spans, by subtracting its left part. The symmetric assertion holds for right rows. Core rows occur on both sides.

Each such opposite part has unsigned image on at most five components modulo $C$.

* On an ordinary row, take the original critical expansion and replace every selected mixed pivot by its two vectors. Separating the sides gives an old partial sum with at most one extra temporary coordinate per true index. An ordinary row outside $F$ uses at most two true indices. The old part is zero, a single old pivot, or the whole row. A pivot from $F$ is zero modulo $C$, and any other pivot uses at most two names.
* On a core row there can be three true indices. Replace any old part of two or three indices by its complement modulo $C$. This leaves at most two old names and three temporary ones.
* A sole vector in (2) is its own pivot. In a double contribution $`a_j`$ is a pivot. The vector $`b_j`$ is either a pivot or the sum of the designated right pivot at that same old name and two left units. Both parts satisfy the bound.

Thus every opposite part projects into the remaining core span when we erase the marked components. It may have many coordinates before projection.

## The residual calculation

Apply the pins to ordinary rows, deleting hits and erasing false occurrences. A surviving row with no hidden literal requires its visible part to hit. The following conventions describe a left test against the same outside choices. For a mixed clause already hit by a true old pin, drop both vectors.

* On the tracked mixed rows discard the clause if the stored prefix hit it. Otherwise give the original residual clause to the right, to be tested when the suffix is specified. This includes all wholly visible mixed clauses.
* On the remaining split rows retain (2) and the optional choice. If the pin at $`x_j`$ was false for that literal, replace $`b_j`$ by $`[-y_j]`$. Now taking both vectors would violate injectivity of the projection to unsigned coordinates. Their unsigned images are the same.

These tests are local to a cut. Neither pins nor optional choices are passed to the next cut.

On the true choices let $p$ be unsigned projection off all pinned old coordinates and all temporary coordinates removed at this step. Let $`C'`$ be the span of the surviving unsigned core. We have $`p(C)=C'`$, because whole components were pinned. The active residual spans together have full unsigned rank and agree in signed and unsigned rank. Indeed the original pinned instance has this property by fact 1. A retained double pair adds one free pivot and reconstructs the active unit. A sole vector adds one free pivot. Tracking an actual mixed hit drops its condition, and tracking a miss restores the unit on the right.

**The two residual unsigned spans meet exactly on** $`C'`$. To verify this, keep the projections of the modified basis rows for each surviving index, with the same side assignments. For an old unpinned critical mixed index whose selected marker was removed, its right vector becomes exactly its unit. For any other old unpinned index its ordinary critical row survives. Surviving temporary pivots still carry their own coordinate. These projected pivots form the corresponding residual basis.

For each surviving generator, its opposite part is the projection of the old opposite part. In detail, an unhit ordinary row used no pinned true index, and a removed pure temporary unit projects to zero. A removed sole vector with a nonzero old part was used only by itself and that row is dropped. A retained split row gets exactly the projected expansion, even for a changed sign on a sole vector. A tracked active mixed unit is the projection of the right vector. These cases establish the assertion for every generator on both sides. They avoid the stronger assumption that the basis projections commute on every discarded row.

The opposite parts therefore belong to $`C'`$ by the marking argument. For any vector in both spans take its right part using a left expression, and its left part using a right expression. Both are in $`C'`$, hence so is their sum. The reverse inclusion follows from retaining the core on both sides.

## Compressing and verifying

Use residual **available** unsigned spans on each side, with $`C'`$ quotiented out. Denote them by $`A',D'`$. They include every remaining vector available there, independently of local hits except those already specified. Require full sum. Writing $d$ for the number of removed temporary names, we have

```math
 \begin{aligned}
  \dim A'&\le\dim(A/C)-d,\qquad \dim D'\le\dim(D/C),\\[0pt]
  \dim(A'\cap D')&\le w_0+|Z|.
 \end{aligned}
```

Indeed the available sides are contained in the projections of the old sides. The left loses at least $d$ independent units modulo the core. The ambient dimension after quotient falls by at most $`|Z|+d`$.

For each extended prefix and trial, require no unhit empty row on the left or core and injectivity of the signed to unsigned map on their joint active span. Write $S$ for its unsigned image modulo $`C'`$. Require $`S+D'`$ full. For each fixed program state, pins, tracked hits and dimension of $S$, retain a basis of the [exterior vectors](a-rank-test-on-the-columns-left-by-an-old-clause-reader.md#what-crosses-a-cut) of $`S\cap D'`$ in $`A'\cap D'`$, keeping actual prefixes. The degree of the exterior vectors is fixed by $`\dim S`$ and the full sum requirement. Pool the retained prefixes.

Indeed take the true suffix with its active right space $T$ modulo $`C'`$. The true prefix passed all tests. We have $`S+T`$ full and direct. Equivalently for fullness, $`(S\cap D')+T=D'`$. A determinant against fixed completing vectors from $T$ is a linear functional on the exterior vectors. Some retained prefix thus still gives fullness. Directness follows by dimensions. The right active side is unchanged. Its signed projection and that of the new left side are injective. Since their unsigned intersection before quotient is exactly $`C'`$ and both contain the signed residual core, the combined projection is injective.

Now remove the temporary names. Every active ordinary row was included, and for every active mixed row requiring an unpinned literal, either the row was tracked or both vectors occurred, giving that unit. No active empty row is possible. In particular, at a false pin both opposite signs of one temporary coordinate would contradict combined injectivity. Extra pairs from optional choices can only add restrictions. The surviving active rows of the original pinned system therefore have equal ranks by restriction to a subspace and extend by fact 2. The same program suffix still works. By uniqueness the stored prefix must be the true one.

Beginning at the empty prefix this proves survival by induction. At the end use the **original** active list, check both ranks $u$ and no empty rows, read the single marked determinants and verify the old formula in full. Per state at each cut the exterior space, the number of groups and the trial factors all fit $`2^{O(w+z)}\mathrm{poly}(L)`$, proving (1). The same argument works on a supplied tree of independent blocks by combining retained pairs, or one can use [the width approximation](how-two-hidden-literals-shorten-the-address-search.md#acquiring-the-cuts) with the coarser $`Bw`$ bound. The cut function is still the symmetric submodular intersection dimension of projected row units.

For a uniform polynomial caller require public program acquisition within budget and cap $`w+z`$ by a fixed multiple of $`\log L`$ before exponential work. For marking, first test $w$ alone. A failed or over-budget trial returns zero. Equality with the computed actual address against a proposal has mean difference $`1-2^{-t}`$ for $t$ measured bits on covered unique sources. A NO acceptance remains impossible by verification. This procedure uses the actual generation data after recovery, as in the [signed comparison](recovering-the-old-word-from-shifted-address-pairs.md).

## Long dependencies on the signed input

Use two visible triples with one free bit each, $p$ and $q$, and all four other bits false. Enforce each of the following disjunctions by a separate chain.

```math
              p\lor q,\qquad \neg p\lor q,\qquad p\lor\neg q.
```

For a chain with $s$ steps use disjoint hidden triples $`(u_i,v_i,x_i)`$ with clauses $`(\neg u_i,v_i,\neg x_i)`$. On the left, pad with distinct false visible bits to require $`u_1`$, all $`v_i\Rightarrow u_{i+1}`$ and $`\neg v_s`$. The mixed rows require each $`x_i`$ with two false visible literals except at one designated index where the disjuncts take their place. If both disjuncts fail, every step propagates and the endpoints contradict. If they succeed, the designated step is the sole possible break. Its input is true, its output and $x$ bit false, and everything before and after is forced. The three disjunctions have the unique answer $`p=q=1`$. They exercise a double hit and both kinds of single hit.

In each chain the unsigned rows have only the dependency summing all of them. Indeed each name occurs twice and its two rows are connected through the path and the pendant mixed rows. Dropping **any** mixed row preserves full rank. At truth exactly one is dropped and both ranks are minimal. The width is one per chain. In the split overlap the nonzero class on a chain is represented by the sum of all the right vectors. Each of its $s$ markers and $s$ core components contributes. Thus for $`s\ge 3`$ no nonzero vector marks anything. The double hit needs the optional left unit for full split rank.

[The executable](../experiments/splitting_a_mixed_clause_at_the_actual_address.py) at `f3d2904d6` takes only old arity and proper ternaries for search. It uses repeated supports as the visible blocks, ordered by least name.

* For $`s=3,4,17,32`$ the width stayed three. Up to 96 mixed rows were individually omissible. Each run tried ten extensions including four with an optional unit. A width cap of two declined. In a separate case a five-name core kills the unsigned unit at site 7 while its signed lift involves 8 and 9. The reader pinned only site 12 and found the unique word.
* In 2,100 enumeration trials on 9 to 11 names, 1,509 inputs had many words, 417 had none and 174 had one. Of the unique inputs 11 met the signed rank hypothesis. The reader succeeded on exactly those 11 among unique inputs, ten exercising both pins and tracking.
* Two shuffled and signed 105-name instances used 114 old clauses each. Both verified old words gave forecasts 12 and 31 respectively. On each [reduced print](../experiments/choosing_several_right_sides_at_the_genuine_address.py) both genuine words passed 5,790,113 clauses on 1,404,828 names. The loop parity conditioned to separate the predicted difference gave one on truth and $`9/16`$ across the 32 replacements.

The clean signed archive reproduced the Python output. [Lean](../lean/PrivateMixedCoordinate.lean) checks the marking count in `budget`, the projection argument on surviving generators in `descend` and injectivity on the combined space in `glue`. Lean 4.19.0 with Mathlib `c44e0c8ee` and `-t 0` used only `propext`, `Classical.choice` and `Quot.sound`. The choice of generators, algorithm and receiving comparison are mathematical arguments.
