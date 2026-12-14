# How many affine folds before the prescribed flag can change?

On the [active clique reduction](one-prescribed-translation-on-a-nested-active-slice.md) the least number of preliminary folds is **exactly the least number of failed checks on a local occurrence assignment**. The algorithm may choose arbitrary affine guards and translations at every step. The last move need only change the original flag on some current solution. This weaker requirement gives the same minimum as insisting that it clear all remaining active solutions.

The result prices one requested change. Finding an ordinary solution remains easy on these examples, and finding any legal first move is a different problem. We grant the positive one-in-three source and the reduction of `540a3cab5` and `b97429f03`. [The independent checker](../experiments/checking_all_first_folds_of_the_active_clique_on_actual_words.py) at `b597076cb` uses actual primary solutions of both signed prints.

## The check cost

Take $`t\ge2`$ positive triples with different names within a triple. Give each occurrence its own bit. Write $X$ for the product of the $t$ choices of an empty set or a singleton among three occurrences. On $X$ take $b$ affine checks $`L_j(x)=0`$ over $`\mathbb F_2`$, one odd sum in each triple and equality between consecutive copies of each source name. Define

```math
 M=\min_{x\in X}\#\{j:L_j(x)\ne0\}.
```

Choosing all empty or choosing a singleton in every triple shows $`M\le\min(t,b-t)`$. Write $`C=\{0,e_1,\ldots,e_b\}`$ for the check simplex. In coordinates $`(z,x,c)`$ the full solution set consists of

```math
 \begin{aligned}
 z=1 &: \quad x=0,\quad c\in C,\\[0pt]
 z=0 &: \quad x\in X,\quad c=0\text{ or }c=e_j\text{ with }L_j(x)=0.
 \end{aligned}
```

In particular the inactive points affinely span $`z=0`$. Zero checks selected give all $x$ directions, and each check is feasible somewhere. The active slice spans its supplied flat. Invertible affine changes of the input preserve these statements.

A fold on the current affine hull takes $y$ to $`y+g(y)v`$ for an affine bit $g$ whose linear part is one on $v$. It must carry all selected solutions to solutions. The new set is exactly the old solutions with $`g=0`$. Its affine hull is the corresponding hyperplane in the old hull since affine maps commute with affine span. We may express successive translations in the original vector space even when the algorithm changes coordinates between folds.

Choose a minimizer and clear the $M$ failed checks by the individual folds that set their $`c_j`$ to zero. The translation $`(1,x,0)`$ guarded by $z$ now works. To prove optimality, suppose instead that a move changes $z$ after $`k\lt M`$ earlier folds which preserve $z$.

**A changing move cannot select any inactive word this early.** Pull its guard back through the preceding affine maps. If it is ever one on $`z=0,c=0,x\in X`$, it selects at least $`4^{t-1}`$ different occurrence words there. For a nonconstant restriction, vary a triple with nonzero coefficient and fix all other triples arbitrarily. If the guard vanishes on this entire set but selects an inactive word, it selects the whole feasible cell of at least one check unit. The cell has size $`3\cdot4^{t-1}`$ for a triple check or $`10\cdot4^{t-2}`$ for a copy check. The latter allows nine choices with both bits zero and one with both bits one.

All selected inactive words must end with $`x=0`$. The current translation is fixed, and differences accumulated before it lie in the span of $k$ translation vectors. Hence at most $`2^k`$ different original occurrence words can reach zero this way. This contradicts $`2^k\lt4^{t-1}`$. The pullback guard vanishes on the entire inactive hyperplane by affine span. Since some solution changes, the guard pulls back to $z$.

**Each preliminary fold drops at most one active point.** In $C$ each nonzero difference specifies a unique unordered pair. If two selected points used the same translation into $C$, they would have to exchange with one another, whereas both images must be unselected. This holds for any subset of $C$, including one missing its zero. Moreover, until $z$ changes, the active set remains a subset of the original active set.

Thus at least $`b+1-k\ge t+2`$ active points remain. The changing move has to translate all of them into the inactive set. A nonzero displacement in $c$ could map at most two points of $C$ back into $C$ by the same pair uniqueness. With zero displacement all surviving units enforce their own checks at the **same** translated $x$. At most $k$ units were lost even if the zero anchor was among the losses. Hence $`M\le k`$, a contradiction.

For this construction the minimum is therefore independent of the choice of normal allowed at the changing move. In particular, any fixed allowance of preliminary folds still leaves a hard decision. For allowance $K$, use $`K+1`$ disjoint copies of a source before forming one clique and one flag. Costs add because the occurrence and check sets separate. A positive source gives zero and a negative one costs more than $K$. The same construction with polynomially many copies produces growing costs.

## Which moves can be first?

Let $`r_i`$ count occurrences in triple $i$ whose name occurs nowhere else. Let $S$ count solutions of the original one-in-three instance on occurring names. The exact number of initial affine folds, counting guard and translation together, is

```math
 b + S + \sum_i r_i^2 .
```

The first term clears individual checks. The second clears $z$. The last can replace an empty choice or a different private occurrence by a specified private occurrence in the same triple.

To see completeness, the inactive counting argument already applies with no previous moves, regardless of $M$. Any move changing $z$ has guard $z$. At least three active points force zero check displacement. The occurrence shift must then satisfy every check, giving exactly $S$ options.

For moves preserving $z$, first suppose the occurrence displacement is nonzero. All active points must be unselected, so the guard has form $`\gamma(1+z)+\ell(x)`$ with $`\ell`$ linear. In a changed triple at most two of its four choices can remain legal after translation, again by distinct pair differences. At a forbidden choice the guard vanishes for every setting of the other triples with $`z=c=0`$. Thus it uses no other occurrence block. Two changed triples would make it constant on the inactive slice and necessarily zero there. Exactly one triple changes. Its two possible endpoints are exchanged by the displacement. Precisely one is selected by the guard.

Some other triple can be set nonempty. The selected word then exists with both zero check and the unit of that other triple. The only possible nonzero check displacement would be this unit. Setting the other triple empty instead excludes it because the translated word from zero check would fail its new check. So check displacement is zero. A singleton cannot become empty, since its triple check can be selected. Every toggled occurrence must be private. Otherwise its copy in another triple can be set equal to its old value and the corresponding check selected, which the move would violate. Conversely these moves work. From empty use the guard $`1+z+\sum x_i`$ summed on the changed triple. From a private singleton use its occurrence bit. Each private destination has $`r_i`$ possible sources.

Finally suppose only $c$ changes. On the active simplex a nonconstant guard must select exactly one point. Distinct checks have incomparable feasible cells in $X$. Indeed each cell spans its defining hyperplane, by the three singleton choices in one triple or the free other bits and the simultaneous pair in two triples. These hyperplanes are distinct.

* A swap displacement $`e_j+e_k`$ oriented from unit $j$ selects no inactive zero-check word. The guard must be $`c_j`$, which would require cell $j$ to be contained in cell $k$.
* Displacement $`e_j`$ from the active zero makes the guard have coefficient one on every check bit. At an inactive feasible unit $`k\ne j`$ it must vanish to avoid a doubleton. The corresponding zero-check word would then be selected, requiring cell $k$ to be contained in cell $j$.
* For displacement $`e_j`$ from the active unit $j$, the guard has check part $`c_j`$. At inactive zero check it must vanish throughout every other check's feasible cell. Two such cells span the whole occurrence space together. If $`b=2`$ the two checks are disjoint triples. The only possible nonzero affine restriction would be the other check itself, selecting the empty word where check $j$ fails. Thus the sole guard is $`c_j`$.

## Static degree along an optimal path

There is no extra degree charge at any prefix of the exhibited check deletions, at the subsequent flag deletion, or while clearing all remaining checks and then occurrences. Here is an independent triangular basis count for the static assertion of `b97429f03`.

Work with squarefree Boolean monomials and order by degree then lexicographically, putting every occurrence ahead of $z$. Remove products forbidden by the triple and check cliques or by the pins $`zx_i`$. The other rows are $`c_j(L_j(x)+zL_j(0))`$. For a triple check use its largest occurrence as pivot, multiplied by $`c_j`$. For an agreement $`u+v`$ with $`u\gt v`$ use pivot $`c_j u`$. Also remove $`c_j v a`$ and $`c_j v b'`$ where $`a,b'`$ are the two triple mates of $u$. Each cubic is the agreement row times the mate plus a multiple of the forbidden product of $u$ with that mate.

Every removal is a static combination whose multiplier degree plus row degree stays within the removed degree. For a divisible monomial multiply the relation by the remaining squarefree factor. Repeated variables lower degree and the other terms of unchanged degree decrease lexicographically. The survivors without a check are the $`4^t`$ occurrence choices and $z$. For each remaining check unit they are $`zc_j`$ and one monomial per inactive cell choice. A triple pivot leaves three local choices. An agreement leaves the nine choices using neither distinguished occurrence plus the single monomial choice using $v$ alone. These counts equal the number of actual points. Evaluation of arbitrary polynomials onto functions on the points is surjective, so the spanning survivors are independent. A vanishing polynomial therefore reduces to zero with no extra degree.

Omit the $z$ terms after the flag is cleared and omit removed checks at every stage. Only forbidden products remain for the occurrence deletions. Affine changes preserve the degree bounds. Linear output mixing allows one to reconstruct each used quadratic row by a linear combination, also after restriction. The argument concerns primary equations and their restricted spaces. It makes no degree assertion about auxiliary clauses of a SAT printer.

## Direct tests on both signed prints

The checker uses the original printer and receiver at seed 37. It evaluates the received quadratic rows on all primary words, first in parallel and then individually on surviving candidates. For active words $U$ and inactive words $V$ it intersects $`u+V`$ over every $`u\in U`$. Only the prescribed guard is needed to split the actual sets. No quotient, polar reduction, supplied active hull or per-atom consistency shortcut is used. In the separate search for all first moves, a guard must select some point of an affine basis. For each possible translation from such a point to any solution, force the guard to vanish on every point lacking a translated mate and require its linear part to be one on the direction. Solving these linear equations counts all guards. The planted coordinates are used to score the claimed list and check specific deletions.

| Clauses per sign | Active | Inactive | Prescribed | Reversed | All first moves | Original words checked per sign |
|---:|---:|---:|---:|---:|---:|---:|
| 3,036 | 5 | 60 | 3 | 0 | 9 | 17 |
| 62,411 | 13 | 2,304 | 0 | 0 | 12 | 146 |

The active ranks were 4 and 12 with full parent ranks 11 and 25. Degrees two and three gave evaluation and static row ranks $`(45,22),(65,167)`$ and $`(224,102),(856,1770)`$ respectively. Both signs gave the same numbers. Twenty smaller orders gave 262 legal first moves in total.

On the negative source **every** one of the twelve check deletions leaves exactly one prescribed translation. Each of the twelve surviving active images for each deletion was expanded and scored on every received clause. The source has no common shift before a deletion, yet both sides have actual words. On the positive source the four single deletions give 4, 4, 5 and 5 shifts. Two additional first moves fill an empty triple with a private occurrence.

With two disjoint negative sources under one flag and one clique, the 49-bit comparison examined all 65,536 occurrence choices. No single check deletion worked. Of the 276 pairs, all 144 across the two copies released one shift each and all 132 within one copy failed. This last check uses the untransformed primary rows.

Replay with Python 3.14 using `python3 -B experiments/checking_all_first_folds_of_the_active_clique_on_actual_words.py`. The finite search is exponential and supplies independent evidence for the comparisons. The growing bounds are the arguments above.
