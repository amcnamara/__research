# Full-support syndrome words on regular column matroids

The input is a supplied matrix $B$ over a finite field $`\mathbb F_q`$, a target $b$, and one forbidden letter $`\beta_i`$ per column. A witness is the entire vector $y$ with $By=b$ and $`y_i\ne\beta_i`$ for every $i$. Over an odd field, every regular matrix on which the fine quantum bound of Ragavan and Shutty certifies positive success has a deterministic polynomial-time witness. The constructor reads the matrix itself. It also works across a quantified number of column deletions away from regularity. Regularity here is a property of the column matroid, unrelated to all row or column degrees being equal.

## The two external estimates

**EXTERNAL-PREPRINT.** Ragavan and Shutty, v3, November 6, 2026, give a quantum algorithm in Theorem 7.4 and a randomized classical algorithm in Lemma 8.4. We use the former on an odd prime power $q$ and the latter with the same field assumption. Translate $y$ by $`\beta`$ to reduce to nonzero letters. Check consistency of dependent equations and retain independent rows, so $B$ has row rank $r$. Write $`W=\mathop{\mathrm{row}}\nolimits(B)`$, $`U_j=W^{\langle j\rangle}`$ for the span of all coordinatewise $j$-fold products, $`s_j=\dim U_j`$, and $d$ for the minimum nonzero weight of $W$. For $`S\subseteq[m]`$, let $`u_j(S)`$ be the dimension of the subspace of $`U_j`$ supported in $S$. The rank-zero problem is immediate. For positive rank the two failure bounds, omitting the freely chosen additive precision in the quantum one, are
```math
 Q=2q^r\sum_{w\in W\setminus0}\frac{q^{u_2(\mathop{\mathrm{supp}}\nolimits w)}}{(q-1)^{|w|}},\qquad
 A=\frac1{q-1}\sum_{w\in W\setminus0}q^{u_3(\mathop{\mathrm{supp}}\nolimits w)-|w|}.
```
The coarser sufficient tests in their Theorem 1.1 are $`(q-1)^d\ge q^{2r+s_2+2}`$ and $`d\ge r+s_3`$ respectively. A kernel word avoiding translated letters gives a prescribed syndrome by first solving the unrestricted linear system. These are sufficient bounds on specified algorithms. The intermediate regime in their paper includes other matrices. [Primary preprint and version](https://arxiv.org/abs/2610.00502v3) · [Formal bounds, §§7–8](https://arxiv.org/pdf/2610.00502v3)

## Regularity gives one independent product per projective direction

Discard loops and write each nonzero column as $`v_i=a_i v_D`$ for the chosen representative of its projective direction $D$. Denote the number of directions by $c$. At power $j$, the ambient class space consists of words with entries $`a_i^j t_D`$ on $D$ and zero on loops. Thus $`s_j\le c`$.

**Theorem 1.** If the column matroid is regular, $`U_j`$ equals the entire class space for every $`j\ge2`$. On the support of any $`w\in W`$, $`u_j(\mathop{\mathrm{supp}}\nolimits w)`$ is exactly the number of directions hit by $w$.

*Proof.* Simplification preserves regularity. In a simple regular matroid, each element $e$ is the sole intersection of two cocircuits. For a coloop use its singleton cocircuit twice. Otherwise apply integral matroid max-flow/min-cut to the dual at terminal $e$, with unit capacity on every other element. The minimum capacity is the minimum of $`|D|-1`$ over circuits $D$ of the original matroid through $e$, at least two by simplicity. Two packed dual circuits therefore meet only at $e$. This uses the regular case of the integral theorem. [Seymour, *The matroids with the max-flow min-cut property*](https://doi.org/10.1016/0095-8956(77)90031-4)

The complement of a cocircuit is a hyperplane of the represented matroid. Choose a linear form for each of the two hyperplanes, normalize it to equal one at $`v_e`$, and multiply their evaluation words. The result isolates $e$ in the simplification. For $`j>2`$ multiply by further copies of either form. Restoring the original scalings produces the full class basis. Restricting its support to a union of directions counts the basis elements there. $`\square`$

For an elementary verification of the packing step, take a full-row-rank totally unimodular integer representation $T$ of the simplification and a noncoloop column $`t_e`$. The program minimizing $`\|z\|_1`$ subject to $`T_{-e}z=t_e`$ has an integral optimum, by total unimodularity after splitting signs. Its value is at least two because the columns are simple. Its dual has $`|x^\top t_f|\le1`$ for $`f\ne e`$ and attains $`x^\top t_e\ge2`$. Scale to equality two. Total unimodularity of the transposed constraints gives an integral feasible $x$ at this equality (the system is pointed since $T$ has full row rank). Write $`z_f=x^\top t_f`$. Find $x'$ with $`(x')^\top t_e=1`$ and $`(x')^\top t_f`$ between zero and $`z_f`$ for each other $f$. The half-vector $x/2$ proves feasibility, and the same integral-polyhedron argument gives integral $x'$. Thus the forms $x',x-x'$ are both one at $e$, with disjoint supports off $e$. In any other representation, $e$ remains outside the closure of each form's zero set, so each zero set can again be annihilated by a form nonzero at $e$. This proves precisely the isolation needed by the product argument.

## Constructing the full word

Let $R$ span the directions occurring at least twice, and let $`h=r-\dim R`$. For each direction of multiplicity $`k\ge2`$, its physical nonzero coordinates realize any requested coefficient $`t_D=\sum_{i\in D}a_i y_i`$. Give the first $k-2$ scaled letters value one. Split the remaining target $t$ into $z+(t-z)$ by choosing $z$ outside $`\{0,t\}`$, possible for $`q>2`$. Divide each summand by its original column scalar. A loop can take any allowed letter.

**Theorem 2.** If $h=0$, choose any allowed letters on the singletons, solve the remaining linear system in the repeated-direction coefficients by elimination, and expand the resulting coefficients into all individual letters. This is deterministic polynomial time for every target. For arbitrary $h$, dynamic programming in $`\mathbb F_q^r/R`$ returns a complete witness or proves infeasibility in $`q^h\mathop{\mathrm{poly}}\nolimits(m,r,q)`$ time. Process each singleton once, retaining an achieving predecessor for each reachable quotient syndrome; the unrestricted repeated directions fill exactly the final residual in $R$. The translation by $`\beta`$ also handles nonzero forbidden letters. These operations require neither a regular representation nor a decomposition of the matroid.

Let $`\eta=c-s_2`$. If deleting $k$ columns leaves a regular representation, the restriction of $`U_2`$ is the Schur square of that restriction and has dimension at least $c-k$ by Theorem 1. Hence $`\eta\le k`$. Both $`\eta`$ and $h$ are directly computable from the supplied input.

**Theorem 3 (fine quantum bound).** In every representation,
```math
 Q\ \ge\ 2q^{r-\eta}(q^h-1)\left(\frac q{q-1}\right)^d .
```
Indeed, each of the $q^h-1$ nonzero functionals annihilating $R$ hits singleton directions only. A weight-$`w`$ such word hits $w$ different directions. Shortening a space of codimension $`\eta`$ in the class space to these directions has dimension at least $`w-\eta`$. Substitute in the stated sum. In particular, $`Q<1`$ forces $h=0$ on every regular matrix. More generally it implies
```math
 q^h < 1+\tfrac12 q^{\eta-r}\big((q-1)/q\big)^d .
```
Consequently $`\eta\le r+O(\log_q m)`$ guarantees a deterministic polynomial-time word on every instance with $`Q<1`$. The algorithm need not compute $Q$ or $d$. Enforce the resulting polynomial state cap and check the actual output to obtain polynomial running time also off the promise. For $h=0$ it suffices to check the repeat span and solve.

**Distance version.** If $`h>0`$ then a nonzero annihilator of $R$ has weight at most the number $j$ of singleton directions, so $`d\le j\le s_2+\eta`$. Thus the coarse quantum test forces
```math
 \eta\ge d-s_2\ge 2r+2+(1-\log_q(q-1))d
```
whenever $`h>0`$. Even deleting $2r+2$ arbitrary columns to obtain regularity is within the deterministic spanning regime. More exactly, the code of these annihilators has dimension $h$, length $j$ and distance at least $d$, giving $`j\ge\sum_{i=0}^{h-1}\lceil d/q^i\rceil`$. To see the last inequality, puncture the support of a minimum-weight word of weight $D$. Modulo its span, pick the translate with the fewest nonzeros inside that support, at most $`\lfloor(1-1/q)D\rfloor`$ by averaging. Any nonzero quotient class therefore has at least $`\lceil D/q\rceil`$ positions outside. Iterate on the dimension.

**Comparison with the published classical algorithm on arbitrary matrices.** Put $`\Delta=s_3-s_2`$. For any coordinate set $S$,
```math
 0\le u_3(S)-u_2(S)\le\Delta\le\eta .
```
Extend scalars to an infinite field. A generic linear form $L$ is nonzero at every nonloop column, and multiplication by its evaluation embeds $`U_2`$ into $`U_3`$ without altering supports. Its image meets the shortening to $S$ precisely in the image of the shortened $`U_2`$. The two inequalities follow by taking dimensions before and after passing to the global quotient. Extension leaves the ranks of the original matrices unchanged. In particular
```math
 A\le Q\,\frac{q^\Delta}{2(q-1)q^r}\left(\frac{q-1}{q}\right)^d .
```
This compares the fine estimates, including their prefactors. It applies even when the class-space codimension itself is large.

## Tests at the original witness

Over $`\mathbb F_3`$, let $B$ be a cycle basis of a connected graph. Its kernel is the gradient space. Nowhere-zero gradients correspond exactly to proper 3-colorings, and integration along a tree recovers the vertex colors from the actual word. $`K_4`$ has no such word. Subdivide one edge and the endpoint colors of that edge can agree, giving a coloring. Subdivide every edge into ten segments and each cycle-matrix direction repeats ten times. Its minimum nonzero row weight is 30, so it even meets the coarse quantum test. Subdivision in this encoding can turn an infeasible graph into a feasible one. Bridges have zero columns and never alter the test. A graph label or padding convention cannot supply a faithful hardness transfer by itself.

The checker also tests simple and expanded graphic, cographic and $`R_{10}`$ matrices in characteristics 3, 5 and 7. For an irregular control over $`\mathbb F_{101}`$, evaluate the powers $0,1,4,10$ on the ten tenth roots of unity and 21 other distinct points. The largest exponent in a three-fold sum is 30, so distinct exponents give independent evaluations. The parameters $`(r,s_2,s_3,d)=(4,10,19,21)`$ follow from root counting, with $`X^{10}-1`$ attaining the distance. Here the quantum **distance** test passes and the classical **distance** test misses. The simple ternary projective line has $`s_2=3,s_3=4`$ and misses exactly the zero syndrome. A repeated ternary triangle has exact fine quantum coefficient $54675/524288$ despite missing the coarse quantum test. The executable constructor is for prime fields; the proofs use field operations on any odd finite field.

The signed-revision replay checks 251 integer minors of the nonidentity $`R_{10}`$ block, 120 singleton cocircuit intersections and 90 product ranks. It compares 95,416 independent nonzero words with 2,328 syndrome decisions, including 235 infeasible cases, and 672 pairs of shortened terms. It scores 12 complete lifted 3-coloring assignments on 86,680 literal native rows, for both junction printers and either anchor. Three scrambled 8,820-column instances are checked against their actual syndromes and forbidden letters. [Constructor](../experiments/full_support_on_regular_column_directions.py) · [Reproduction](../experiments/check_full_support_on_regular_column_directions.py)

A faithful polynomial SAT reduction with regular quantum-certified YES images and infeasible NO images would already decide SAT deterministically. The same holds under the polynomial quotient bound in Theorem 3, with an explicit runtime cap on all inputs. No reduction of this kind is supplied. The unrestricted conditional implication and the unconditioned Clay objective remain open.
