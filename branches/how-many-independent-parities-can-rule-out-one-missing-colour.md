# How many independent parities can rule out one missing colour?

December 15, 2026. Family 947.

**Result.** Two dense binary rows together give a degree-four refutation of a public signed pin, although every single row in their span still requires linear degree and exponential size. More generally, one can force the use of $k$ independent imports for any $`2\le k\le\lfloor\log_2(h+1)\rfloor`$, where $h$ is proportional to the signed input length in literals. The degree with all $k$ imports is exactly four on the growing examples. Every proper subspace still costs linear degree. The opposite pin has a direct polynomial witness algorithm on the same files.

The rows come from a specified space of permitted summaries on one side of the cut. One unrestricted total on that side suffices at degree two with the unit pin. Thus the result is about the cost of using a given source of information in dynamic binary polynomial calculus. It gives no lower bound for finding a witness or for an algorithm allowed to count from the original clauses.

## The prescribed summaries

Take the [two equal blocks](how-many-colour-totals-must-a-proof-use.md#replacing-the-short-cut) and the same grants. The original signed clauses, all field equations, the exact-one sums of the two pure shores, and pair exclusions on every shore are available. A bit choosing a triple is an actual signed literal. A positive request for the crossing $`\alpha`$ is given by four padded clauses. Adding their violation polynomials over $`\mathbb F_2`$ gives the unit. The other crossing $`\beta`$ shares a pure row and becomes zero. There are $`240h+4`$ clauses and $`144h+2`$ names including the pin pads.

On the surplus component in copy zero, each of the $h$ colours has a vacancy form $`d_j=1+\sum x_e`$ over its three incident bits. Its value must be zero in a true word by [integer saturation](before-counting-a-signed-colour-once.md#two-inputs-to-the-proof-calculation). Let a public binary matrix $M$ have one column per such colour. The paid axioms are rows of $`Md=0`$ or arbitrary linear combinations thereof. Charge the rank of the coefficient rows actually supplied, including rows multiplied later or used in separate parts of a derivation. This allows a change of basis before the proof. No other colour totals are free.

For any list of supplied rows, stack their coefficients as $H$. On the growing inputs there is a dichotomy.

- A zero column of $H$ leaves degree $`\Omega(h)`$ and formal size $`2^{\Omega(h)}`$ necessary.
- If every column is nonzero, degree at most four suffices. An independent subset of the rows still has no zero column.

For the first assertion, choose the zero column for the single vacancy in the [twin restriction](how-many-colour-totals-must-a-proof-use.md#literal-restriction-including-all-free-equations). Leave the expander in the other block completely untouched after deleting its designated hole. All surplus forms become zero except at the chosen position, where the form is one. This kills each entire donated row. No reasoning about separate scalar distributions is needed. The lower bounds now follow from that restriction with no paid holes and [Mikša and Nordström, Theorems 5.8 and 2.3](https://jakobnordstrom.se/docs/publications/GeneralizedMethodPCdegree_JACM.pdf#page=38). This uses the left degree three, linear expansion range, no onto axioms on surviving holes, bounded initial degree and linearly many names. It applies after inspecting all imports on one completed refutation.

## How the public proof locates the rows

Recover the rare triples as in the [signed reader](before-counting-a-signed-colour-once.md#how-to-get-the-true-word-from-the-same-clauses). For each orientation of the pure shores and each rival of $`\alpha`$ in the other pure shore, try deleting both crossings from pure versus colour incidence. Use the balanced component with $`\alpha`$ leaving, the rival entering and no other crossings. Check all subsequent incidences. On the intended component the pure row of $`\alpha`$ is fixed, so all its other bits are zero by pair exclusion. Together with $`\beta`$ these are precisely the three removed incidences of the surplus colours.

There remain $`h-1`$ rows, each having one choice of steps zero, one and two. In the original order row $i$ reaches colours $`i,i+1,i+2`$ cyclically. For $`h\ge5`$ two of these rows share two colours exactly when consecutive. Their overlap graph is a path. Traverse it in either direction, numbering rows from one. The subsets of rows reaching the respective colours are distinct and recover all labels. Reversing the path sends row $i$ to $`-i`$ and colour $j$ to $`2-j`$ modulo $h$. Check the three entries in every row against the result. The certificate can give the component and the coefficient rows by their actual public names. The reconstruction takes polynomial time. The [original direct word](how-many-colour-totals-must-a-proof-use.md#replacing-the-short-cut) still works for the opposite request irrespective of $M$.

## A degree-four walk

The bounded-width CSP comparison in [Atserias, Kolaitis and Vardi, section 4](https://www.cs.upc.edu/~atserias/papers/cspref/cspref.pdf#page=7) suggests retaining the first row and the previous two. Tracking their individual entries and adding a fourth row before forgetting a choice would cost up to six factors with two marked vacancies. The following calculation uses only two occupancy tests at the moving boundary.

Order the colours $`1,\ldots,h`$ with $h$ representing residue zero. On row $`i\lt h`$ call the three choices $`x_i,y_i,z_i`$. Before the row, let $`u_i,v_i`$ count existing hits on colours $`i,i+1`$. Use the wrap bit $`p=z_{h-1}`$. The formal definitions are

```math
(u_1,v_1)=(p,0),\qquad
(u_{i+1},v_{i+1})=(v_i+y_i,z_i),\qquad v_h=p.
```

After deleting the three zeros, write $`d_i=1+u_i+x_i`$ for $`i\lt h`$ and $`d_h=1+u_h`$. These agree with the actual vacancy forms by linear equations already derived. Adding the remaining pure totals gives $`\sum_i d_i=1`$. Define

```math
L_i=(1+u_i)(1+v_i),\qquad B_i=u_i v_i.
```

These test whether neither or both positions are occupied. No new variable is introduced. Suppress the index on the current row and use primes for the next boundary. From $`s=1+x+y+z=0`$, $`xu=vy=yz=0`$ and field equations, degree three gives

```math
\begin{aligned}
L'&=x(1+v)=xL,& B'&=vz,& B&=uB',\\[0pt]
dB&=0,& dL'&=0,& dL&=d(1+v),& dB'&=dv .
\end{aligned}
```

Indeed $`L'+x(1+v)=s(1+v)+yz+vy`$ and $`B'+vz=yz`$. Multiply $`xu`$ by $`1+v`$ for the falling test. For the rising test use $`B+uB'=suv+xuv+vyu+yzu`$. The remaining equations follow from $`dx=du=0`$ and $`vy=0`$, with $`dB'+dv=dyz+sdv+dxv+dvy`$. The field equation of any affine form is the sum of the individual field equations over this field.

Multiply $`L'=xL`$ successively by the earlier marks $`p,d_1,\ldots,d_{i-1}`$ and use the preceding zero times $x$. Start with $`pL_1=0`$ and $`d_iL_{i+1}=0`$. This proves $`tL_i=0`$ whenever $t$ is an earlier mark. In reverse use $`B=uB'`$ with later marks $`1+p,d_{i+1},\ldots,d_h`$. Start with $`(1+p)B_h=0`$ and $`d_i B_i=0`$ including the endpoint. This proves $`t B_{i+1}=0`$ whenever $t$ is a later mark for row $i$.

The marked products all cost at most four, including the step that multiplies a previous zero by a linear form. The local identities now give

```math
t d_i(1+v_i)=0\quad\text{for an earlier mark},\qquad
t d_i v_i=0\quad\text{for a later mark}.
```

The first equation also holds at $h$ by $`d_h L_h=d_h(1+p)`$. The second there only needs the mark $`1+p`$ and follows by the field equation of $p$.

For $`j\lt k`$ use the two equations at $j$ with marks $p$ and $`d_k`$, multiplying by $`d_k`$ and $p$ respectively. Adding gives $`p d_j d_k=0`$. At $k$ use marks $`d_j`$ and $`1+p`$ to get $`(1+p)d_jd_k=0`$. Thus $`d_jd_k=0`$ at degree four for every distinct pair.

For each $j$ pick one supplied equation using that column. Multiply by $`d_j`$ and kill every other term by the pair result. The square reduces to $`d_j`$ by field equations. This contradicts $`\sum_j d_j=1`$. Use at most $h$ independent rows. After acquisition, the proof takes $`O(h^2)`$ binary steps. Local polynomials have bounded support. The final dense sums cost $`O(h^2\log h)`$ total monomial occurrences using balanced additions. Multiplication by an affine form distributes into ordinary variable multiplications and additions. The cost excludes choosing an optimal subspace.

## How many independent imports are needed?

Take the smallest dimension of a subspace of the available row space whose union of supports is all $h$ colours. This is the **critical number** of the binary column matroid, with value infinite for a zero column. Indeed, take an independent row representation, remove repeated columns, and apply a linear map to the columns. A list of import equations hits every colour exactly when its kernel misses all the columns. Minimizing the codimension is the definition in [Geelen and Nelson, arXiv 1406.2588v2, page 1](https://arxiv.org/pdf/1406.2588v2#page=1). The [earlier two-bit test](critical-codes.md) treats particular matrices at threshold two. Here the dichotomy identifies this quantity with minimum import rank for a bounded-degree proof on the specified signed family.

If there are no zero columns, while some nonzero vector in the ambient space is absent, quotient by its span. No column vanishes and the dimension drops by one. Stop once all nonzero vectors occur. The final dimension is at most $`\lfloor\log_2(h+1)\rfloor`$. The reduction is polynomial time since the first $`h+1`$ distinct nonzero candidates already suffice whenever there are that many. It need not be optimal.

For equality at any $`2\le k\le\lfloor\log_2(h+1)\rfloor`$, list every nonzero $k$-bit vector once, in binary numerical order, and cycle this sequence through the $h$ columns in walk order. Every proper subspace misses an entire signature. Each nonzero row hits $`2^{k-1}`$ columns per full cycle. In particular for $`k=2`$ each nonzero scalar covers two of the three repeating signatures. All of them separately retain the lower bound, even if one may first take any linear combination. The same holds for any smaller-rank collection in the general construction.

## Why three fails even with all these rows

Here the order in the projective example matters. The lower bound on the rank used only the set of signatures. The next argument uses the first fifteen columns of the displayed order.

### A finite cubic obstruction

Use the isolated strip for $`h=15`$, with the pin row already removed. Eliminate $`x_i=1+y_i+z_i`$ on its fourteen active rows. In the Boolean quotient on 28 variables start with the row and column pair exclusions and the indicated $k$ binary equations on the vacancy forms for $`k=2,3,4`$. Row totals have become identities.

The [finite check](../experiments/keeping_a_cubic_obstruction_inside_the_four_degree_colour_test.py) uses all 3,683 squarefree monomials through degree three, including one. It orders first by degree and uses highest pivots. After each independent new line of degree at most two it inserts every variable multiple. Finally it checks inclusion of every original row and every such multiple of the final basis again. A combination of degree at most two can use only pivots through degree two, so this verifies closure after arbitrary cancellations. The three spaces have no constant pivot.

| Imported bits | Linear pivots | Quadratic pivots | Cubic pivots | Total |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 2 | 106 | 1,846 | 1,954 |
| 3 | 3 | 131 | 2,093 | 2,227 |
| 4 | 4 | 155 | 2,308 | 2,467 |

This quotient contains the images of all formal degree-three steps. Before multiplying by a variable a nonzero formal parent has degree at most two, and passing to the Boolean quotient cannot increase its degree.

### Stretching the strip

For every larger $h$ keep rows one through fourteen. Write $`p=z_{14}`$. In each remaining row put

```math
(x_i,y_i,z_i)=(0,1+p,p).
```

Column fifteen keeps its old incoming terms. Each additional column gets complementary values and no other hit. The bit entering column one is still $p$. Thus every additional vacancy is identically zero. The new row and column pairs vanish by Booleanity, and all earlier exclusions remain. For $`k\ge4`$ the first fifteen signatures lie in the first four bit positions and give exactly the four-row test. Higher positions are zero there. For $`k=2,3`$ they give the corresponding short cycles of the table.

On the other block retain the hard functional pigeonhole instance with its one hole removed. As in the [original line check](before-counting-a-signed-colour-once.md#every-original-axiom-under-the-wrong-pin), tie the two copies and substitute $`(v,v,1+v,0)`$ on the four rare bits of each incidence. On the surplus block take the values above, with the switched incidence chosen and its other two row choices zero. Apply the same reordering on the twin if the public path is reversed. Complement each corresponding majority value, undo every sign, and fix the two pads.

The only change to the line check is that a surviving surplus value can be affine instead of constant. Private rows still contain a complementary pair or the fixed crossing. Each pure total is a row identity or a pigeon equation. At-least-one products follow from the row sum by adding pair multiples through degree three. At a colour the cyclic and triple products are multiples of exclusions, zero or Boolean conflicts. The field equation of any substituted name vanishes in the quotient. Thus every projected line starts in the sum of the two systems at cap three. The two systems have disjoint names. Their union needs a proof of nonrefutation, since new mixed products are allowed.

### Mixed products and cancellations

Let $A$ be the Boolean cube of strip variables and $B$ the cube of pigeon variables. On $A$ use the graded normal form $N$ for the tested space, extended by leaving higher squarefree monomials unchanged. It is a linear idempotent projection. It kills the strip axioms, preserves one, never increases degree and has kernel closed under multiplication by a coordinate whenever the parent has degree at most two. Hence for such a parent $f$ and strip coordinate $x$,

```math
N(xf)=N(xN(f)).
```

Indeed $`f+N(f)`$ is a low-degree kernel element. This use of closure is necessary after a degree drop.

Apply $N$ to the first argument of each mixed line $`F(a,b)`$. For every fixed $a$, the resulting function of $b$ belongs to the degree-three closure of the pigeon axioms. This is true for the initial lines and sums. Multiplication by a pigeon coordinate commutes with $N$. The projected parent has degree at most two in the pigeon coordinates, since the projection takes binary linear combinations of slices. For multiplication by a strip coordinate first apply the displayed identity on each fixed $b$. The new projected slice is a linear combination of the old projected slices. The induction includes multiplication by arbitrary affine combinations by distribution.

A refutation would project to one on the pigeons. Multilinear steps with room to multiply lift to formal steps at the same cap by Boolean square reductions. The source degree lower bound excludes this for all sufficiently large members of the expanding family. This proves exact degree four for the projective lists, including when every row is granted at once.

[Lean](../lean/KeepingOneFilteredBlockSeparate.lean) checks the disjoint-system argument on evaluations. Each evaluation of a linear projection on a finite Boolean cube is a parity of evaluations. The declarations `KeepingOneFilteredBlockSeparate.beforeProduct`, `project` and `separate` assume the filtered projection laws and closure of the low space under addition. In the mixed rules only the slices in the factor being multiplied need room. The finite ranks and expansion theorem are separate inputs. A clean archive with Lean 4.19.0 and `lean --trust=0 -DwarningAsError=true KeepingOneFilteredBlockSeparate.lean` reports only `propext` and `Quot.sound` for all three.

## Replays

The [formal degree-four simulator](../experiments/reading_imported_binary_rows_on_a_cyclic_colour_cut.py) uses the signed names, with powers retained until explicit field reductions. Its two runs per size use the signed shuffles 37 and 38. Lines count the supplied axioms used by the replay, variable multiplications and binary additions, including repeated and zero results. Mass counts all monomial occurrences on those lines. Rank is maximal for each size.

| Colours | Clauses | Rank | Lines at the two signs | Mass at the two signs |
| ---: | ---: | ---: | --- | --- |
| 5 | 1,204 | 2 | 1,138 and 1,182 | 7,011 and 7,912 |
| 7 | 1,684 | 3 | 2,198 and 2,267 | 20,759 and 21,959 |
| 15 | 3,604 | 4 | 9,037 and 9,181 | 105,183 and 111,090 |
| 30 | 7,204 | 4 | 36,049 and 35,091 | 523,688 and 480,723 |

The 15-colour test covers all 67 subspaces. Each nonzero single combination sees eight colours. Both signs pass 54,060 original clause checks each over the fifteen single-vacancy restrictions. On all four sizes the directly recovered word satisfies the opposite padded request and misses exactly one clause of the positive request.

The cubic replay checks every projected axiom on both signs at 15 and 30 colours with two, three and four imported bits, then at 31 colours with five bits on 7,444 clauses. As a separate discovery check on the isolated strip *without* imports, at sizes five through eleven neither degree two nor degree three derives any pair of distinct vacancy indicators multiplied together. Degree four derives all of them. Both scripts passed from signed archives. The small files check the algebra and the reader. They are too small for the asymptotic expander degree bound to establish a numerical lower bound there.
