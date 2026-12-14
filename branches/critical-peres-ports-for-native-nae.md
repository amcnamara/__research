# Critical Peres ports for a direct native NAE gap reduction

Every proper signed ternary NAE instance $F$ with $`m>0`$ tests has a polynomial-time translation to at most $25m$ proper signed ternary NAE tests. For each fixed old word, the minimum number of new failures equals the old number of failures, under an explicitly computed change of sign conventions. The new instance has explicit common real $`3\times3`$ involutions, commuting on every tested triple, with zero failure as an operator identity throughout. Their normalized-trace Gram has rank at most six. In particular this gives such data on **every** YES and gap-NO of a specified complete reduction. A nonempty conversion gadget already has Gram rank exactly six.

An earlier guarded-3SAT construction also implies rank at most six by using real qutrit observables. The construction here works directly on the native NAE rows. The fixed equality gadget and an inexpensive treatment of mixed-sign rows give the stated expansion and the pointwise loss identity. [Earlier three-dimensional reduction](low-dimensional-measurement-rounding.md#a-complete-reduction-in-dimensions-three-and-six) · [Bounded-occurrence native gap source](two-plane-projection-choice.md#a-bounded-degree-reduction-preserving-the-raw-minimum)

## A fixed critical NAE instance

Take the 33 real rays of Peres obtained from all signed permutations of
```math
 (0,0,1),\qquad(0,1,1),\qquad(0,1,\sqrt2),\qquad(1,1,\sqrt2)
```
modulo overall sign. Use the representative whose first nonzero entry is positive. For a ray $u$ write $`P_u=uu^\top/(u^\top u)`$ and $`A_u=I-2P_u`$. Put one additional observable $R=I$. For each of the 72 orthogonal pairs print $`\mathop{\mathrm{NAE}}\nolimits(x_u,x_v,-R)`$; for each of the 16 orthogonal triples print $`\mathop{\mathrm{NAE}}\nolimits(x_u,x_v,x_w)`$. Here a name in a Boolean test takes the scalar values $`\pm1`$, including the reference name $R$. [Peres, *Two simple proofs of the Kochen–Specker theorem*, J. Phys. A 24 (1991), L175–L178](https://doi.org/10.1088/0305-4470/24/4/003)

Globally complementing a Boolean assignment permits fixing $R=+1$. Select the rays whose assigned sign is $-1$. The pair tests forbid selecting two orthogonal rays. The basis tests then require exactly one selection in each orthogonal basis. Peres uncolorability makes the 88-row system inconsistent. The checker independently generates the rays and all their orthogonality relations over $`\mathbb Q(\sqrt2)`$ and verifies Boolean infeasibility by exhaustive branching with clause reduction.

In the matrix assignment, the two orthogonal projections at a pair have disjoint ranges, and $-R=-I$. Hence that test has no monochromatic joint outcome. The three projections in a basis sum to $I$ and are pairwise orthogonal, so every joint basis outcome has exactly one negative ray sign. In either case the signed involutions $X,Y,Z$ commute and
```math
 I+XY+XZ+YZ=0 .
```
One quarter of the left side is the joint projector on monochromatic outcomes. This supplies actual measurements in one real three-dimensional Hilbert space, including when the classical instance is inconsistent.

By fixed-size Boolean satisfiability tests greedily remove a row whenever the remaining system is still inconsistent. This produces an inclusion-minimal inconsistent $H$: a row needed when first considered remains needed after subsequent deletions. To reproduce one choice, sort the ray representatives lexicographically using integer code $`\pm2`$ for $`\pm\sqrt2`$, number from one, order the pairs lexicographically first, and then the bases lexicographically. The retained system has 36 pair rows and 13 basis rows. All 49 single-row deletions are satisfiable. Delete its first surviving positive basis
```math
 (a,b,c)=(1,4,17).
```
The remaining 48-row formula $E$ has exact Boolean port relation $a=b=c$. Any satisfying word must fail the missing positive NAE. At least one exists by minimality, and global complementation realizes both choices of the common bit. All 34 names still occur; each port now occurs six times, while the scalar reference occurs 36 times. More generally deleting any row of a minimal core forces its three *signed literals* equal, and switching their three names normalizes them to positive ports. For the selected basis no switching is needed. Retain the entire matrix palette of $E$. The three port matrices, denoted $A,B,C$, commute and satisfy their removed NAE exactly, even though their classical port values have to be equal in every filling of $E$.

## One positive work row

Give each external Boolean hub the same physical observable $A$. To implement $`\mathop{\mathrm{NAE}}\nolimits(x,y,z)`$, put one fresh copy of $E$ with port $a$ identified with $y$, taking its private $b$-port as $y'$. Put another fresh copy with $a$ identified with $z$, taking its private $c$-port as $z'$. Print the single positive test
```math
                     \mathop{\mathrm{NAE}}\nolimits(x,y',z').
```
The three written names are distinct, even when the given hubs coincide. Each copy shares only its $a$-port with the rest, so both receive the indicated qutrit assignment without changing any shared matrix. The work row receives $(A,B,C)$ and is perfectly satisfied as a commuting test.

For fixed scalar hubs, simultaneously fill each copy perfectly using its available orientation. Then $y'=y,z'=z$, so the only possible failure is precisely the work-row failure of the input. Conversely zero failures imply those same equalities and therefore passage by the input. Since the minimum is a nonnegative integer at most one, it is exactly the original violation indicator at every hub assignment. This uses $`2\cdot48+1=97`$ rows and 66 fresh names.

One uniform implementation of signed tests uses the same positive macro for everything. Complement each old row if necessary so it has at most one negative literal. Replace each negative occurrence of $x$ by its own fresh hub $y$, adding the macro for $`\mathop{\mathrm{NAE}}\nolimits(x,x,y)`$. On scalars this pin passes exactly at $y=-x$; the work row inside the pin still has distinct names. Each original clause now costs at most $194$ proper rows. With fixed original hubs the intended pin value attains the original loss. A zero-loss filling must obey the pin and then the original row. Distinct original rows have disjoint new private names, so these per-row minima sum. If the source maximum occurrence is $D$, an original name occurs at most $7D$ times, since even the repeated-source pin uses the first hub once and its anchored copy six times. The private occurrence is at most 36.

## Keeping mixed-sign rows directly

For the smaller translation, deterministically find an old word $g$ with at most $m/4$ failures. Independent fair signs have mean $m/4$ for proper triples. Fixing signs in order to minimize conditional expectation computes $g$ in polynomial time. Switch each old name by $`g_i`$, so the all-plus word in the new convention evaluates as $g$. An old row now has both literal signs present exactly when it passed at $g$. Print each such row directly: all hubs have matrix $A$, and the resulting context includes both $A$ and $-A$. They commute and are always opposite. All remaining rows are monochromatic in their *printed literal signs*. Normalize them to all-positive by complementing the row if needed, and use the 97-row macro.

Writing $v$ for the number of clauses failed by $g$, the output has exactly $`m+96v\le25m`$ tests, with $66v$ new names. Maximum occurrence is at most $`\max(6D,36)`$. Every test has three distinct names; when the source has distinct scopes, so does this output. For any old word $w$, set the new hubs to $`g_iw_i`$. Direct rows give their exact old losses, while the remaining macros have the pointwise minimum proved above. Conversely every output word projects by the same switch to an old word of no greater failure count. Thus a satisfiable input remains satisfiable and an input with minimum at least $`\gamma m`$ produces minimum loss fraction at least $`\gamma/25`$. The gap conclusion does not assume that the computed start word is a witness.

## Rank and scope

All assigned involutions, including the private names in every copied gadget, belong to the same space $`\mathrm{Sym}_3(\mathbb R)`$. The normalized-trace matrix
```math
                       G_{ij}=\tfrac13\mathop{\mathrm{tr}}\nolimits(A_i A_j)
```
is their real inner-product Gram, of rank at most six. Within each row the actual joint spectral measurement has the corresponding zero-loss distribution. On an output containing a gadget the three coordinate-axis reflections are linearly independent diagonal matrices. The rays in the directions $(1,1,0),(1,0,1),(0,1,1)$ supply three independent off-diagonal directions modulo the diagonal matrices. All these ray names occur in the retained $E$, so rank six is attained, including on every gap-NO output of the smaller translation. An optimized output with no converted row uses just the single hub type. The trace is faithful. A real pure seed would give state-dependent vectors $`A_i\psi`$ of rank at most three; those generally encode different correlations from this normalized trace. The construction supplies neither the classical word nor a globally consistent joint measurement for noncommuting contexts.

The deterministic native pair-mixing lift gives a further complete image of growing incidence girth. First run the $25m$ compiler on the bounded-degree gap source of soundness $`\gamma>0`$, then use the lift with additive rounding error $`\eta=\gamma/50`$. Every lifted test is literally a copy of an old test with the same literal signs. Give each clone its old matrix. This retains exact joint projective satisfaction in the same three-dimensional space and tracial rank at most six. The lift preserves perfect words and rounds every lifted word to the pre-lift native formula at additive loss-fraction cost at most $`\eta`$. Hence its NO gap is at least $`\gamma/50`$ and its incidence girth is $`\Omega(\sqrt{\log M})`$ in the new size $M$, at bounded occurrence. The claims concern local commuting contexts on one common Hilbert space throughout the complete image. [Deterministic native lift and rounding guarantee](lifting-native-nae-with-small-pair-correlation-error.md)

Run $`\texttt{python3 experiments/critical\_peres\_ports\_for\_native\_nae.py}`$. The checker verifies all 88 operator identities, every critical deletion, the eight scalar port patterns, both repeated and distinct-hub macros, and the pinned compiler on all eight literal signings and all eight old words. Its four-row NO fixture forbids all four relative words on one raw triple. The optimized compiler returns exactly 100 tests with minimum one, and a perfect rank-six tracial model. [Exact finite control](../experiments/critical_peres_ports_for_native_nae.py)
