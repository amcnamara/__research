# A first public pair when every local record admits integer weights

[Five parallel addition planes on sparse scopes](pinning-linear-sized-records-before-the-first-public-pair.md) retain supported signed integer and rational weights even after joint pins through linear width. Their window centers recover the word when the central equations have a unique common solution.

There are connected proper three-literal SAT inputs on which fixing **any complete recovered table record** still leaves feasible nonnegative rational marginals and supported signed integer marginals, even on NO. On the actual signed clauses this survives at every record projected from a local choice, including all seven satisfying records of each cross clause. On the same family, [recovering the digits](additive-labels-from-three-partial-shifts-on-public-clauses.md) gives the assignment and two verified address calls on every YES in polynomial time. On each opposite pair, even the signed pair counts are identical. Only $2p^2$ clauses change for alphabet size $p$.

Grant that earlier digit reader in full, including the older [full-table cycle recovery](one-numbered-demand-support-in-two-independent-eliminations.md#recovering-the-two-rows). The new distinction concerns decision by local linear and integer feasibility. On the earlier frequency example, intact full-rank equations made [integer feasibility after a pin](all-characteristics-on-one-rigid-mask.md#a-checkable-mixed-characteristic-operation) sufficient on the recovered tables. Here every table has an additional tuple. One can still clean the tables, but imposing joint consistency **before** cleanup has a different outcome.

## Which tests survive

Take the usual basic LP and affine integer relaxation. Both require local weights of total one and agreement on the one-variable marginals across all appearances. The LP weights are nonnegative rationals. The integer weights may have either sign and must vanish wherever the selected LP solution vanishes. A pin of a local tuple means that the entire table must be a point mass there. The LP can choose a relative interior solution, with support containing that of every feasible LP. See [Brakensiek, Guruswami, Wrochna and Živný, version 3, equations (3) through (8) and §3](https://arxiv.org/pdf/1907.04383v3).

Use [Ciardo and Živný, version 4, Algorithm 1 and Remark 19](https://arxiv.org/pdf/2107.05018v4). CLAP tries every constraint tuple, including the unary tuples, pruning to a fixed point by basic LP feasibility with that tuple pinned. It then asks for one successful supported integer test with a pin. The stronger variant $`C(\mathrm{BLP}+\mathrm{AIP})`$ can run the supported integer test inside each pruning step. It suffices to exhibit a nonempty support at every table on which **every pin** has such a certificate staying inside the supports. By induction nothing in those supports can be pruned, even if further records outside were initially present. These are tests of particular algorithms on instances, with no claim about tractability of every instance of their templates. Compare the [earlier obstruction using graph coloring](local-integer-tables-on-wrong-mask-fibers.md), which studies fixed levels of all-scope consistency on other inputs. A bounded-size joint consistency check does distinguish the present pair.

## The two formulas

For a prime $`p\ge11`$ and torus side $m=p^s$ with $`s\ge1`$, take $n=m^2$ sites. Use the same signed groups, shared false padding and private disjunction wires as in [the prime reader](additive-labels-from-three-partial-shifts-on-public-clauses.md#what-the-input-supplies). Allow arbitrary independent relabelling. In hidden digit coordinates the two operators are
```math
 A z(i)=z_i+z_{i+u}-z_{i+v},\qquad
 C z(i)=z_i+z_{i+r}-z_{i+t}
```
with $u=(1,0),v=(0,1),r=(2,1),t=(1,3)$. They commute and $A^m=I$ by Frobenius. The scopes are pair-linear by their six distinct displacements up to sign. The first family alone connects both directions of the torus.

Start with any digit word $w$. On YES the targets are $Aw,Cw$. On NO the targets are $`Aw,Cw+\delta`$, where $`\delta`$ is two at $0,u$ and zero elsewhere. Use a **complete** addition plane $x+y-z=h$ for each current target $h$, plus exactly one more triple. Choose the first two letters of this extra arbitrarily, and set its last letter to give residue $`h_{\rm NO}-1`$ on the left side. Keep exactly this extra in both formulas. At the two changed positions it has residue $`h_{\rm YES}+1`$, everywhere else $`h_{\rm YES}-1`$. Print every forbidden combination as a proper signed clause.

Every pair of positions of a full plane sees every ordered pair of letters once. Adding the same extra preserves equality of the two occurrence inventories on each pair of positions. Taking complements and printing with common signs retains equal counts on each signed literal and each signed pair of literals. The planes on each changed scope are disjoint. Per input exactly $2p^2$ clauses are absent from the other. Both have $3+n(2p-3)$ Boolean sites and
```math
       7+n\left(\binom p2+p-2\right)+2n(p^3-p^2-1)
```
clauses. The positive formula contains the planted word. For a putative negative word $z$ there must exist two binary functions $a,b$ with
```math
          Az=Aw-a,\qquad Cz=Cw+\delta-b .
```
Exchange the operators to get $`Ab-Ca=A\delta`$. The left side at zero is between $-3$ and $3$ as an integer, while the right side is $4$ modulo $p$. [Lean](../lean/DamagedPrimeTables.lean) checks the general exchange and impossibility whenever the modulus is at least eight and $`A\delta(i)=4`$. This certifies NO even if all the parallel planes through the extras were supplied.

## Two certificates on one untouched table

Independently in each recovered table, put the full plane in coordinates $z=x+y$. The extra is $E=(u,v,u+v+d)$ with $`d\ne0`$. Let $R(i,j)$ be the unit weight on the corresponding real record $(i,j,i+j)$.

For the LP, put weight $p^2$ on $E$ and weight $2p+2-pk$ on a real record that agrees with $E$ in $k$ positions. At most two positions agree. For each fixed letter there are $p$ real rows. They contribute two agreements with the extra in the other positions and either zero or $p$ more in their own position. Including the extra, this gives weight exactly $2p^2$ at each letter. Divide by $2p^3$ for a strictly positive law with uniform marginals.

For the integer system prescribe **any** point mass in each of the three groups. Start with $R(x,y)$ to obtain the first two prescribed coordinates. Define $`D_j=R(d,j)-R(0,j)`$ and $b=u+v$. The signed table
```math
           [E]-R(u,v)-D_b+D_j
```
has both first marginals zero and last marginal $`[j+d]-[j]`$. Brackets denote unit masses. Starting from $j=x+y$, add this table repeatedly, updating $j$ by $d$ each time. Within $p-1$ additions one reaches any requested last letter. The resulting table is integral, of mass one and supported on the positive LP above. The extra therefore removes the local modular constraint on integer expectations.

## After a pin

Pin one group to a letter, or all three groups of a single table to **any** allowed record, including its extra. Use the exact point mass at the pin. Every other table meets at most one pinned group. In each table touched once, the $p$ real records through the pinned letter form a bijection between its other two groups. Put rational weight $1/p$ on each. Use the uniform-marginal LP above at every untouched table. These marginals agree exactly. All chosen LP supports survive ordinary arc consistency after the pin, since every value of positive marginal has support in every incident table.

For integers, make a graph of these conditional bijections on the unpinned groups. It is a forest. A single pinned group leaves six disjoint edges. For a complete record pin there are fifteen edges. Here is a constant check valid for every side. Let $P$ be the pinned shape, either $`\{0,u,v\}`$ or $`\{0,r,t\}`$. For each $`x\in P`$, each of the two shapes $T$ and each $`y\in T`$, omit $T=P,y=x$. Otherwise join the two positions $x+z-y$ for $`z\in T`$ other than $y$. All coordinates lie between $-3$ and $6$, so wrapping changes no equalities.

| Shape of the pin | Vertices on edges | Two-vertex components | Three-vertex components | Four-vertex components |
|---|---:|---:|---:|---:|
| $0,u,v$ | 24 | 6 | 0 | 3 |
| $0,r,t$ | 25 | 6 | 3 | 1 |

For a direct enumeration, in the first case the only vertices of degree at least two are $(-1,1),(-1,2),(0,2),(1,-1),(1,1)$. In the second they are $(-1,2),(1,-2),(1,2),(2,2),(3,4)$. The subgraph they induce has two disjoint edges in the first case and one edge in the second. This rules out cycles.

Choose one digit at a root in each component and follow the bijections. Use those point masses for the integer marginals and select the corresponding real record in each touched table. Isolates can choose any point mass. Every remaining table now has prescribed point marginals and the preceding signed construction realizes all three. Each such certificate may depend on its pin. This proves joint LP-supported integer feasibility after all unary and table pins, without requiring a single global assignment to extend them simultaneously.

## At the level of Boolean clauses

The same comparison holds on the raw input. For each group choose its true letter and complete the private chain as [in the reader](additive-labels-from-three-partial-shifts-on-public-clauses.md#what-the-input-supplies). Each indicator and each private bit is now a deterministic function of just one group. The padding bits are constants.

For each local Boolean clause keep the truth patterns obtained by these functions from its group, its three-group table, or its fixed padding. Keep the corresponding unary supports too. A requested raw pin inside these sets has a preimage among the certified pins above. A constant pin uses any certificate. Push the chosen rational and signed measures forward to each Boolean clause. The shared variable marginals agree by the common unary functions. All positive or negative integer mass is supported where the LP is positive. This proves the pruning invariant even if the algorithm starts with more Boolean records. On a cross clause all seven satisfying patterns occur. Its forbidden triple is absent. Any pair of its letters has a real completion different from that triple, each singleton has a completion avoiding both other letters, and $`p^2>3p`$ permits avoiding all three.

## What still works

The [public receiver](../experiments/recovering_prime_labels_from_partial_public_tables.py) from 7917da61 needs no torus, role, alphabet or planting data. It takes the signed clauses, identifies the groups and recovers the complement of their exclusions. On each table exactly one tuple has all three letters overfull. Throw that tuple away **as a proposed restriction**, keeping the obligation to check every original clause at the end. This leaves a full prime addition table. The same shift proof applies with all $p$ offsets. The equations for $A$ give full rank in the recovered coordinates. Therefore on every YES the reader recovers $w$ up to the received bijections and returns its Boolean extension. The rank test is computational. No claim is made that deleting such an extra is logically sound for arbitrary satisfiability decisions.

Another cheap comparison catches these NOs. In the scope pattern look for two partitions of the same nine sites into three triples each, with one site at each intersection. One such grid has sites $a+c$ with $`a\in\{0,u,v\}`$ and $`c\in\{0,r,t\}`$. At each of its six lines permit either the recovered plane or the full parallel plane through its extra. Test all $2^6$ linear systems on the nine digits. The obstruction $Ab-Ca$ uses exactly these lines at zero and rejects all 64 systems. The search need only enumerate triples of intersecting lines through a candidate first line and possible partitions of their other six sites. This has constant cost per starting line at the stated degree. It detects the negative case, while producing the positive pair above uses the global equations.

There are $np+2n(p^2+1)$ pins on recovered letters and tables. Each uses at most $2n$ explicit tables and a forest traversal. Constructing weights takes $O(np^2)$ arithmetic operations per pin with entries of polynomial bit length. The raw pin comparison can reuse these certificates under the local maps. The solver itself uses one trial division for the common alphabet size, $p+1$ local trials per group, the polynomial linear solves and a final complete Boolean check. It does not need to run the pin experiments. All costs are polynomial in the signed input length on both outcomes. No primality or rank promise is needed to bound the clock.

For either prescribed sign give that checked word to the [public endpoint construction](what-the-first-random-label-costs-on-public-prism-equations.md#producing-and-checking-the-addresses) with its original parameters. Use the selection power with the correct real mode, number the two half-chain stitches and the two leading ties for each selected form orbit, and add the public shift for the mate. The dense support bound $`649/2^{20}`$ and [two accepted verifier calls](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) apply with zero errors. Generating the matrix, shift, addresses and both checks takes polynomial time in the polynomial-size registered print. On NO the algorithm refuses before producing any pair. This is a deterministic public constructor for the class above. The all-YES acquisition problem remains open.

## Signed checks

Run [the checker](../experiments/check_public_pairs_when_integer_weights_extend_every_local_record.py) with `--shorter` from the 86b2119a archive. It uses [the per-record certificates](../experiments/integer_weights_after_pinning_a_public_prime_table.py). For orders 5, 7 and 11 the [old integer solver](../experiments/all_characteristics_on_one_rigid_mask.py) accepted only the zero last letter at the first two zero letters of a clean normalized table, and all last letters after adding the extra.

On side eleven with 2,302 Boolean sites and 300,329 proper clauses per input the two signed pair inventories agreed after 242 replacements. On **each** input all 1,331 unary and 29,524 table pins passed. The checker reused identical untouched-table certificates, verifying 95,780 distinct requests on YES and 98,397 on NO. On the signed clauses 292,578 cross clauses had seven supported records each, 7,744 local clauses had three and the seven padding clauses had one. These counts and the preimage argument compress the Boolean test. A full LP is not rerun separately on every Boolean record. Each of the 121 nine-site grids on YES admitted its first plane system. On NO, one grid failed all systems and 222 systems were tried altogether.

The assignment from the signed YES gave 1,958,481,299 public labels with $`Q=2^{38}`$. At nineteen evaluation and form pairs $(0,1)$, last point two, unit direction in the first form and hash seven, the two compressed field symbols were $238050875066$ and $64596334076$. Leading and stitch pairs were both $(0,1)$ for sign zero and $(1,1)$ for sign one. Both negative runs refused. The enormous original verifier guarantee is analytical. The independent shortened replay materialized 3,144,952 address rows per sign with all four calls verified. Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` and `--trust=0 -DwarningAsError=true` checked `DamagedPrimeTables.no_shift` at 41da94d6 with only `propext` and `Quot.sound`. The encoding, weights and LP comparison are outside that formal lemma.
