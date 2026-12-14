# Integer overlap at a switched parity on the public blocks

The restriction to positive probability cells changes the decision. On one public trial we have all three behaviors.

* The real tables on up to three whole blocks are feasible.
* Independently, signed integer tables of mass one are feasible on those same scopes, respecting every affine projection, including the dependencies specific to characteristic three.
* Signed integer tables supported on the positive cells of consistent real tables are **infeasible**.

The opposite trial has a complete word. This separates the two tests even though the underlying source family has a direct parity algorithm. More generally, on all proper ternary XOR systems the supported test returns a complete Boolean solution whenever it passes. Two blocks still admit a point candidate on either trial.

## Entry and the three tests

Grant the [ordered public layout and its activation reader](reading-one-forced-bit-through-private-demand-blocks.md), the [real comparison](consistent-laws-on-three-visible-demand-blocks.md), and the [affine local sections](one-affine-cover-or-four-homogeneous-covers.md). Read the two public matrices in their canonical numbering and trial right sides, or generate them from size, activation vector, history and query. There are no supplied sites or witness. As before, every block has its own old entry modulo fifteen and a nonvanishing legal whole block reads that entry back and is uniquely determined by it. We use the parsimonious affine layout.

Take one law on each set of at most three blocks. A cell is legal when all its entries are nonzero and the specified values extend to a solution of the two affine systems, allowing holes elsewhere. Every law has total mass one, agrees on all overlaps and vanishes off the legal cells. Use nonnegative rationals $P$ or possibly negative integers $J$. In the supported test require both, with the additional implication

```math
 P_S(a)=0\ \Longrightarrow\ J_S(a)=0.
```

Signed zero **marginals** by themselves cannot replace these zero-cell implications.

Equivalently use the actual expanded positions, with views contained in at most three blocks. The whole-block laws are in bijection with old-label laws by the unique local readout and canonical sections. Every smaller view contained in those same blocks just uses the corresponding marginal. A nonzero signed contribution there comes from at least one nonzero signed atom upstairs, which must carry positive real mass in the supported case. Conversely read only the whole-block scopes. This proves equivalence even if we include all partial views within the budget. There is no exponential enumeration of possible full binary strings in the algorithm. One can test the public template and work with its fourteen legitimate old values per block, generating any requested canonical word on output.

The real program has polynomial size in the ordered public input. Maximize each cell separately and average positive witnesses to obtain the union of all attainable supports. Keep exactly those columns in the integer linear system. Use polynomial-time integer linear equation solving, with no nonnegativity or size constraint on these integer entries. This costs polynomial bit time, including detection of infeasibility. The [earlier supported integer test](integer-marginals-and-every-rejected-cubic-sat-address.md#test-and-prior-results) already uses this procedure. For a single input with $d$ old positions it suffices to store at most $`\sum_{j=0}^3 14^j\binom dj`$ cells per table family with small integer coefficients. Charge explicit expansion or validation of the physical matrices separately.

### Comparisons and the changed decision

[Brakensiek, Guruswami, Wrochna and Živný, Theorem 3.2](https://www.cs.ox.ac.uk/standa.zivny/publications/bgwz20sicomp-preprint.pdf#page=6) give correctness of their combined algorithm under symmetric polymorphisms of arbitrarily large arities. Grant their support restriction and algorithm. No such hypothesis is supplied across all the proper signed clauses here. We searched affine relaxation, supported integer marginals, XOR promise CSPs, combined hierarchies, and the later [universal abelian embedding report](https://eccc.weizmann.ac.il/report/2026/273/). The decisive operation here is to recover an actual assignment from signed old block readings, and to test independent integer feasibility on the **same** shifted instance. The prior real transfer with two spare blocks would have allowed a higher level. The actual parity support table suggested testing three directly. Priority for the encoding-specific result is open.

## Why the supported law recovers all the bits

First take an even XOR of three Boolean variables $`x,y,z`$. Its four forbidden assignments each have their own active clause. Use the normalized forms

```math
 A=x+y+z,\quad B=x-y-z,\quad C=-x+y-z,\quad D=-x-y+z.
```

These are old coordinate readings with signs and offsets normalized. Opposite labels and variable pivots are deterministic aliases in pair tests. We may transport these identities through a third label. All support deductions below are first made on $P$ and then used on $J$.

As in the [real proof](consistent-laws-on-three-visible-demand-blocks.md#three-directions-already-give-a-real-inequality), any three direction labels reconstruct three Boolean values from their pair sums and differences modulo fifteen. Each reconstructed unary has the actual pivot law by the overlap with the triple containing that direction pair and the pivot. This identity of marginals holds with signed coefficients too, because each atom with nonzero weight respects the same pair relations. The signed law on the three pivots need not be the law on the reconstructed triple.

Every wrong Boolean assignment has a unique extreme direction. For even parity the wrong assignments are $`111,100,010,001`$, forbidden at $`A=3,B=1,C=1,D=1`$ respectively. Thus in any three-direction table only the assignment corresponding to the missing direction can still be wrong. We claim this last possibility also disappears.

In $`B,C,D`$ the last exception is $`111`$, giving all three readings minus one. No correct assignment has even one reading equal to minus one. Consequently the event $`C=-1`$ forces $`D=-1`$ and hence $`x=1`$ via their pivot triple. In $`A,B,C`$ the only possible exception is $`001`$. The event $`B=-1`$ forces $`A=1`$ there and thus $`x=0`$ via the pivot triple. But the minus-one events of $B$ and $C$ agree in their pair marginal from $`B,C,D`$. Their common triple with $x$ now gives a contradiction unless both events have probability zero. The analogous reading with permuted names eliminates the remaining exceptions, or complement any two of the variables to permute the four extreme directions. An odd equation is reduced to the even one by complementing a single bit. This reasoning uses only the full list of signed label positions and three-way overlaps.

Define the returned bit of each variable by its signed unary weight on value one, reduced modulo two. For each equation, take the reconstructed Boolean triple from its three signed directions. Weight the parity equation by the signed cell and sum. Forbidden cells have zero weight, unary sums are the specified marginals, and the constant term is multiplied by total mass one. Hence the returned bits obey every parity simultaneously, including the pins. These bits give a complete source word, including on systems with many solutions. Evaluate the old entries and use the canonical sections to write both field words. No global signed distribution or successful sampling assumption is used. Conversely any true word gives unit atoms for both tests.

The [specialized control](../experiments/unsigned_support_failure_in_three_demand_marginals.py) reads the activated triples, checks that on each occupied support the four forbidden patterns form one parity class, and solves the resulting binary equations directly. This takes polynomial time on both arms. The supported relaxation is an alternative proof of recovery, with a heavier polynomial clock. The two-block failure follows from the [earlier pair candidate](reading-one-forced-bit-through-private-demand-blocks.md#moving-the-whole-blocks) by taking point masses in both programs.

## How the independent integer law passes

Take a split-edge parity graph as in [the earlier obstruction](consistent-laws-on-three-visible-demand-blocks.md#a-growing-wrong-trial-survives). Assume different vertices have different incident triples. On the wrong trial choose a Boolean point meeting the pin and every vertex except one ordinary vertex. For example take all edge bits zero and change the half-edge from the splitter to that vertex. Reorient each variable about its value at this point. The new variables are zero there and the defective vertex now asks for odd parity at $`x=y=z=0`$. The exceptional variables are unpinned.

Use one direction per proportional class after subtracting the known constants of the reoriented origin. These directions are the unit vectors and each signed triple up to overall sign. The activation and pin offsets remain in the legality check on **every** alias. All directions permit zero in these coordinates except $`A=x+y+z`$ at the defect. Here zero violates one clause but three is permitted. The defect's three other directions, written as $B$ and its rotations above, forbid minus two, so each permits both zero and twelve.

Write $`\delta_a`$ for unit mass at $a$. Give all directions unit mass at zero except

```math
 J_A=\delta_2+\delta_3-\delta_5.
```

For $`(A,B,x)`$ use

```math
 \delta_{(3,12,0)}+\delta_{(2,0,1)}-\delta_{(5,12,1)}.
```

Rotate this prescription through the three variables. Each term satisfies $`A+B=2x\pmod {15}`$. The last two contributions cancel at the pivot. At $B$ the first and last cancel. Keep all the resulting pair marginals, even the nondeterministic signed pairs with point-mass unary values.

### Why other triples need care

Distinct representative directions are pairwise independent over either field. A third distinct direction can be dependent only as follows.

1. A pivot and two triples on the same support differing at that variable. This gives exactly one relation, valid at both primes. For example the pair $`x,B`$ can only occur in this way with $A$.
2. Three triples on four variables, dependent only at three. Two supports meet in two coordinates, with opposite relative signs on the two shared coordinates. Combining the two forms to cancel one of those coordinates leaves coefficient plus or minus two on the other, up to common scaling. This is a signed unit modulo three and cannot be a signed unit modulo five relative to the two unshared coefficients.

Indeed two pivots span no third representative. A pivot outside a triple cannot give a different triple in their span. For coincident triple supports the two coefficient types are $`a+b`$ and $`a-b`$, both present in the mix. With $`ab\ne0`$ they cannot be equal up to sign, so some coefficient must cancel, leaving only the pivot case when the support has allowed size. Supports meeting in at most one coordinate leave at least four unshared coordinates. This also proves that every dependent triple just listed has rank two at the affected prime.

A dependence of the second type involving $A$ has two other directions whose supports meet the exceptional three variables in exactly two letters with opposite signs there. Call all such directions crossing directions. Fix a ternary vector $v$ with $`A(v)=2`$, for instance a two on the first exceptional variable and zeros elsewhere. For each crossing direction $T$ choose a residue $`r_T`$ lifting $`T(v)`$ and permitted on all aliases. This is possible since at most two values are forbidden among fifteen and each ternary value has five lifts.

Give $`(A,T)`$ the pair law that at $`A=3`$ uses zero and at both $`A=2,5`$ uses $`r_T`$, with the indicated signed masses. On $A$ together with two crossing directions do the same simultaneously. The latter two atoms cancel on deleting $A$. The other pair is therefore a point mass at zero. At the ternary prime the first atom is zero and the other two read $v$. This handles both possible cancellations for a given crossing pair. At five the triple has full rank.

### Finishing every projected table

All unassigned pairs receive products of their unaries. A dependent triple not yet covered has zero point marginals on all three pairs and receives the all-zero point. Indeed the only changed pairs away from $A$ are pivot versus same-support direction, whose unique dependent triple has already been assigned. For any remaining independent triple $`i,j,k`$, use the signed integer law

```math
 J_{ij}J_k+J_{ik}J_j+J_{jk}J_i-2J_iJ_jJ_k.
```

Products here are on disjoint coordinates. The formula has exactly the prescribed pair marginals. All its terms are individually legal at their single coordinates and both field projections have full rank. This finishes a signed integer family. Copy each normalized reading back to every alias with its affine sign and shift. Repeated representatives use one sample of that representative. Each reported tuple extends to the two affine systems by the rank tests, and the canonical local sections give a signed family on the actual expanded views. No positive companion can support it, as the value five in $A$ is absent from every real three-direction reconstruction.

This is a failure of independent tests. In particular the construction does not assert failure of a program that first prunes the integer alphabet by the real zero marginals.

## The same input fools both separate tests

For a finite instance and a growing family take an $`h\times h`$ torus with $`h\ge10`$. At each location make two vertices, one carrying its two horizontal edges and the other its two vertical edges. Join them. Subdivide one such joining edge and use the switch at the new vertex. The ordinary vertices have charge zero. Choose either sign at the splitter. This is a simple connected cubic instance before subdivision, with different owner triples and a defect at the horizontal endpoint available as above.

Remove at most nine edges. Let $`a,b,c`$ be the numbers of horizontal, vertical and joining edges affected, with either split half charged to its joining edge. At least $`h-a`$ pristine rows and $`h-b`$ pristine columns remain. Any two such rows still connect via a common pristine column, since $`c\lt h-b`$. Each pristine column also connects to a pristine row since $`c\lt h-a`$. These lines together contain at least $`h(2h-a-b)\gt (2h^2+1)/2`$ vertices. Thus the [real moving-defect law](consistent-laws-on-three-visible-demand-blocks.md#a-growing-wrong-trial-survives) covers any nine edge variables, hence any three old labels. This proves simultaneous feasibility of the two separate tests. The supported test forces every parity, so summing over vertices rejects the wrong switch, and the all-zero edge word works on the opposite switch.

The code tests this finite real argument separately from the full five-name signed census. At side ten it checks the inequalities for all deletion counts and 104 edge subsets with exact marginals, including a full parity packet in each query. The 201 vertex and 302 variable control checks the one-defect point and honest word on both signs. It does not allocate the full dense matrices for that size.

## No general recovery by a bounded number of blocks

Grant the [established conditioned hierarchy application](when-recomputing-the-rejected-sat-projections-preserves-a-wrong-pin.md), including the stated 3-SAT case in [Chan and Ng, STOC 2025 and report TR25-026, Theorem 8.8](https://eccc.weizmann.ac.il/report/2025/026/download/). Use the unsatisfiable proper source with linear-level real and supported integer tables. We need only their unconditioned consequence.

Take the same gating operation. A bit $b$ permits all old variable values when one, and forces all of them zero when zero. For each proper signed triple $`(a,d,e)`$ introduce a fresh output $`v=\neg b\vee a`$ and require $`v\vee d\vee e`$. Use two implications and the reverse disjunction for the gate, and the seven-clause zero pads to make all short clauses proper. At zero the gate outputs are one and the genuine witness is unique. At one the old contradiction remains. Each new variable in that mode is constant or reads a single source variable. Thus the signed and real tables transport through this step. When checking a whole gate or clause, include its at most three source bits. Agreement on projections retains every support zero.

Apply the forward [three variables per old label](consistent-laws-on-three-visible-demand-blocks.md#three-boolean-events-per-block-with-two-spare-blocks) argument to both families. Pushforward commutes with deletion and preserves integer mass. A nonzero signed cell requires at least one nonzero source cell and hence positive probability. The canonical physical maps preserve that support implication again. Any whole-block level up to a sufficiently small linear fraction of the original variable count passes both trials of this forced bit. The cost of producing the full tables at such a level is outside the fixed-level polynomial claim. This transfer uses no symmetry assumption and gives no bound on arbitrary algorithms that inspect the public formula.

## Signed checks

[Code and complete replay](../experiments/check_unsigned_support_failure_in_three_demand_marginals.py) at `e721bc6af` with [Lean](../lean/SignedMarginalParity.lean) at `ca482a02d`. Support propagation leaves 150 cells across 35 triples per parity sign. The pivot triple still has eight atoms, while the three-direction triple has exactly the four right atoms. All 250 tested signed mass choices returned the required parity. Lean checks the supported integer sum, its binary reading and the local cancellation and congruence. Matrix rank classification and graph transport are mathematical.

Use the five variables with incident triples $`(2,3,4),(2,3,5),(4,5,1)`$, querying the first bit. There are 45 representative directions and 150 raw slots. On each wrong trial the test checks all 14,190 representative triples and all their pair marginals. The independent rank test finds 220 ternary and 60 quinary dependent triples. Omitting the external corrections fails twelve triples. One full replay through all 551,300 triples of raw positions found 629,692 nonzero cells, including 39,196 negative ones. On each true trial binary elimination from the original offsets agrees with the signed reading of the **other three** witnesses at weights $`1,1,-1`$. The returned word passes both lifted affine systems, local sections and all nonzero tests at 4,890,000 positions per prime in the scaled layout. The five-name count makes no separate real-feasibility claim on its wrong trial.

```sh
python3 -B experiments/check_unsigned_support_failure_in_three_demand_marginals.py
lean --trust=0 -DwarningAsError=true lean/SignedMarginalParity.lean
```

This identifies an essential support restriction in the tested comparison. A polynomial method to choose a forced bit on all activations is still missing.
