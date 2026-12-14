# Extra agreeing SAT slices at full-degree field points

**Removing every evaluation on every proper subfield still leaves the all-report fit inconsistent.** On the two original 121-clause formulas, there are 256 common full-degree addresses at which an explicit correction produces a locally admissible extra report for either false marker. A single such address suffices. The calculation uses the signed rows from [88a469fd](../experiments/normalized_cubic_slices_on_a_signed_three_sat_input.py), with the original ordering of both variables and clauses.

This independently tests [the projected-syndrome criterion](when-local-syndrome-projections-agree-on-the-wrong-sat-tensor.md), 72a1eca5. Its input has a unique satisfying assignment and a reachable protected syndrome. Its failure concerns fitting **every surviving report**. An algorithm that identifies and discards some agreeing reports has a different obligation. The formula's true bit can also be read directly from the charge construction.

## A correction that preserves every pair marginal

Use the symmetric binary cube $P$ on the two labels of each input and the seven satisfying local records of each proper ternary clause. A conflict on any common variable forces the entry to zero. Summing a slot over any block gives the same matrix $H$. Summing all three over blocks gives one. In particular $`H_{ij}=P_{iij}=P_{ijj}`$ since two different labels in the same block conflict.

Let $x$ be a binary encoder row. Write $A$ for contraction of $P$ with $x$ in one slot. Suppose $xH=0$. Then $A$ has zero block sums and zero diagonal. Also $xA=0$, since in the double contraction the off-diagonal pairs cancel and the result is $xH$.

Take a vector $u$ of even parity in every block with $`x\cdot u=1`$. Require for every conflicting pair $i,j$ that $`u_i A_{kj}=u_j A_{ki}=0`$ for all $k$. Set

```math
P'_{ijk}=P_{ijk}+u_i A_{jk}+u_j A_{ik}+u_k A_{ij}.
```

This symmetric correction preserves conflict zeros. The term containing $`A_{ij}`$ vanishes on a conflict by the original constraints, and the other two vanish by the stated support condition. Its sum over any slot is zero by the block parities of $u$ and $A$. Thus $P'$ has the same pair marginals and the same marker. Contracting with $x$ adds $A$ and two zero terms, hence kills the slice. Conversely the vanishing of a slice with these pair marginals requires $xH=0$ by summation. This gives an exact test wherever a safe $u$ exists.

In the actual formulas choose $u$ to toggle both records of variable 2, the marker $y$. There is just one clause mentioning $y$. Every record involving $y$ in this clause or its variable block has deterministic truth in each false-sector construction below. For such a record $j$, the section $`P_{jkl}`$ is either zero or $`H_{kl}`$. Its entire row in $A$ vanishes. Every conflict involving an active label of $u$ touches such a record. The support condition therefore holds for every $x$ annihilating $H$.

[CorrectingACubicProjection.correct](../lean/CorrectingACubicProjection.lean) proves the correction for any legal system of label blocks. Its explicit premises are legality of the input cube, zero diagonal of the slice, the two parity conditions and the local conflict condition. It derives the double contraction using [the symmetric diagonal identity](../lean/ZeroDiagonalPrism.lean) and the block sums using [the original legality interface](../lean/CubicPrismActivation.lean). The signed input extraction, choice of $x,u$ and rank tests are separate finite checks.

## What the independent reader received

The [checker](../experiments/check_projected_sat_slices_at_full_degree_field_points.py) receives only `Program(forced).rows` from the generator. It reconstructs the ordered local records and all conflicts. Z3 supplies a complete assignment, checked on all rows, and rejects a second assignment after blocking that word. The independent proof of uniqueness by summing the four ternary charges is in the parent.

Find the seven symbols by their positive triples and the three pair prohibitions padded by variable 3. Find the four vertex scopes by the eighteen all-negative exclusions per triple of symbols. Exactly two symbols occur in just one such scope. Include both in each scope that uses either. Set variables 1 to 5 to $(1,y,0,0,0)$ for each local tag $y$. Enumerate one-hot choices separately at each vertex and keep the choices satisfying every signed clause readable there. The counts on any one, two, three and four vertices after enforcing common names are respectively 9, 27, 27 and 0. From any particular compatible choice at $`j\le 2`$ vertices the next vertex has exactly $`3^{2-j}`$ extensions.

Assign each block to the last containing vertex in sorted scope order. Each record becomes an event among its nine local states. Count compatible triples of states modulo two, requiring agreement on all common variables even at repeated vertices. Summation over one record block leaves a fixed pair event if its vertex is already present, and supplies an odd number of extensions otherwise. This proves the common marginal and unit total. The checker tests both generating transpositions of cube symmetry and every ordered pair fiber, with all original conflict masks and block sums. It repeats the tests after correction.

Both false cubes have first-mode column rank 33, with pair rank 21. Their diagonal values at the value-one marker label are respectively 0 and 1. The same distinction holds at the complementary label. Their sum gives a homogeneous word odd on either requested marker, so that marker is outside the row space. The correction preserves this distinction. Here the two reported tags are **local**. Neither supplies an alternative satisfying assignment of all 121 clauses.

## The encoded positions

For $L=899$, the least power of four at least $64L$ is $Q=65536$. Represent the field in the polynomial basis modulo `0x1002b`, the first monic irreducible of that degree in the specified order. At point $z$ and binary form $h$, the coefficient at label $j$ starting from zero is the bit dot product of $h$ with the basis expansion of $z^j$. The first check uses exactly $z=137$ and $h=2280$. In all four cases the true selector $a$ and $u$ are odd there, $xH=0$, and $A$ has rank 24. Each corrected cube has 46,376,249 nonzero ordered entries. The original $P$ has a nonzero slice there.

To count, let $W$ be the binary span of the columns of $H$ together with $a+u$. At each $z$, evaluate the coefficient polynomials of a basis of $W$. Let $r$ be the binary rank of the resulting field elements. If $a(z)$ belongs to that span there is no form vanishing on $W$ and odd on $a$. Otherwise precisely $`2^{15-r}`$ forms work. For simultaneous tests use the sum of the four spaces and test $u$ for oddness. Frobenius squaring is an invertible binary map, so all points in an orbit give the same count. The calculation covers all 4,116 orbits. These numbers count addresses admitting **this** repair, with freedom to use a different cube at each address.

| True marker | Local tag | Full-degree addresses |
|---|---|---:|
| 0 | 0 | 720 |
| 0 | 1 | 656 |
| 1 | 0 | 704 |
| 1 | 1 | 608 |
| All four tests together | | 256 |

As a control, substitute the full first-mode span of the uncorrected cube for $W$ and test oddness on $a$. Each of the four returns exactly 32,768 addresses at zero, with no others. A second control exchanges twenty disjoint pairs of clause positions, the same permutation for both signs, before rebuilding all labels. The uncorrected cubes then have sixteen additional full-degree addresses each, including $z=2,h=1$. The permutation in `EXCHANGES` was found by solving binary equations for a subset of disjoint seven-record exchanges, so their effects on each fixed dot product add. No perturbation is needed for the corrected test. A preliminary idea of using the single-residue indicator at order three fails, since $1+z+z^2=0$ forces even parity across a period.

## Why changing the representative and checking the final cost cannot help

Grant the [cubic protection theorem](protecting-a-forced-prism-sign-with-three-tensor-indices.md), the [regular compiler](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md) and the [full-cost filter](filtering-transposed-syndrome-lists-when-most-layers-are-wrong.md). The true selector on each original sign has scalar weight $`2^{31}`$, hence cube weight $`2^{93}=Q^6/8`$. Its regular lift reaches the syndrome within delay $N/8$. Every variable is forced, so the absent-label bound and the regular lift preserve the required strict protection for the chosen label. The homogeneous odd word above lifts too.

Every linear representative of the canonical syndrome gives a normalized cube $R$ at every repeated dense layer. The local radius $37/200$ is below the nonzero matrix distance $(63/128)^2$. Hence a local reply in the projected homogeneous space must exactly equal the received slice of $R$. At any position where a normalized $T$ has a vanishing slice this reply exists, witnessed by $R+T$. All such replies pass transpose comparisons since they are slices of the same symmetric $R$.

For $`x\cdot a=0`$ take the true cube. At least half of all forms at each field point are of this kind. The checker exhibits rank 898 among them using only points of full degree. For an extra row with $`x\cdot a=1`$ take the corrected cube. These reports now span rank 899. Fitting them forces the candidate tensor to equal $R$, whose total is one instead of the required zero. Thus the procedure has no candidate to lift and price, even after the linear representative is changed. Restricting the **positions consulted** to points of full degree preserves this argument. The local distances and file still use the original encoder.

For a positive control, two seven-clause systems on $(1,2,3)$ and $(3,4,5)$ force $(0,1,0,1,1)$. Any label missing a compatible record in some block has its entire pair row zero, by summing the third index over that block. A second pass kills its remaining incompatible neighbors' diagonal whenever a block has no surviving compatible record. Only the 19 true labels remain, one per block, forcing the diagonal of $H$ to equal $a$ on every normalized cube. A vanishing slice therefore requires $`x\cdot a=0`$. The checker finds rank 107 of 108 on these rows, with true cube weight $`2^{81}=Q^6/8`$ at $Q=16384$. It adds to the true cube the nonzero symmetric direction using each of the first three variable blocks once. The resulting representative gives the same reports as that homogeneous direction on every surviving basis vector. The fit is unique since a symmetric difference vanishing on the hyperplane must be a multiple of the true cube and has zero total. Subtraction restores the true cube, within the full budget by regular lifting. Unlike the negative control, this case also allows the linear marker shortcut.

## Reproduction and scope

Signed sources 83461916 and 33a98156. The Python check uses NumPy and Z3. A clean archive reproduced both signs, both tags, both clause orders and the rank-deficient control. It never allocates the $Q^6$ file. The Lean 4.19.0 build at trust zero reports `[propext]` for `blockRow` and `[propext, Quot.sound]` for `self`, `sumFix` and `correct`.

```sh
python3 -B experiments/check_projected_sat_slices_at_full_degree_field_points.py
cd lean
export LEAN_PATH="$PWD"
lean --trust=0 -DwarningAsError=true -o CubicPrismActivation.olean CubicPrismActivation.lean
lean --trust=0 -DwarningAsError=true -o ZeroDiagonalPrism.olean ZeroDiagonalPrism.lean
lean --trust=0 -DwarningAsError=true CorrectingACubicProjection.lean
```

The failure covers exact local projection followed by interpolation through all survivors. Neither unrestricted SAT complexity nor the complexity of arbitrary private circuits follows. A useful next test would have to distinguish the desired hyperplane among mutually compatible reports or obtain the sign without that interpolation.
