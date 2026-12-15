# Solving every nearby right side of a signed hash

December 15, 2026 · Family 947 · Protected investigation `MISS`, board `r1853`. This tests direct help on the **unchanged** [visible cross](which-word-survives-the-mixed-public-hash.md), in addition to reading its clauses.

Choose a requested public history. Give the reader the whole formula, both public trials, all preprocessing it can perform in polynomial time, and a uniform algorithm that completely solves **every other right side sufficiently close to the requested one**. At an actual positive fraction of the width, even this extra help leaves an exact SAT transfer. There is no proved lower bound against the reader.

## Precise grant

Use the [binary indicator program](testing-the-public-access-transfer-against-exact-forced-decisions.md#three-positions-suffice-at-the-count-width). There are $k$ trits, $`f=\lfloor\log_2(3^k)\rfloor`$ binary positions, $`M=3^k+2^f-1`$ old words and $`m=f+1=\lfloor\log_2 M\rfloor`$ active rows. All trits have exactly one of three indicators set after undoing the literal signs. Write $`(x,y)`$ for the binary and indicator coordinates. The cross requires $`x=u`$ or $`y=v`$, where the center $`(u,v)`$ is available by inspection.

**Result.** A fixed, uniform, polynomial-size panel for each size supports the same SAT search. The requested programs use a fixed readout of a trit indicator and vary only the active right side. Relative to **each** programmed right side, for every nonempty set of $w$ altered right-side bits with
```math
w\le \lfloor m/65536\rfloor
```
the following holds for all sufficiently large panels.

- At odd distance there is exactly one old witness. It lies on $`y=v`$. Its binary coordinates follow by one sequence of XORs. Every such neighbor has the same forced answer at the fixed probe and polarity.
- At even distance the bucket is empty.

The separate algorithm gets the perturbed rows and can find the unique word or report emptiness without a successful trial or a reference witness. It works for **any** probe and sign there. It can fill and check the original trials and can answer polynomially many adaptive requests including ones using different probes. At distance zero an exact polynomial reader on all forced programs, even with this algorithm, would solve SAT. Conversely $`P=NP`$ suffices. This grant concerns the active binary right sides. Changing arbitrary coefficients or querying other probes **at the requested right side** is outside the grant.

In the literal [two-array format](../experiments/naming_a_multiparty_dnf_term_in_public_clause_activations.py) each change of right side toggles one history pin from the pair of residues $`(1,1)`$ to $`(2,2)`$ or back, in both arrays. Thus at fixed probe and polarity, distance $w$ counts the changed numbered entries per array. Source, width, gates and row supports stay fixed. The trit parts alone have the older short-path form **after elimination**. The received coefficient rows here can be dense.

## The two arms of the cross

Write the old system in unsigned coordinates as $`By=d`$. There is a row $j$ on which $`(Bv)_j\ne d_j`$ independently of the program. The two copies of a wire in the first NOR see different bits at the visible all-zero-letter vertex. Set $`J:\mathbb F_2^f\to\mathbb F_2^m`$ to adjacent differences with both boundary values fixed at zero. Thus
```math
Jz=(z_1,z_1+z_2,\ldots,z_{f-1}+z_f,z_f).
```
Its image is exactly the even-parity subspace and it is injective, by successive summation. Use an invertible binary matrix $L$ whose row $j$ is all ones. The requested system, with a possible displacement $e$, is
```math
L^{-1}By + J(x+u) = L^{-1}d + e .
```
Translate the signs and the constant $`Ju`$ to the printed offsets. The full joint rank with the trit parity equations follows by restricting the coefficient matrix to the trit columns. In particular this does not use a repeated or contradictory affine row to detect an error.

At $`y=v`$ a binary solution exists exactly when $`L^{-1}(d+Bv)+e`$ has even parity. The first summand has odd parity since $`\mathbf 1^\top L^{-1}`$ picks out position $j$. This proves the binary claim. At $`x=u`$ the system becomes
```math
By=d+Le .
```
It is the intended program at $`e=0`$. We arrange that it is impossible at every other displacement in the stated ball. Thus the original prefix search applies, despite the new solved neighbors.

## How to protect the trit arm

Use three-trit anchors with ordered edges
```math
(0,3),(3,6),(1,4),(2,7),(5,8)
```
on consecutive triples of indicators numbered from zero. The five target bits are zero. This gives a unique assignment, namely letter zero in each triple. Syndrome 6, with low bit first, is impossible. In the first two triples the zero indicators must agree and in the last two they must differ. If the first two zero indicators are one, the equality at the second position of each of those triples cannot be reversed. If both are zero, the third zero indicator is one. The last two equality tests then force the first triple's last indicator and the second triple's last indicator to vanish, so both middle indicators are one. This again contradicts the reversed test. There are 23 attainable signatures among the 32.

There is space for linearly many guards without losing the count width. Starting from a balanced program of width $`m_0`$, add $`m_0`$ separate anchors, each contributing three trits and five rows. The row count is now $`6m_0`$. It exceeds the desired width for large $`m_0`$ since $`3\log_2 3\lt 5`$. Add heavy fillers from the compiler, each with four trits and six rows. The difference between actual and desired width stays put or falls by one at each step. After at most $`m_0`$ repetitions the difference reaches zero since $`7\log_2 3\gt11`$. The augmented width is at most $`12m_0`$. Take $`g=\lfloor m/12\rfloor`$ separate anchors. All new components have unique intended solutions. The altered $f$ and $u$ use the final size. This auxiliary padding keeps the original cross syntax. It introduces no extra kind of constraint in that source.

Let $P$ here denote a binary matrix with $g$ rows and $m$ columns such that the systematic code $`e\mapsto(e,Pe)`$ has distance $`d_*`$. We need a square invertible map $L$. Merely writing each check into the two toggles of an anchor can lose rank. Make the following correction.

1. Choose $`5g`$ distinct coordinate rows linearly independent modulo the span of all rows of $P$ and the all-ones row. Greedy elimination on the standard basis works because $`6g+1\le m`$.
2. Give each guard its own five of these rows. In the guard block add the corresponding row of $P$ to its second row. Then add the new second row to its third row. Alongside row $j$ of all ones, the resulting rows are independent. Indeed before the last addition any dependence projects modulo the stated span to a relation on the $`5g`$ chosen coordinate rows. That forces every coefficient on those rows to be zero. The last addition is invertible.
3. Complete by more independent standard basis rows. Write this entire array in the old equation order. Its inverse, obtained once by elimination, is the coefficient transformation in the received system.

For a disturbance of weight $w$, at most $w$ guards receive a changed coordinate from the $`5g`$ selected rows. The other guards see exactly syndrome 6 where $Pe$ is one and zero elsewhere. For nonzero $e$ we have
```math
\mathrm{wt}(Pe)\ge d_*-w .
```
Thus $`2w\lt d_*`$ suffices. A single untouched guard with a one check kills the entire trit arm. The polynomial construction depends on the size and the fixed program layout alone. It uses no knowledge of the solution or of the activation pattern.

## Supplying the distance without code advice

Grant the concatenated binary code construction of [Zyablov, 1971](https://www.mathnet.ru/php/archive.phtml?jrnid=ppi&option_lang=eng&paperid=1617&wshow=paper), also described in [Theorem 5.18 of the Berkeley coding notes](https://people.eecs.berkeley.edu/~venkatg/teaching/ECC-fall22/scribes/lecture05.pdf#page=5). The distance is used here for scattering a change of the **input pins**, with no nearest-word decoding. The following details ensure that the needed dimension, redundancy and uniform clock fit the actual width.

Take $`s=\lceil\log_2 m\rceil`$, $`b=\lceil m/s\rceil`$, $`q=2^s`$, $`h=\lceil33b/32\rceil`$ and $`a=\lceil33s/32\rceil`$. Reed–Solomon evaluation of $b$ field coefficients at $h$ distinct points of the field of order $q$ changes at least $`h-b+1\ge b/32`$ symbols on a nonzero message. There are enough field points for large $m$. Pad the last message symbol with zeros. Field arithmetic can use a polynomial of degree $s$ irreducible over the binary field found by enumeration and trial division in polynomial time since $`s=O(\log m)`$.

Choose a linear inner code of dimension $s$, length $a$ and distance at least $`\lceil a/512\rceil`$ greedily. Add each basis vector outside the balls of radius $`\lceil a/512\rceil-1`$ around all words so far. Those balls cover at most
```math
2^{s-1+a h_2(1/512)}\lt 2^a
```
positions by the binary entropy bound, since $`h_2(1/512)\le 11/512\lt1/33`$. All $`2^a`$ positions and all current words can be enumerated in polynomial time. The binary length $ha$ is $`((33/32)^2+o(1))m\lt m+g`$. Pad output with zeros and put the resulting generator in systematic form by choosing independent coordinates and changing the message basis. This preserves the codeword set up to coordinate permutation. Its distance obeys
```math
d_*\ge \frac{ba}{32\cdot512}\ge \frac{m}{16384}.
```
In particular $`2w\lt d_*`$ throughout the claimed ball. All raw matrix entries, supports, signed histories, witness lifts and checking work are polynomial in the original SAT length. A fixed minimum panel size handles the finite start. The large finite constants in the proof are not a practical estimate. For a finite test it suffices to verify $`\mathrm{wt}(Pe)\gt\mathrm{wt}(e)`$ directly on the desired displacements.

One can also recognize a large region where contact with the requested right side is unnecessary. If any of the guard signatures is impossible, only the binary arm need be tried. On the artificial distribution uniform over **just the active right sides of these fixed supports**, the fraction unhandled by this test is $`(23/32)^g`$ by invertibility. This calculation gives no restriction on the actual random-history reader of `r1745`, whose supports and other positions also vary.

## Verification

The [signed program checks](../experiments/checking_every_nearby_right_side_on_a_public_cross.py) and [Lean checks](../lean/PublicGuardDistance.lean) are at `a20882b85`.

- On the 13-name cross with 42 old words, use sign mask 173, binary center 10 and trit center letters $`(1,0,0)`$. Take the five old anchor equations, right side zero, and $L$ with columns $`6,11,12,17,24`$ in low-bit-first order. They form a basis of impossible signatures in the sense that every listed column is impossible and the columns span. The transformed visible-center syndrome has odd parity. The requested word selects letter zero at all three trits. At probe 2 both polarities gave a forced answer opposite to every single alteration. The receiver parsed all 12 paired arrays and checked 48 lifts on 17,983 names and 70,094 activated clauses. Each perturbation changed the two residue values of exactly one numbered pin per trial. Distance two can admit a trit assignment here.
- The projected 231-trit program already has enough anchors. Use the first 32 blocks and $`m=367`$. Column $i$ of the check matrix encodes the ten bits of $`512+i`$ as the two 16-entry truth tables of affine functions on four bits, using five bits of coefficients per table. Up to three distinct indices have nonzero XOR by the leading one and distinctness. Every nonzero check vector has weight at least eight. The implementation found 160 independent coordinate rows modulo the checks and the parity row, numbered 6 in the old system.
- For all 367 single changes, 67,161 double changes and 8,171,255 triple changes, at least seven, six and five clean impossible guards remained, respectively. This check was factored from activation. Agreement of every guard coefficient was checked on each unit vector. All 256 programs kept the same supports and the exact projected solution sets. One program was dead, 15 forced each sign, and 225 were flexible. All 11,010 single-displacement neighbors of forced programs passed a direct reconstructed binary-word check. The radius-three result is sharp for that finite panel. Programs 243 and 111 force opposite bits and differ at exactly the four zero-based active positions 253, 254, 256 and 259. This larger test used the projected row arrays, without generating the physical verification circuits.
- The Lean proof checks the three-trit anchor table at the intended and forbidden signatures, unique solution of the binary path, the distance inequality and the surviving-word characterization `PublicGuardDistance.nearby`. This last lemma assumes the binary restriction and its parity, the implication from a trit solution to satisfying the clean guards, and check weight greater than the number of changed positions. The square matrix construction, order of the code and SAT transfer are handwritten. The original proof target charged two separate sets of endangered guards. Using distinct coordinate rows throughout reduces their union to at most one guard per changed position.

The signed archive passed the Python replay and, in the sibling math workspace,

```sh
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/PublicGuardDistance.lean
```

Lean 4.19.0 reported only `propext` for `blocked` and `anchor`, additionally `Quot.sound` for `heavier`, and also `Classical.choice` for `solve` and `nearby`. The open issue is an obstruction to **computing the target value from the public input**. The neighboring witnesses are easy to reconstruct, so supplying them eliminates no polynomial reader of the target.
