# The same prism marker with different activation weights

The [triangle compiler](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md) gives one default and exactly $`2^{p+2n+15m}`$ labelled extensions **per satisfying assignment**. The count includes all unused contacts. Here is an independent check from the received triples. The extension count depends on the placement of the spare contacts. Changing three singleton images can leave every two-contact boundary count and every possible real path intact while reversing a bias on those paths.

The input to the replay is a shuffled list of labelled triples in three renamed alphabets. The probes are label indices. I grant the [numbered receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), the supplied frame and the common multiplicities before and after the three-class split. The checks here are at the labelled floor. They do not regenerate either microscopic file or estimate its warm correction.

## Keep both ends of a wire

The [rotation replay](../experiments/check_complete_activation_fibers_on_numbered_prism_triangles.py) uses `PairedGraph` only for local incidence and the three rotations at each cell. On the paired side each component has three vertices and three edges. Include the corresponding six left and right cells in one patch. Try **all 729 rotations** there. A contact internal to the patch must have the same bit on its two ends. Retain the bits on contacts leaving the patch and membership of every probe in the selected labels.

A key stores a count, the intersection and union of selected labels, and one representative. Eliminate a common contact by joining on equal bits. The counts multiply and the label sets join by union, since the children own disjoint labels. Add alternatives sharing a key, intersecting their guaranteed labels and taking the union of their possible labels. A key with no equal partner on an adjacent patch cannot extend. Removing it is exact. Induction over the joins counts every full choice once. The procedure neither branches on a path nor receives a list of blocked dummies. The order uses the number of compatible key pairs. A preliminary order without the neighbor test exceeded 100,000 rows at 156 triangles. A cap returns no count. There is no polynomial width claim.

At the end the two opposite probes and each variable's true entrance index specify the key. For each representative the checker tests its cardinality, distinctness in each of the three original alphabets and every probe. Only after counting does it consult the assignment and path code. For every marked key the pair flags in the intersection are precisely the predicted active real flags. Those in the union but absent from the intersection are precisely the predicted optional ones. The same test at the unmarked key gives no paired flag. A matching specifies at most one full choice. At every uncovered vertex the unique incoming singleton must be present. Every other singleton is absent. At each cell these choices determine the rotation. Thus a count $2^h$ with exactly $h$ varying pair flags certifies the **entire Boolean cube** of extensions, with no missing combination or extra weight per matching.

## Why every satisfying word has the same cube

An auxiliary triangle has two self-opposite flags. Neither can be chosen, since its own opposite target would remain uncovered. The core dummy demanding that target between them must be off. The third auxiliary flag chooses freely precisely when its assigned spare target is covered. All those choices are simultaneous. No auxiliary choice can awaken another real path.

In a nonempty real selection follow the unique selected outgoing successor. A cycle must cross the padding return, since removing it leaves an acyclic graph. At each fork the selected entrance forces its own exit. Any selected suffix on the other arm would force the opposite exit, impossible by the exit exclusion. This argument includes a nested fork because each of its possible continuations reaches the same enclosing exit. Inducting along the returned route excludes every extra real flag. Three tests require the earliest true literal to occupy position one, two or three respectively. A fourth makes an inconsistent request. Even on a repeated literal each test has its own variable-path copy. Multiple true positions leave just the earliest one.

Of the $s=p+3n+17m$ selected real flags, each covers two distinct targets. One covered slot per selected flag has a real predecessor request. The $n+2m$ selected merges each have one **additional** such slot even though its second predecessor stays off. A joint fork uses one slot, an individual request covers no other real target, and only selected real flags can cover any of these slots. Thus there are
```math
2s-(s+n+2m)=p+2n+15m
```
spare covered targets. Here the $17m$ term in $s$ comprises eight variable positions and nine clause positions per clause. The latter are two chosen forks with entrance, exit and merge plus three padded tests. With no real activation no spare target is covered.

The fifteen cases used 1,347,921 local rotation choices. The 94 final representatives include fifteen defaults and 79 marked assignments. For every sign pattern of a three-variable clause the seven assignments split $4,2,1$ by first true position, each with $`2^{22}`$ extensions at $p=1$. The clauses $(1,1,-2),(-1,-1,2)$ have keys $00,11$ only, with $`2^{35}`$ each. Two opposite tripled one-variable clauses leave only the default. The four-variable, four-clause test has ten marked keys of $`2^{72}`$ each at $p=4$, with peak table size 7,794. Both marker signs were retained together.

## Three images change the conditional law

Use the ten triangles of the one-variable case with no clauses and one padding position. The [comparison code](../experiments/check_equal_marker_counts_with_opposite_activation_biases.py) gives the full permutation. Open the singleton from flag 5 to target 0. Write $i$ for the incoming singleton at 0 and $o$ for the outgoing one at 5. Read the real paired flags in order $(2,5,7,8,10,11)$ starting at the low bit. Keep all paired contacts fixed. These are the original and two altered packets.

| Packet | Singleton images changed | Active counts $(a,b)$ |
|---|---|---|
| Original | None | $8,8$ |
| Favor one | At $(3,22,24)$ replace $(18,22,8)$ with $(8,18,22)$ | $4,12$ |
| Favor zero | At $(4,21,25)$ replace $(21,7,25)$ with $(7,25,21)$ | $12,4$ |

Enumerate the $`4^{10}`$ ways to take one paired flag or none per triangle. Internal singleton requirements determine every other bit except the two exposed ones. For each packet the following table accounts for every open filling.

| $(i,o)$ | Real mask and multiplicity |
|---|---|
| $(0,0)$ | 23 with $a$, 43 with $b$ |
| $(0,1)$ | None |
| $(1,0)$ | 0 and 2 once each, 18 and 34 twice each, 22 with $a/2$, 42 with $b/2$ |
| $(1,1)$ | 0 once |

In particular all three boundary matrices are
```math
\begin{pmatrix}16&0\\14&1\end{pmatrix}.
```
They agree even on the support of real masks at each boundary. Among all 406 transpositions fixing the return contact, 356 respect contact simplicity. Of those, 87 preserve the two closed paths, one default and total 17, and **all 87** keep the $8,8$ split. This proves minimality of three changed singleton images from this original with the return held fixed. A general permutation cannot change just one image. The alterations are in the broader permutation promise and need not be outputs of the original SAT compiler.

Join $r$ packets by sending each outgoing contact to the next packet's incoming vertex, cyclically. Each open packet was connected, and the paired components stay triangles. On the ring the boundary bits must all coincide, since the open table forbids a rise. The fourteen possible extra suffix fillings therefore never occur. The count of the two marker sectors is $`1:16^r`$ in every arrangement. The inverse marker exchanges these counts. Conditional on activation, the primary bits are independent, choosing one with probability $b/16$ at each packet. Thus external boundary counts support an exact marker draw but cannot restore the primary law.

For example the two opposite arrangements at seven packets give total variation $1759/2048$ between their activated primary laws. Each has the same feasible primary words. At 31 packets the distance exceeds $0.99$. These distances are computed by summing the absolute differences of the two binomial masses and dividing by two.

More generally a reader seeing only the boundary matrices and feasible real masks has the same output distribution for all $2^r$ assignments of the two favored signs. Averaging over translations by binary words gives the uniform output without increasing worst-case total variation, by convexity and the symmetry of the targets. Its exact minimax error is
```math
\mathop{\mathrm{TV}}\nolimits\bigl(\mathop{\mathrm{Bin}}\nolimits(r,1/2),\mathop{\mathrm{Bin}}\nolimits(r,1/4)\bigr).
```
It tends to one by separating the counts at $3r/8$. This loss concerns a sampler asked for the activated primary word. The full numbered inputs distinguish the altered contacts. With each packet identified one can read the signs and sample all primary bits, then select local completions uniformly.

On the same shuffled triples, the earlier `ChoiceCensus` found the exact counts on both signs in 4, 6 and 8 calls for one packet and 46 for the three-packet mixed ring. It exceeded its 2,000-call limit on both seven-packet arrangements and the eight-packet alternating ring. The new contraction reached every primary key at peaks of 129 and 257 rows there. The checker validates a complete labelled choice per key. These are finite costs for the specific orders. Run both linked scripts with Python, NumPy and NetworkX. The paired graph in this test remains a disjoint union of triangles, even when the full incidence graph connects the packets.
