# The cost of one shared signed row on the actual demand projections

**Two certificate-existence problems are NP-complete. A separate polynomial reader decides the marked bit on every input of both reductions.** The first asks for a signed row using every supplied site. The second permits any nonempty subset. The two reductions differ. They give protected, reachable, regular inputs even when the graph being tested has no three-coloring. Either marker sign can be fixed in advance. On a colorable graph, every qualifying row rejects the wrong marker by the actual capacity bound.

This distinguishes a method of finding a certificate from the cost of reading the bit. It gives no lower bound against unrestricted polynomial-time algorithms for the bit on these families.

## The two languages

Supply the numbered binary matrix, syndrome, marker column $p$, budget $N/8$, trial bit $`\beta`$ and an ordered tuple $I$ of distinct demand indices in a canonical layout. Supply no field systems, orientation, graph or lift. Use the layout rule below. Reject malformed inputs, a failed layout check, an empty binary table or inconsistent field equations. As in [the common-integer test](one-bounded-integer-from-the-numbered-cubic-syndrome.md), form **all** the binary tables through three labels, including singleton propagation, and project the two degree-four field systems to first moments on $I$ and a constant. Write $`A_q x=b_q`$ for the resulting affine equations, $q=3,5$.

1. **Full.** Does one vector in $`\{-1,1\}^I`$ reduce into both coefficient row spaces?
2. **Partial.** Does one nonzero vector in $`\{-1,0,1\}^I`$ reduce into both?

The signs must agree as integers at the same numbered sites. Zero in the second test drops a site from both. A guess can be checked by [elimination](../experiments/named_direction_check_on_the_prescribed_matrix.py) in polynomial time in the written input. Once membership is known, the left sides give affine right sides as in [the crossed-row reader](one-signed-count-among-crossed-modular-relations.md#input-and-operation). For a coefficient $-1$ add one to the resulting right side when counting a complemented bit. The languages ask for membership. The capacity consequence on the reductions is proved below.

Grant ordinary [graph three-colorability](https://doi.org/10.1016/0304-3975(76)90059-1) and the elementary equivalence to a nowhere-zero tension modulo three. Compare the [binary flat test](projected-cohomological-agreement.md#pa-profile-complexity-of-comparing-all-rank-limited-continuation-answers) and the [full-support construction over proper field extensions](full-support-syndrome-words-on-subfield-lines.md). Here the fields are prime. The challenge is realizing the desired two spaces in the *same* actual projection, and in the second language preventing escape to a smaller support.

## The target linear systems

Orient a simple graph with at least one edge. Write $D$ for its signed vertex-by-edge incidence matrix, using $+1$ at the tail. Its row space modulo three consists of differences $`z_{uv}=a_u-a_v`$ of vertex potentials. A vector there is nonzero at each edge precisely when the potentials form a proper three-coloring. Dropping graphs with no edges does not affect hardness.

Each coordinate of the following systems is a **cluster** of separate Boolean sites, each of which occurs independently at the gates. One distinguished cluster $T$ has 133 sites. Every other one has 120. Each cluster has its own two 60-token banks, with the implications and exclusions of [the crossed comparison](one-signed-count-among-crossed-modular-relations.md#a-growing-numbered-input). Give each site any Boolean orientation. Write $`W_i`$ for its cluster's count in the underlying orientation. Fix a sign $`\kappa`$, force a control to this value and equate the marker to the control $b$ as in the [thirteen-site print](thirteen-shared-demands-survive-every-single-record.md). Define

```math
       w_i=W_i+[i=T](\beta+\kappa).
```

In particular the list of occurrences underlying $`w_i`$ has length 120 or 135, divisible by both primes. Each row of each matrix below prescribes a zero linear combination of the $`w_i`$ in its own field.

**Full construction.** Take one cluster per edge, distinguishing the first. At three use $D$. At five use the identity. Thus a signed vector constant on clusters is available precisely for a proper coloring.

**Partial construction.** Take a separate distinguished cluster $T$ and two clusters $`Z_e,R_e`$ for each edge. At three allow arbitrary **row coefficients** on $T$ and all $`R_e`$ by imposing their unit equations. Use $D$ on the $`Z_e`$. At five impose

```math
      2w_T+\sum_e w_{R_e}=0,\qquad
      2w_{Z_e}+w_{R_e}=0 \quad(e\in E).
```

Consequently the row coefficients $`t,z_e,r_e`$ must satisfy $`2r_e=t+z_e\bmod5`$. Conversely these equations describe the entire coefficient span, taking generator multipliers $`t/2,z_e/2`$. For entries in $`\{-1,0,1\}`$ the congruence is an integer equality since the difference has magnitude at most four. Thus $t=0$ forces every entry zero, and $t$ nonzero forces every $`z_e`$ nonzero. The order-three condition now gives a coloring. Conversely use the unique signed representatives $`z_e`$ of a proper gradient, set $t=1$ and take $`r_e=(1+z_e)/2`$. These entries satisfy both systems. A full-support vector need not exist on this second construction.

## From the graph to numbered ternaries

The [generator](../experiments/numbered_charge_projections_from_graph_tensions.py) uses the original three zero-padding bits and the two marker clauses. The demand variables are consecutive from SAT variable six. Internal permutations can place a cluster at scattered sites. $I$ uses true-label indices $2j-1$ on the numbered diagonals for these variables $j$. The individual site flips are unrestricted. Return to underlying orientations for the proof, since flipping a site multiplies that coefficient by $-1$ and changes the constant in the usual way.

Expand each row into literals. Multiply a cluster by two by using two copies of its occurrence list. For a negative sign complement every literal of the list. This implements negation modulo either prime by the divisibility just noted. Omit empty generators. Split each nonempty list into consecutive parts of length at most forty. Between parts introduce $q$ fresh Boolean controls. Append them positively to the left part and negatively to the right part. The contributions cancel modulo $q$. Conversely if the total is zero, choose these controls successively, setting enough ones to cancel the current part. This uses at most $q-1$ ones at a boundary and the final part balances automatically.

Each part now has at most fifty signals. Feed its occurrences into distinct role-zero shifts of a fresh side-ten order-$`q`$ torus. The [numbered field calculation](one-bounded-integer-from-the-numbered-cubic-syndrome.md#one-field-calculation-at-a-time) proves the sum constraint on that part. Several shifts may read the same variable. Each gate has one such port and two fresh color ports, so all clauses remain proper ternaries. Adding the part equations cancels the private controls. This proves inclusion of the stated equations in the projected systems. It also proves their necessity for Boolean words. For sufficiency at the SAT level, meet the token capacities and both systems, choose all private controls as above, then fill each balanced graph by a spanning tree and evaluate its private records.

### The precise projection in each field

Fix a prime and a trial. Take **any** vector of cluster residues satisfying the designated equations over that field. Realize each residue of $`W_i`$ by an integer between 58 and 62, subtracting the fixed offset from the specified $`w_T`$ first. Use any subsets of the chosen sizes. Both signs have at least 58 available destinations per cluster. There is no requirement here to find sixty genuine distinct destinations in 58 sites.

Solve the selected field's parts exactly, including their private controls. In the other field freeze the private controls arbitrarily and use independent moving defects, one per torus as needed. Use [the signed ten-token argument](one-signed-count-among-crossed-modular-relations.md#exact-projected-ranks-including-the-extra-binary-tests). Its two numerical requirements hold with 58 in place of 59.

* Up to five observed diagonal labels use at most ten token positions. Use 55 eligible sites per bank for consistent signed integer marginals. Moving-defect denominators are powers of the other prime, hence invertible.
* For each three-label binary probe freeze complete readings, including at most six token destinations. The remaining $58-6$ exceed the 21 needed to read six more. Three frozen and three further torus owners fit side ten. The conditional cubic witnesses exist modulo two and support all rounds of singleton propagation.

Repeated control occurrences present no extra owners, since those bits are fixed before taking the local laws. Thus the selected site vector extends to the actual field projection. In particular that projection is nonempty for either marker, by choosing the zero vector of $w$ residues.

At each chosen size any one and zero in a cluster can be exchanged, so a projected coefficient row is constant inside each cluster. Its equation must then hold on **all** the field solutions on cluster residues. By linear elimination it is a combination of the displayed generators, including the corresponding affine constant. This proves the reverse inclusion. Equivalently the projected coefficient spaces on sites are the specified cluster spaces with coordinates repeated, followed by the chosen sign changes. Both directions of the coloring equivalences now apply to the actual two languages.

## Protection and an explicit layout rule

At $`\beta=\kappa`$ take 60 ones in ordinary clusters and $`60+13\kappa`$ in $T$. All $`w_i`$ vanish modulo both primes. The legal token placements and all graph words exist. For **any** honest placement the ordinary clusters have exactly 60 ones, and $`W_T=60+h`$ for $`0\le h\le13`$. Thus every ordinary $`w_i`$ vanishes at both primes. The remaining equations imply $`w_T=0`$ at both primes. In the full construction use the distinguished edge's incident vertex and the order-five identity. In the partial construction use the unit row at three and the first of the order-five equations, where two is invertible. Hence

```math
             h+\beta+\kappa=0\pmod{15},\qquad
             \beta=\kappa,\qquad h=13\kappa.
```

This establishes a genuine forced bit independently of colorability. Use the [cubic result](protecting-a-forced-prism-sign-with-three-tensor-indices.md) and [exact regular printer](three-sparse-checks-and-one-changed-sign-in-the-affine-prism.md#recovering-the-entire-one-eighth-delay). A satisfying selection lifts at weight at most $N/8$. Every marked kernel difference costs more than $N/4$. Such a difference actually exists. At the opposite trial keep an honest token placement and fix private bits arbitrarily. Using moving defects on *both* fields gives consistent local laws with odd denominators. Reducing their cubic marginals modulo two supplies the other linear lift. Subtract the honest lift. This use of the local laws does not require a joint Boolean flow.

To make the language independent of extra layout advice, fix the following [canonical check](../experiments/named_direction_check_on_the_prescribed_matrix.py). Use the numbered order of [TernaryLift](../experiments/three_sparse_checks_for_affine_prism_disclosure.py) and [ExactRegular](../experiments/regular_three_check_amplification_of_binary_tensor_triples.py). Take the smallest power of four $`Q\ge64L`$ for $L$ genuine diagonal labels, the first irreducible polynomial in the [public order](../experiments/read_one_integer_from_numbered_syndrome_rows.py), and $B=Q^6$. Old coordinate zero vanishes because of the zero binary form. In the independent check basis give it a unit row and clear this coordinate in every other check and in the offset. This elementary choice preserves both affine sets and the marked value.

1. Below the zero-based marker $p=RB$ lie $R$ consecutive copies of each old coordinate. Find the first missing co-occurrence of an adjacent pair $(j-1,j)$ for $`1\le j\lt p`$. It occurs at $j=R$. Every earlier pair occurs in a copy check. The last copy of coordinate zero has no old incidence since $`R\ge16`$ and its sole use went to the first copy. Its other ties cannot use the next old coordinate. Recover $B=p/R$ and then $Q$.
2. Let $F$ be the minimum column index in the last row. The terminal circulant starts at $F$. Exactly $B/Q$ coordinates were omitted from the triple chains. With $D$ positions before these chains and $c$ copies,
```math
             N=cB+8D,\quad F=D+c(B-B/Q),\quad
             c=\frac{8F-N}{7B-8B/Q}.
```
   Require the exact integer and size checks in the implementation, including $`c=\max(2,\lceil128D/B\rceil)`$.
3. Use the [verified field layout](one-bounded-integer-from-the-numbered-cubic-syndrome.md#what-the-input-determines) for these dimensions at length $Q/64$. This can exceed $L$. Padding every tensor index to that length by zeros leaves the encoded cells identical and the scalar inverse recovers the padded tensor. Extra zero coordinates have trivial zero slices. Substituting zero for them gives the same old affine witnesses and all products involving an extra factor can be set to zero. Extra table vanishing relations restricted to zero are already valid on the old table, with degree no larger than before. For a shortened scope use its full table degree if necessary. Hence the projection argument is unchanged.

The reduction has polynomial written size. The total number of signals and links is linear in the number of graph edges. All torus and token alphabet sizes within a part or cluster are bounded. The cubic encoder, check elimination and final repetitions have polynomial cost in $L$. All the displayed checks have polynomial cost in the explicit matrix length. On inputs outside the constructed family the canonical rule merely defines which verified layout to use for the two languages. It gives no reconstruction promise on arbitrary reorderings.

## Why every qualifying row helps here

Every selected cluster is taken in its entirety with one polarity relative to its underlying demand count. In particular the distinguished cluster occurs. In the partial construction this follows from $`t\ne0`$. Let $a$ be its coefficient in the underlying orientation, and let $g$ be the number of selected clusters. The [two real bounds](one-signed-count-among-crossed-modular-relations.md#both-marker-trials) put the signed integer $V$ in $`[60g,60g+13]`$. Use directions only for selected sites. Their squared-length slack on either side is at most $`62|I|/(2(L+1)^2)<1`$.

Ordinary clusters contain 120 sites and the distinguished one contains 133. Thus the row residues, after correcting every complemented term, are

```math
              V\equiv -a(\beta+\kappa)+13[a=-1]\pmod q
              \quad(q=3,5).
```

Consequently at the wrong trial the residue class is fourteen modulo fifteen for **either** $a$. The lower endpoint is divisible by fifteen. This one integer rejects the trial.

The NP reductions hold for either fixed choice of $`\kappa`$ and for either trial. A deterministic polynomial procedure returning one qualifying row whenever one exists, with a polynomial clock on all inputs, would decide three-colorability by checking its reply. A quantum procedure with inverse-polynomial success on positive instances and the same clock would put SAT in BQP by repetition and verification. Under the external premise P = BQP that *additional* algorithm would imply P = NP. No such algorithm is established.

## Reading the bit by a different polynomial test

The [cluster reader](../experiments/cluster_counts_before_a_common_signed_row.py) uses the old verified layouts. It tries the [two untyped proposals](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md) and all stride-two intervals. In particular the consecutive true-label tuple is available without advice. At each tuple group columns by simultaneous equality up to **one common sign** in both fields. For each group $C$ normalize to its first column. Write $`U_C`$ for the sum of its positive bits and its complemented negative bits. The corresponding linear term in any projected row is the representative coefficient times $`U_C`$ minus that coefficient times the number of complemented sites. This works also for zero columns.

Independently test every possible $`U_C`$ by adjoining its integer equation to the real Gram screen. Keep every integer for which the screen passes. If the product of the resulting list sizes exceeds $`|I|+1`$, leave the tuple inconclusive. Otherwise try every vector of totals against **all** the rewritten equations simultaneously. If none works reject the trial. An actual short word supplies its own vector. This uses at most $`2|I|`$ separate real tests for a tuple, then polynomial arithmetic, including on inputs where many count choices remain.

On both constructions the nonzero column classes in the order-five matrix are exactly the separate clusters, up to the site flips. In the full case use the identity. In the partial case the columns are twice distinct unit vectors and sums of the distinguished unit with individual other units. None coincide up to sign across clusters. Within each cluster the order-three columns respect the same signed identifications. The real tests leave at most one integer in each ordinary group and at most fourteen in the distinguished group. A whole-group reversal changes the count to its complement, preserving these intervals. The joint substitution now forces the marker exactly as in the protection proof. The reader succeeds even on the uncolorable inputs with **no** qualifying signed row.

## Checks and boundaries

* [Printed trials](../experiments/check_tensions_and_integer_lists_on_the_numbered_clusters.py), 28df9076. Verified seven fresh torus templates by sparse elimination from their signed ternaries, then substituted the actual repeated literals and private links. Enumerated compressed row spaces, verified the successful signed rows back on the original tuple and evaluated all eight honest Boolean words on their printed ternaries. The numerical interval uses the two 60-token bounds on each checked cluster, with the sign class compared against the printer. The real tests on the full tables are justified by the proof. The older connected-column test declines on every displayed system. The separate coloring check covers all 1,094 labelled graphs with at least one edge on two through five vertices.

| Graph and request | Sites | Projected ranks at three and five | Rows answering the request | Ternaries scored per signing |
|---|---:|---:|---:|---:|
| Triangle, full | 373 | 2 and 3 | 2 | 1,933,720 |
| Triangle, partial | 853 | 6 and 4 | 4 | 4,929,780 |
| Four-clique, full | 733 | 3 and 6 | 0 | 3,775,660 |
| Four-clique, partial | 1,573 | 10 and 7 | 0 | 9,087,420 |

* [Cluster controls](../experiments/check_cluster_counts_on_a_numbered_prescribed_matrix.py), 28df9076. Checked 8,176 small assignments, 72 unrestricted list tests including 60 over the cap, eight complete 1,130,296-row miniature calls and two invalid controls.
* [Layout control](../experiments/check_finding_the_tensor_scale_from_the_prescribed_rows.py), d2cb4ac1. Streamed all 69,427,256 rows of a reduced $Q=4$ layout with $`p=69{,}632`$, obtaining $R=17$, $`c=15{,}953`$ and $`D=510{,}471`$. The 4,096-cell transform also passed zero extension on each index. This tests the numbering and the inverse alone. The actual language starts at $Q=64$. No large regular matrix for the graph inputs was expanded.
* [ClusterTensionSigns.lean](../lean/ClusterTensionSigns.lean), f1f31e3c. Under Lean 4.19 run `lean --trust=0 -DwarningAsError=true ClusterTensionSigns.lean`. The checks `coupled`, `fullIff`, `rowIff` and `marker` use at most `propext`, `Classical.choice` and `Quot.sound`. The printed realization and transfer to the completed projection are mathematical arguments. The Python checks ran under `python3 -Bu` with NumPy from signed archives.

The reduction prices coefficients used at most once on these named sites. It does not rule out repeated terms, other supports including private variables, or arbitrary algorithms for finding a useful bounded count.
