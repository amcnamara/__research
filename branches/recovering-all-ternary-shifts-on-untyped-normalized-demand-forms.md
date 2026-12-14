# Recovering every ternary check without a packet index

**The unpinned binary diagonal gives the whole printed ternary system on the named sites and marker.** This holds for arbitrary growing check matrices in the [Dense printer](../experiments/dense_checks_on_numbered_demand_intervals.py). Neither a row space over three nor order information about terminals, links or packets is needed. The output includes affine offsets. It is the result of projecting the printed ternary conservation equations, with no claim that stronger tests cannot impose further restrictions.

Use the [true normalized layout and visible marker](recovering-the-relative-site-indexing-of-two-numbered-common-zero-kernels.md#promise-and-output). Give the [reader](../experiments/ternary_conservation_from_untyped_diagonal_planes.py) the unpinned diagonal multiset with a common affine parametrization. Bit zero in a mask is the constant. The forms can be numbered in any order. The normalization already uses the true conflicts. Use all literal and record copies. The proof does not grant invariance under arbitrary restrictions of the parameter space.

## From the unordered forms to individual vertices

Record the multiplicities of a form and its translate by one. Write $`\mathcal{U}`$ for the set of nonconstant forms with no such translate. Use the [mated list](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#which-forms-have-visible-complements), with the [switches inside each pool](recovering-the-relative-site-indexing-of-two-numbered-common-zero-kernels.md#a-walk-with-three-affine-forms-at-a-time). Ternary tags have ordered counts five and one, or fourteen and three at the collapsed ends of a fixed ternary shift. Marker, site and free link counts on each side are four, 61 and two respectively. These events remain distinct since the local laws may vary a site left unused by the injections, and may vary the marker and free links independently.

Take each tag $X$ and every split into three distinct members of $`\mathcal{U}`$ of multiplicity at least twelve,

```math
                      X=P+Q+R .
```

Here and throughout the incidence tests addition is binary. Connect the three points to each other, recording $X$ as a label on this line. The [three-point covering proof](recovering-packet-connectivity-when-both-signed-incidence-profiles-agree.md#a-ternary-line-has-three-repeated-points) applies also to a collapsed tag. It has the same mass and the same incident line in each local plane. The local 37-clause calculation gives every true line and its incident points. On a fixed honest choice of controls, varying just this packet, every displayed split is a disjoint cover by three points of the packet. Such a choice exists here. Use count $`60+13\kappa`$ per pool at marker $`\kappa`$. Each term of length 135 then sums to a multiple of fifteen in either polarity. The links and the packet flows can be filled in turn.

We need **exact vertex membership**, stronger than remaining inside a packet. Each covering point forces the tag on the physical edge. A nonincident vertex cannot do that. Removing that vertex and then one nonincident edge leaves the cubic torus connected, so any star reading and any color on that edge extend by solving the remaining flow. If two points belong to opposite endpoints of the edge, both prescribe the same color in the current coordinates. They can occur together since deleting both vertices leaves a connected graph. This contradicts disjointness. These connectivity facts are the ones in the [two-owner law](finding-the-shared-demand-support-after-the-numbered-labels-are-shuffled.md#why-extra-binary-consequences-are-safe).

Consequently the three points give one entire line at a single vertex. Their sum in the normalized space is that vertex's actual tag by the local plane identity. Even at a variable comparison the conclusion holds on the **unpinned** space. The opposite endpoint might name this same color for a fixed honest choice, but cannot do so identically when the control varies. At a fixed comparison the equality contracts the two alphabets by the correct rotation.

Each component on points now has nine points, with nine lines in three parallel classes. Lines in the same class are disjoint. Lines from different classes intersect once. The resulting three triples of tags are the incident alphabets. Two triples with the same tag names are a common alphabet. The only alphabets seen just once are the ends of varying comparisons.

## Matching the two ends of every varying shift

For either side $t$ of a control consider distinct exposed tags $`X,Y`$. Try both orders. A match requires

```math
\begin{aligned}
 X &= U+F,\qquad Y=R+S,\\[0pt]
 U,F,R,S,R+t,S+1+t &\in \mathcal{U},\qquad
 2\le\mathop{\mathrm{mult}}\nolimits(U),\mathop{\mathrm{mult}}\nolimits(F)\le4,\\[0pt]
 Z&=U+R,\qquad Z\in\mathcal{U}\cup\{0\},\qquad Z+t\notin\mathcal{U}.
\end{aligned}
```

The last test is essential for the legal-word restriction below. It distinguishes equality from the two unequal colors whose union is an active miss.

For a genuine match take $X$ on the ordinary side and $Y$ on the shifted side. Split each by the two halves with $`U,R`$ active at $t$. The [normalized pair identities](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#distinguishing-the-two-sides-of-a-varying-shift) give these four pieces as actual records. Each ordinary half has at least two copies. On the active side the hit and the inactive comparison's separate hit supply them. At most four copies can represent that singleton by the conditional color laws. They come from that hit, the corresponding two inactive single hits and at most one inactive joint miss of two colors. The discrepancy $Z$ between the two readings is itself a record. It is semantically empty, and may vanish identically. Its translate by $t$ would read the control alone. No unmated event does this.

Conversely use the [two-half argument](reading-the-two-common-zero-exchanges-through-normalized-diagonal-forms.md#separating-the-primes-and-orienting-a-sum). The forms $`R,S`$ are necessarily singleton portions of $Y$ on the specified halves. To see the corresponding assertion for $`U,F`$, freeze the controls and injections. The conditional binary means of repeated unmated events are zero for an empty event, one for a nonempty unconditional event, and the active half for a comparison. A two-of-three active miss occurs just once. Token remainders occur just once as well. The means sum to one. An empty term would make the other a globally visible one-edge singleton, impossible among unmated events. Thus $`U,F`$ select opposite halves of the comparison for $X$, with their order yet unknown.

Distinct edges active together give $Z$ probability $`4/9`$ by independence, outside the [conditional mass list](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md#distinguishing-the-two-sides-of-a-varying-shift). If the portions use opposite halves of one control, $Z$ is a single-edge event of probability $`1/3`$ on each setting. A ternary no-hit vertex event has this probability but varies along a line, hence cannot equal that singleton. All other possible unmated events are excluded by their conditional sizes or their empty side. We are left with the same edge and the same half.

Two distinct colors there give probability $`2/3`$ on the active half and zero otherwise. The only possible unmated label for $Z$ is the active miss on this edge for the remaining shifted tag. Its translate by $t$ **is** the inactive single hit displayed by the other comparison, an exact affine identity even with surviving discrepancies. This contradicts the last test. Thus every accepted pair matches, and the tags are from different ends. Store each unordered pair once.

## Projection and verification

Number the colors of each alphabet arbitrarily in the field of order three. Every permutation is affine. For each vertex the nine point readings determine the unique normalized equation

```math
                  x+a y+b z+c=0,\qquad ab\ne0 .
```

The six match readings of two alphabets and their bit also give this form, with $z$ the selected control. The permutations on the two settings are disjoint, hence have a common nonzero slope and different intercepts. [TwoAnonymousTernaryPermutations](../lean/TwoAnonymousTernaryPermutations.lean) checks both facts at trust zero in Lean 4.19.0. The coefficients can be found by trying twelve tuples per equation.

The assembled system differs from the original color equations by invertible affine coordinate changes, row scalings and contractions of fixed identifications. Eliminating colors yields the packet sums by connected flow conservation. Eliminating the link bits over the field yields exactly the original check rows on the common site bits and marker. Indeed the three links at each join contribute opposite coefficients to the adjacent sums and a total constant of three. A signature over actual labels is obtained by replacing each even form by the selected numbered event or its complement and fixing the requested marker value. This preserves the charge even if the first observed copy is a record.

The searches are polynomial in the displayed bit length. Direct enumeration of line splits and comparison witnesses uses a fixed number of form indices. All subsequent operations are graph searches and finite-field elimination. The optional compiled pair join filters by 64 low bits and rechecks every candidate in full. The direct enumeration applies at arbitrary sizes.

The [replay](../experiments/check_shifted_ternary_planes_without_a_packet_index.py) checks the 167-label normalized gate and its projection to the six legal words. There are 43 and 28 distinct forms respectively. Both give the three correct unordered matches on each side. Dropping the final translate test admits all fifteen pairs on each side of the second image.

The first printed control includes every diagonal label of one pool on an affine restriction. Its 4,889,162 entries have 836,684 distinct forms. All 800 ternary vertices, 1,352 alphabets and 152 variable shifts are recovered in the presence of the quinary and token records. Both marker substitutions give the same rank-one affine span as the printed packet sums. The second control keeps the ternary tori and the external control multiplicities of a two-pool source with opposite term signs and a fixed shift in an interior packet. This gives 457,196 entries, 2,200 planes, 3,756 alphabets, 456 shifts and the correct rank-two affine spans on both trials. The checks compare both inclusions by rank after adjoining the constant column.

```sh
c++ -O3 -std=c++17 experiments/join_two_binary_pairs_for_a_charge_partition.cpp -o /tmp/ternary_join
PYTHONPATH=experiments python3 experiments/check_shifted_ternary_planes_without_a_packet_index.py /tmp/ternary_join
lean +leanprover/lean4:v4.19.0 --trust=0 -DwarningAsError=true lean/TwoAnonymousTernaryPermutations.lean
```

The large examples use random linear restrictions, as in the [earlier numerical test](testing-what-normalized-diagonals-preserve-with-all-conflict-edges-erased.md). They do not materialize the global tensor. The full-image argument is mathematical. A quinary permutation need not be affine. Acquisition at five and the cost of solving arbitrary joint kernels remain separate questions.
