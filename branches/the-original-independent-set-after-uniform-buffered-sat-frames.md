# Original independent sets after a uniform buffered SAT frame

Let \(H\) be any connected loopless cubic planar graph on \(n\) original vertices, with parallel edges permitted. Use the actual three-edge paths and ten ornament vertices per edge of the buffered SAT reduction. Draw the named frame uniformly, grant an exact sample of the *normalized* ordinary reference at this frame, and read the original bits \(T=\{v:x_v=1\}\). Even allowing all interior vertices to be optimized and any subset of \(T\) to be retained, the chance of recovering a maximum independent set of \(H\) is \(\exp(-\Omega(n))\). This holds on the connected hard inputs of the reduction. It also holds for the explicit frame-aware rule \(T=\{v:x_v\mathbin{\mathrm{xor}}z_v=1\}\), where \(z_v\) is the observed field of the original vertex. The result concerns these decoders of a draw. A computation using the entire graph and frame to choose new original vertices has a different success condition. [Prescribed-frame reduction and native numbering](maximum-independent-sets-in-prescribed-buffered-planar-sat-fibers.md)

Write \(N=n+12|E(H)|\), \(q=w^R\), with the registered \(w=524643/134217728\) and \(R=2N+31\). On the expanded cubic graph \(G\), apart from a frame-dependent constant, the exponent of \(q\) is
\[
       -\sum_{v\in G}(1+4z_v)x_v+2\sum_{uv\in E(G)}x_ux_v.
\]
The effective fields are independent fair bits under the uniform named frame. Each logical configuration has the same named multiplicity for that given frame, so all comparisons below sum interior weights within each conditional distribution before averaging over fields.

## A closed neighborhood absent from the sample

Index the path as \(u,a,b,v\). Each of \(a,b\) attaches to the subdivision vertex of a five-vertex ornament. Fix original endpoint bits \(s,t\) and charge their interaction with \(a,b\) to this edge. Charge the original one-vertex fields separately. For one choice of the twelve interior fields put the two path fields high and the ten others low. The four exact minimum edge energies are

| Original endpoint bits | 00 | 01 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: |
| Minimum over 4,096 interiors | −12 | −10 | −10 | −8 |
| Number attaining it | 1 | 1 | 1 | 1 |

A low-field ornament can attain its minimum \(-2\) at either attachment value by selecting the two formerly adjacent vertices of its subdivided edge. The two path sites then strictly prefer one, even when the other path bit and the old neighbor are both selected. Direct enumeration confirms the multiplicities. Thus the addition of either old endpoint raises the edge minimum by two, regardless of the other endpoint. On any interior field pattern, the edge partition ratio for adding an endpoint is at most one by pointwise monotonicity in its incident pair term. If the ground energy rises by at least \(j\), the ratio is also at most \(4096q^j\). The numerator sums at most 4,096 weights and the denominator includes one minimizing weight.

There are additional favorable fields. Let \(i,j\) be each endpoint's *minimum* rise upon addition over the other endpoint's two possible values. Exact counts on the 4,096 fields are

| \(i\backslash j\) | 0 | 1 | 2 |
| --- | ---: | ---: | ---: |
| 0 | 530 | 247 | 1,024 |
| 1 | 247 | 169 | 247 |
| 2 | 1,024 | 247 | 361 |

At an old center and all its neighbors require low old fields. For each of its three incident edges require leaf rise two and require the sum of center rises to be at least two. The event has probability at least
\[
p=\frac{1632^3-1024^3-3\cdot247\cdot1024^2}{16\cdot4096^3}
  =\frac{76171}{33554432}.
\]
With a repeated neighbor there are fewer old field bits to prescribe. At each of these at most four vertices, conditioning on any assignment of all other original spins gives odds of presence at most \(2^{24}q\). Its own field contributes \(q^{-1}\). One edge rising by two, or two edges each rising by one, supply the required factors. The other edge factors are at most one. Integrating over any unrevealed old spins preserves the resulting bound on presence probability. Thus the entire closed neighborhood is absent with conditional probability at least \(s=(1+2^{24}q)^{-4}\), also after conditioning on events on disjoint old neighborhoods.

Greedily pick centers at mutual distance at least three. A radius-two cubic ball has at most ten vertices, so one obtains \(m\ge\lceil n/10\rceil\) disjoint closed neighborhoods. Their field requirements use disjoint variables and edge gadgets. Conditional on all fields, if there are \(K\) triggers, the chance that none is empty is at most \((1-s)^K\). Averaging over the independent triggers gives
\[
             \Pr(T\text{ contains a maximum independent set})\le(1-ps)^m.
\]
An empty closed neighborhood leaves its center undominated by every subset of \(T\). In fact its center can be added to any independent subset. Distinct empty neighborhoods therefore give additive losses in attainable size. The number of empty triggered neighborhoods stochastically dominates \(\mathrm{Bin}(m,ps)\): first expose the independent fields, then expose emptiness successively with conditional probability at least \(s\) on each trigger. A binomial lower-tail bound shows that even allowing \(o(n)\) arbitrary additions to the old set still gives exponentially small success. Every maximum independent set is maximal. The same empty neighborhoods obstruct the displayed XOR rule since their old fields are zero.

With original bits kept at \(T\), the maximum possible extension size is \(5|E(H)|+|T|-e_H(T)\). The two path vertices contribute one except when both old endpoints are present. Deleting one end per internal edge gives \(|T|-e_H(T)\le\alpha(H[T])\). Hence freely repairing every interior bit cannot undo the measured original loss. A sector flip of the physical amplifier affects only buffered centers and leaves these logical spins fixed.

## Other pointwise decoders and the erased comparison

A fixed global lookup \(f(x_v,z_v)\) with a zero in its truth table faces the same obstruction, with a smaller constant. To force \((x,z)=(0,z_0)\) throughout a closed neighborhood, require the specified old fields and margin two at both ends of every edge incident to its vertices. There are at most nine such edges. This event has probability at least \(p_0=(361/4096)^9/16\). Each old vertex receives three rises of two. Even a high field incurs conditional presence odds at most \(2^{36}q\). To force \((1,z_0)\), complement both the spin and field coordinates in the calculation, using the exact simultaneous-reversal symmetry of the conditional loss. Distance-four centers use disjoint field events, with at least \(\lceil n/22\rceil\) centers. For a given nonconstant lookup this gives the upper bound \((1-p_0(1+2^{36}q)^{-4})^{\lceil n/22\rceil}\). A union bound permits choosing the best of the fifteen lookups that ever output zero after seeing the instance and sample. The constant-one lookup returns the whole graph. Selecting a maximum independent subset of that output is the original optimization problem.

Erasing the frame in the Gibbs measure instead gives a tractable planar zero-field comparison. Integrating an ornament gives the same factor at both settings of its attachment by spin reversal. The three-edge path then has equal-endpoint partition \(3q+q^3\) and unequal-endpoint partition \(1+3q^2\). Thus the actual original-spin marginal is proportional to \(Q^{\#\text{uncut old edges}}\), with \(Q=(3q+q^3)/(1+3q^2)\). For example, on any connected cubic bipartite \(H\) the two proper shore cuts attain zero uncut edges, and each shore is a maximum independent set. The erased projection succeeds with probability at least \(1-(2^n-2)Q/2\). Circular ladders with even circumference give connected growing examples where this probability tends to one at the registered scaling, while the uniform-frame projection tends to zero.

## A normalized finite control and original numbered words

Use the cubic two-vertex graph with three parallel edges. Its expansion has 38 distinct logical vertices. For each edge field the checker evaluates the ground energy and multiplicity at each of four endpoint states. Subtracting a common energy and dividing multiplicities by their common factor leaves 64 distinct signatures. The checker combines triples of signatures with their true multinomial weights, then adds the two original fields. For each frame it divides selected ground multiplicities by that frame's own total ground multiplicity. This counts all \(2^{38}\) effective field vectors. The positive-temperature error in any reported probability is at most \(2^{38}q\), since all energies are integral. At the registered \(R=107\) this is below \(6.2\cdot10^{-247}\).

| Output test | Uniform-frame probability at \(R=107\), rounded |
| --- | ---: |
| Original pair itself is a maximum independent set | 0.554288202677 |
| Some subset of the original pair is maximum | 0.777144101339 |
| XOR with the old fields returns a maximum set | 0.193487090400 |

For the literal replay we used \(R=8\) and the same fixed \(w\). Each draw chose fair named buffer bits. The sampler assembled the exact four positive-temperature endpoint weights, normalized them within that named frame, drew every interior conditional, and supplied uniform remaining logical-bundle bits at the selected parities. The checker recovers every named exterior after native completion and rescores its whole printed word. The two layouts have 1,178 pivot stars and 671,460 or 883,500 native clauses. The two sampled ordinary losses were 232 and 300. The microscopic losses were 3,532 and 3,503, both above the native cutoff 3,313.125. The decorated draw nevertheless selected exactly one original vertex, a maximum set on this host. Higher repetition counts in the registered family use the same counted polynomial with the indicated \(q\). [Edge tables, normalized probabilities and literal word replay](../experiments/check_original_vertices_after_uniform_planar_sat_buffer_sampling.py)

A second enumeration reads the actual edge replacement on a simple cubic host and verifies all 67,108,864 field, endpoint and interior prices against the contracted ground tables. Lean 4.19 proves the four high-path-field lower bounds and supplies explicit attaining interior masks. Its declarations `four_free_endpoint_prices` and `physical_interiors_attain` report, respectively, `propext, Quot.sound` and `propext`. [Formal endpoint check](../lean/OriginalVerticesInUniformPlanarFrames.lean)
