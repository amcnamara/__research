# Local complementation transports affine induced-even readouts

**LC-AFFINE.** For any loopless binary adjacency $A$, let $A'=A*v$ complement the edges among the neighbors of vertex $v$. Write $y=Ax$ and set
$$
        x'=x+(1+y_v)e_v,\qquad y'=A'x'.
$$
At $v$ the pair $(x_v,y_v)$ becomes $(x_v+y_v+1,y_v)$. At a neighbor $i$ its pair becomes $(x_i,y_i+x_i+1)$, by expanding the toggled adjacencies in row $i$. Other pairs are unchanged. Each permutation fixes $(1,1)$ and permutes the other three pairs. This proves an affine bijection on all induced-even words. It is an involution because the neighborhood of $v$ is unchanged. For a target $Px=b$ the transported columns and offset are
$$
        P'_i=P_i+A_{vi}P_v,\qquad b'=b+P_v.
$$
In particular a supplied sequence of local complementations to a solved graph class gives a deterministic reduction with no increase in the number of readouts, and a sequence of bounded length can instead be found by enumeration. This applies to the graphic and cographic fundamental sources in [BC-GRAPH](bipartite-circuit-readouts.md) and reaches nonbipartite graphs as well.

**LC-TWINS.** Create two labelled terminal copies $t_j,t'_j$ of each readout row, both adjacent to the internal vertices on which that row equals one. Initialize the edge $t_jt'_j$ to $b_j$. Other edges between terminals can be set arbitrarily. Under any local complementation at an internal vertex $v$ the twins remain identical on all internal vertices, with their neighborhoods updating exactly as $P'$. Their mutual edge toggles by $P_{jv}^2=P_{jv}$, so it records $b'_j$. Deleting an internal vertex corresponds to setting its word bit to zero. Its local forbidden pair is then automatically avoided, the remaining internal equations simply restrict, and the tracked offset is unchanged.

There exists an induced-even word meeting the readout if and only if local complementations and deletions at internal vertices can eliminate all internals with each designated twin pair nonadjacent. A sequence ending in this graph lifts the empty assignment by reversing local affine maps and extending by zero at each deletion. Conversely given a feasible word, process vertices in any order. If its current coordinate is one, its neighbor parity is zero and one local complementation at that vertex changes the coordinate to zero. Delete the zero coordinate and continue. This completeness proof needs at most one local complementation per eliminated vertex, while soundness allows arbitrary internal local complementations.

**Apex dependency.** For a circle graph on the internal vertices the augmented graph is a $2k$-apex circle graph. The operation in Barabash, Geelen, McCarty, McFarland and Wollan, Corollary 7, permits arbitrary changes of adjacency between apex vertices. Its exact definition on manuscript pages 7–8 preserves each named apex and restricts local complementations and deletions to non-apices. The remaining apex-pair freedom makes the designated twin edges entirely unobservable, so that corollary cannot directly decide LC-TWINS. For instance even a single isolated internal vertex and the zero readout row have opposite decisions for targets zero and one, whereas the two augmented graphs differ only in the twin edge. Additional markers with fixed internal neighborhoods cannot make the initial apex-pair edge visible through subsequent operations on non-apices: updates to apex–internal and internal–internal edges never inspect an apex–apex edge. This restriction is independent of the earlier [doubled triangle obstruction](signed-chord-parities.md) to interpreting an ordinary undirected full immersion as an oriented circulation. [Apex-vertex-minor definition and Corollary 7, arXiv v1, external preprint](https://arxiv.org/pdf/2611.06776)

**Sparse border limitation.** At a cardinality-minimal feasible word of support $S$, the map $P$ is injective on $\ker A[S]$. A nonzero kernel vector of zero readout could be removed from the all-ones word on $S$ while retaining zero neighbor parity on the entire old support. In particular $d=\dim\ker A[S]\le k$. Choose $d$ kernel-coordinate functionals forming a basis of its dual and let $R$ be their vertex indices. Then $A[S]+\operatorname{diag}(\mathbf1_R)$ is nonsingular: testing its kernel equation against $\ker A[S]$ forces every coordinate in $R$ to vanish, and then the tested vector belongs to $\ker A[S]$ and is zero. Its inverse sends $\mathbf1_R$ to the all-ones word since $A[S]\mathbf1=0$. Individual sparse marker coordinates can be realized by pendant chords. However permitting arbitrary diagonal choices during the elimination loses the support condition. For
$$
 A=\begin{pmatrix}0&1\\1&0\end{pmatrix},\quad R=\{1\},
 \quad D=\operatorname{diag}(0,1),
 \qquad (A+D)^{-1}\mathbf1_R=(1,1)^T ,
$$
the result is forbidden. Two independent readouts can demand this particular false word. Thus preserving a sparse source marker and examining its propagated vector alone does not ensure the diagonal used on its support was the required one.

The deterministic [finite checker](../experiments/local_complement_readouts.py) tested 24,786 individual affine transports on 203 graphs. For all 1,624 three-bit target decisions, direct enumeration agreed with elimination on the augmented graph and an actual final check of its twin edges.
