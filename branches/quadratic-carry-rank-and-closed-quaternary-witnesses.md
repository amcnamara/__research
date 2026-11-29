# Quadratic carry rank and closed quaternary witnesses

For any connected closed signed addition network, a polynomial-time calculation returns an affine contradiction or a number \(s\) of remaining independent Boolean quadratic equations. If a witness exists, the original fair spanning-tree trial passes with probability at least \(2^{-s-2}\). Exact counting, uniform digit unranking and exact sampling of the named witnesses cost \(2^s\operatorname{poly}(p)\) on \(p\) packets, including an exact zero count. Thus \(s=O(\log p)\) suffices with unrestricted graph width. Independent uniform draws can be passed to the balanced seven-window full sampler with reverse moment one at every fixed retained order. The algorithm uses the received signed source clauses. [Implementation](../experiments/quadratic_root_rank_for_closed_additions.py) · [Spanning-tree normalization](uniform-witnesses-on-closed-quaternary-additions.md) · [Balanced physical completion](completing-uniform-witnesses-on-the-balanced-physical-template.md)

## Extracting the equations

Eliminate an aligned spanning forest with \(h\) components. There are \(m=r-p+h\) free digits for \(r=3p/2\) registers. A full assignment of these digits satisfies the remaining equations exactly when all \(h\) component sums agree with their demands in \(\mathbb Z/4\). It extends uniquely to the forest digits. View the two bits of each free register as independent fair input bits. Each of the 24 permutations of four elements is affine and invertible on \(\mathbb F_2^2\): there are \(4(4-1)(4-2)=24\) such affine bijections. Negating a digit is also one of them. On adding a pair of digit vectors with bit planes \((L,H),(L',H')\), the new planes are \(L+L'\) and \(H+H'+LL'\), with multiplication coordinatewise over \(\mathbb F_2\). This remains valid when a free register occurs twice in the same component. Thus every low residual is affine, and every high residual has degree at most two.

Impose all low equations once. If consistent, their rank \(t\le h\) costs exactly \(2^{-t}\). On the resulting uniform affine space write \(Q(x)\) for the vector of high residuals. Repeat the following reductions on the residual vector and its current affine domain.

1. Take combinations of the output equations whose quadratic parts vanish. Solve the resulting affine system, detecting contradictions and restricting to its uniform solution space. Remove the dependent equations while retaining a complement. New affine equations may appear after restriction.
2. With \(B(u,v)=Q(x+u+v)+Q(x+u)+Q(x+v)+Q(x)\), compute the common radical \(R=\{u:B(u,v)=0\text{ for all }v\}\). For each \(u\in R\) the difference \(L(u)=Q(x+u)+Q(x)\) is independent of \(x\) and linear in \(u\). Split off \(R\) from the domain. On each coset, the \(j=\operatorname{rank}L\) output directions in \(L(R)\) are exactly uniform. Imposing them costs \(2^{-j}\) whenever the output vanishes modulo \(L(R)\). Use that quotient for the remaining equations and store the linear inverse and its kernel for reconstruction.

Each nontrivial step lowers the number of equations or input dimensions. Polar evaluations on pairs of basis vectors give all quadratic coefficients. The procedure ends with \(s\) output equations whose quadratic parts are independent on the remaining space, and with trivial common radical there unless \(s=0\). Write \(j\) for the sum of radical image ranks and \(\ell\) for the sum of affine ranks in the high-equation stages. Since independent conditions or output dimensions have been removed,
\[
                         j+\ell+s\le h .
\]

## The actual tree probability

On a satisfiable input the product of the final \(s\) zero indicators is a nonzero multilinear Boolean polynomial of degree at most \(2s\), after reducing \(x_i^2=x_i\). A nonzero polynomial of degree \(d\) is one on at least a \(2^{-d}\) fraction of the Boolean cube. For \(d>0\) take the difference across a variable in a highest-degree monomial. The difference is one on at least a \(2^{-(d-1)}\) fraction by induction, and each such pair contains an input on which the original is one. Constants give the base case.

Let \(q\) be the probability that the independent free digits pass the entire forest test. Its nonzero value therefore satisfies \(q\ge2^{-t-j-\ell-2s}\). The number of solutions is \(M=4^m q\), while a single global spanning tree has \(4^{r-p+1}\) independent seeds and visits every satisfying register word once. In particular
\[
    \Pr(\text{original tree passes})
       =4^{h-1}q
       \ \ge\ 2^{\,2h-2-t-j-\ell-2s}
       \ \ge\ 2^{-s-2}.
\]
This also gives \(2^{-h-2}\) on every nonempty instance because \(s\le h\). The sharper computed exponent can certify probability one. An affine contradiction is an immediate zero; remaining quadratic infeasibility is detected by the count.

## Exact counts and original-name draws

On the final affine complement of dimension \(d\), the satisfying count is
\[
   2^{-s}\sum_{u\in\mathbb F_2^s}\sum_{x\in\mathbb F_2^d}(-1)^{u\cdot Q(x)}.
\]
Each inner sum is quadratic. Split off a polar pair \(a,b\) with \(B_u(a,b)=1\) and project the other basis vectors onto its orthogonal complement. Each pair contributes \(+2\) or \(-2\), according to its two linear values after the constant is removed. The final radical gives zero for a nontrivial linear character and its full size otherwise. This is the existing polynomial-time binary Gauss sum. The count must also include \(2^{\dim R-j}\) for each stored radical stage. Affine restrictions contribute one representative per final coordinate assignment. [Gauss sum routine](../experiments/frobenius_fiber_contrasts.py)

During unranking, first use the same \(s\) characters on prefixes of the **final complement coordinates**. Restricting these coordinates does not increase the number of sums. Then work backward through the stored radical stages, solve for their prescribed image values and use independent index bits for their kernels. Finally lift all original forest registers and their unique private names. Unused declared names are fair. The displayed count is for register words, so multiplying by two per unused name restores the full named count.

On a connected cubic graph choose two chords outside a common spanning tree. Orient all signed incidences consistently, replace one endpoint of each chord by the low/high swap \(\pi\), and add a shift of two to one vertex. All remaining tree equations cancel in the signed component sum. Two independent digits contribute \(x-\pi(x)\) and \(y-\pi(y)\), each taking \(0,1,3\) with probabilities \(1/2,1/4,1/4\). Their sum equals two exactly one eighth of the time. The low equation has rank one, and the remaining single high quadratic has two nondegenerate variables after deleting its radical. This attains \(2^{-s-2}\) at \(s=1\).

Subdividing every register by the four-packet equality cell preserves this sharp case at growing quotient size, including on split square tori. After the low equations, each cell's high equation is affine: its two boundary digits have equal low frame values, and equality of the two high frame values is affine. Imposing both recovers equality of the original digits since the frame is bijective. The aligned old tree's high-bit directions then change the high residual by the ordinary binary incidence columns of the tree, of rank \(p-1\); they belong to the common radical. Any affine output constraints already imposed remove at most their own rank from that image. Thus at most one quadratic equation survives. The preserved probability \(1/8\) rules out \(s=0\). The implementation works from the shuffled reprint and uses its own affine reduction; the known old projection supplies an independent count. [Subdivision theorem](subdividing-every-register-of-a-closed-addition-network.md) · [Literal counts, unranking and sharp fixtures](../experiments/check_quadratic_root_rank_for_closed_additions.py)
