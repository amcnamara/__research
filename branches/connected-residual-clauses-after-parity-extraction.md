# Connected residual clauses after parity extraction

Solving every visible XOR packet and drawing uniformly on its solution space can miss the strict old-word verifier exponentially often on connected proper YES formulas of occurrence eight. Even the rule that chooses the **best conditional mean over all affine parity pins** can deterministically miss on a connected bounded-occurrence family with three free bits per cell. Both obstructions concern literal original loss. The clauses on the examples also give exact direct draws conditioned on passing. [Extraction, conditional means and the positive degree-eight test](native-loss-after-extracting-ternary-xor-packets.md)

In the following cyclic constructions take \(n\ge3\). A seven-clause triple means one proper clause forbidding each corner other than \(000\). It contains one visible parity-zero packet and three residual sign patterns. A complementary pair on a scope \((p,q,s)\), for any chosen corner of \(p,q\), prints both signs of \(s\) with those same first two signs. Its exact loss on every old assignment is one when that pair corner occurs and zero otherwise. The formulas have distinct rows, every site occurs in an extracted packet, and the all-zero old word is perfect. Signed gauges, site renamings and row or literal permutations preserve all native losses. A complete gap frontend may retain these recognizable satisfiable families and apply its usual reduction on the remaining inputs.

## Uniform completion already fails at degree eight

Use seven clauses on each disjoint triple \((a_i,b_i,c_i)\) and one connector \((\neg a_i,\neg b_i,c_{i+1})\) per cell. All three sites have old occurrence eight. The connectors join the incidence graph in a cycle. The only extracted equations are \(c_i=a_i+b_i\) over \(\mathbb F_2\). The pairs \(s_i=(a_i,b_i)\) are independent and uniform. There are \(m=8n\) rows and the exact old loss is
\[
 V=\sum_i {\bf1}_{s_i\ne00}
    +\sum_i{\bf1}_{s_i=11}{\bf1}_{s_{i+1}\in\{00,11\}} .
\]
Its mean is \(7n/8\). A pass requires the first sum to be below \(n/2\). The binomial tilt at \(1/3\) gives \(\Pr[V<m/16]\le(\sqrt3/2)^n\). The rank-two false corners on the seven-clause scopes explain why the degree-eight full-rank guarantee does not apply. The exact native histogram, including the connectors, has generating polynomial \({\rm tr}\,T(t)^n\), where \(T_{s,s'}(t)=t^{[s\ne00]+[s=11][s'\in\{00,11\}]}\). Four-state coefficient propagation computes it in polynomial time. The one missing corner in each seven-clause group gives a perfect assignment directly from scrambled clauses.

## A strict wrong choice in an ordinary site order

Keep the seven-clause triples. For each cell print two complementary pairs, one at \((b_i,c_i)=(1,1)\) using \(a_{i+1}\) as the third site, and one at \((a_i,c_i)=(0,1)\) using \(b_{i+1}\). Each site now occurs eleven times, and \(m=11n\). Each cross scope contains just two patterns. On the extracted parity equation both pairs penalize precisely \(s_i=01\). Thus the cell loss at \(00,01,10,11\) is respectively \(0,3,1,1\), independently across cells. In any site order that visits \(a_i\) before \(b_i,c_i\) in each cell, the conditional means at the first choice are \(3/2\) for zero and \(1\) for one, apart from a common exterior term. Ordinary conditional expectation strictly chooses \(a_i=1\) in every cell and finishes at \(V=n>11n/16\). This addresses the specified order. Choosing the most informative parity recovers a minimum on every independent two-bit component, as proved below.

The exact uniform passing probability is the sum of coefficients of \([(1+2t+t^3)/4]^n\) at degrees below \(11n/16\). It is bounded by \([2^{11/16}(17/32)]^n<.86^n\) using \(t=1/2\).

## Greedy choice of any parity fails with three free bits

Cell \(i\) has sites \(x,u,v,w,t_u,t_v,t_w\). Print a parity-zero packet on \((u,v,w)\) and seven clauses on each of \((x,\ell,t_\ell)\) for \(\ell=u,v,w\). For each ordered choice of \(\ell\) at this cell and \(\eta\in\{u,v,w\}\) at the next, print a complementary pair penalizing \((x,\ell)=(0,1)\) with third site \(\eta\). This gives 43 distinct proper clauses per cell. The head occurs 39 times, each \(\ell\) occurs 23 times and each \(t_\ell\) occurs seven times. The printed cross pairs connect the cells. Extracting every visible packet gives exactly \(w=u+v,\ t_\ell=x+\ell\) in each cell. There are \(3n\) independent fair parameters.

When \(x=1\), each of the three seven-clause scopes pays one and every cross pair passes. At \(x=0\), each nonzero \(\ell\) costs one on its local seven clauses plus three from the cross pairs. Precisely two of \(u,v,w\) are nonzero when \((u,v)\ne00\). The resulting table is

| Condition on the cell | Number of parameter words | Native loss |
| --- | ---: | ---: |
| \(x=0,\ (u,v)=00\) | 1 | 0 |
| \(x=0,\ (u,v)\ne00\) | 3 | 8 |
| \(x=1\) | 4 | 3 |

The mean is \(9/2\). Its Walsh coefficient at \(x\) is \(+3/2\), and each of the other six nonconstant coefficients is \(-1\). The total loss is a sum on independent cells, so all mixed coefficients vanish. The largest absolute coefficient always fixes \(x=1\) in an untouched cell. That cell then has constant loss three and disappears from further decisions. Induction gives \(V=3n>43n/16\) for **every** tie rule and every affine parametrization. The ordinary one-step decrease in conditional expectation is maximal at every such choice.

For the uniform draw put \(G(t)=(1+4t^3+3t^8)/8\). The exact strict passing probability \(p_n=\sum_{j<43n/16}[t^j]G(t)^n\) satisfies \(p_n\le[G(3/4)(3/4)^{-43/16}]^n<.81^n\). Here \(G(3/4)=195811/524288\). The expected number of independent verifier trials is exactly \(1/p_n\). At \(n=128\) the exact coefficient sums give \(8.89\times10^{-11}\) on the eleven-clause construction and \(5.60\times10^{-14}\) on this one.

On the unguarded 24-copy physical XOR path under the compatible affine observations, the conditional probability of a verified old word on YES is at least \(1-2^{-19m}\) at every original strength and order. If a proposal selects from at most \(L\) candidates with uniform affine marginals, and uses a separate generator with probability at most \(\eta\), even arbitrary microscopic completion gives \(C_{\rm full}\ge (1-2^{-19m})^2/\min(1,Lp_n+\eta)\). This follows by the union bound and Cauchy–Schwarz on the compatible passing event. Restricting the proposal entirely to the extracted equations also omits positive physical atoms outside them. The event bound applies even after adding full support. [Physical weight and verifier](sat-from-affine-observations-on-the-physical-xor-path.md#seven-syndromes-encode-one-clause)

## Exact counting and drawing from small independent components

Compute the sparse Walsh expansion of \(8V\) from the printed residual rows. Choose an independent basis from its nonzero directions. Express each active direction in this basis and join all the basis entries in its support. The connected components span a direct sum, and every term uses one component. The basis characters are jointly independent fair signs under the uniform affine law. If the active directions already partition into independent groups of rank at most \(d\), a basis selected from them restricts to a basis in each group. The recovered components then have rank at most \(d\), independently of the original coordinates.

Enumerate the \(2^{d_i}\) assignments of character values in each recovered component \(i\) to obtain its signed score table. All entries in one table differ by multiples of eight, since changing that component alone changes the total integer loss. Move every local minimum into the constant and divide by eight. This gives the true minimum plus a sum of independent nonnegative integer costs. A suffix convolution counts the assignments of each remaining total. All such costs lie between zero and \(m\), and the counts use polynomially many bits. If the affine dimension is \(D\), each full character assignment has \(2^{D-\sum_i d_i}\) original preimages.

The entire histogram and exact uniform draw subject to any nonempty strict cutoff take polynomial bit time when \(\max_i d_i=O(\log m)\), with expected polynomial time for the random bits. Choose a passing total proportional to its count. Select each component assignment proportional to the suffix count of its remaining cost, then draw uniformly from the linear equations fixing all selected characters. This also returns a perfect word on any YES in the class. For the weight \(q^V\), \(q>0\) rational, the local factors are \(q\) raised to the tabulated costs, and the partition sum and independent draws are exact. The two- and three-bit constructions have component ranks two and three on the extracted space. On all original bits the complementary pairs still sum to local functions, giving ranks at most three and seven. Applying the same algorithm on all old assignments with \(q=r_b^4\), then using the seven-syndrome encoder, gives the complete positive unguarded homogeneous reference and its mass after restoring the known common factor. A uniform verified draw instead gives the indicated conditional law on the extracted space.

For component ranks at most two, greedy choice of the largest absolute Walsh coefficient finds the exact minimum. In a two-bit component the three nonzero characters provide all three partitions of its four values into unordered pairs. The best available halfspace therefore contains two values with minimum possible sum, including a minimum. A further one-bit decision can retain a minimum. In a direct sum, any selected direction with largest absolute coefficient is also best in its own component, and each restriction leaves the other terms fixed. This proves the assertion for all ties. The project supervisor supplied the two-bit partition observation and independently checked the three-bit coefficient table.

The checker exercises the literal encoder, permuted and gauged rows, all three-bit affine reparametrizations, coefficient tables, exact histograms, and direct draws. [Component counter and samplers](../experiments/sampling_separable_native_loss.py) · [Literal checks and reproducer](../experiments/check_native_loss_components.py)

    python3 -B experiments/check_native_loss_components.py
