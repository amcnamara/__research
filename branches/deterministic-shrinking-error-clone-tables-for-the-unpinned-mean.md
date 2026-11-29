# Deterministic shrinking-error clone tables for the unpinned mean

For fixed \(L\ge M^\alpha,\ E/M\le\kappa M^{-\nu}\) with \(\kappa>0,\ \nu\ge0,\ \alpha+2\nu<1\), SAT has a **deterministic polynomial-time reduction** to the all-input \(2^{-22}\) unpinned wrong-row estimator on either registered print. \(M\) counts the actual signed old clauses. \(E\) is the pointwise distance of their loss to its signed permutation average on the indicated clone classes. The reduction can give the algorithm the classes and gauges for free. Together with the exact quadratic reduction it gives deterministic hardness in every strict lower region for estimation. The earlier random matching table also retains the larger original strict-passage gap. [Hidden-class upper bounds and full-gap lift](hidden-population-symmetry-and-the-ordinary-literal-majority.md) · [Exact quadratic lift and physical calibration](two-class-size-thresholds-for-signed-ternary-loss.md)

## Three addresses with controlled pair marginals

Use \(G=\mathbb F_2^{b}\) for positive even \(b\), with \(L=2^b\). In every consecutive pair of bits define \(T(u,v)=(v,u+v)\). Both \(T\) and \(T+I\) are invertible. Let \(S\) be a multiset of \(h\) steps with every nontrivial character bias at most \(\beta\). Print one triple
\[
                       (x,\ x+s,\ x+Ts)\qquad (x\in G,\ s\in S).
\]
Every coordinate is uniform. The three pair differences are \(s,Ts,(I+T)s\), each independent of the first member of its pair because \(x\) was uniform. Their three convolution operators have all nonconstant eigenvalues of absolute value at most \(\beta\). Therefore for two arbitrary sign functions on the corresponding clone groups the discrepancy between the joint product mean and the product of means is at most \(\beta\), by orthogonality and Cauchy–Schwarz. At \(\beta<1\), differences \(s+s'\) generate \(G\) since otherwise some nonzero character would be constant on \(S\). The first two fibers in each logical triangle are consequently connected by the bipartite edges, and every third-fiber name occurs with them.

For a self-contained deterministic step finder set \(q=\lfloor\sqrt{h/(b+1)}\rfloor\ge2\), \(\delta=1/q\). Start one unit weight for each nonzero character \(\chi\) and each sign \(j\in\{-1,1\}\). After choosing \(s\) multiply that weight by \(1+j\delta\chi(s)\). Averaging over all possible next \(s\) preserves the potential given by the total weight, so choose a minimizing \(s\). The final potential is at most \(2(L-1)\). As \(\log(1+y)\ge y-y^2\) for \(|y|\le1/2\), both signs of each accumulated character sum satisfy
\[
 \delta\left|\sum_{s\in S}\chi(s)\right|-h\delta^2\le\log(2L),
 \qquad \max_{\chi\ne1}|\mathbb E_S\chi|\le2/q .
\]
The last inequality uses \(h\ge q^2(b+1)\). Multiplication by \(q\) at each round keeps the weights integral. A Walsh transform evaluates all choices simultaneously with \(O(L\log L)\) additions per round on integers of \(O(h\log(q+1)+\log L)\) bits. Thus \(h=O(\beta^{-2}\log L)\) suffices for a requested bias using only deterministic polynomial work in the printed dimensions. Small-bias probability spaces are established constructions. Here their three invertible projections act on the clone positions, with each opposite pair of original clauses physically printed. [Naor and Naor, SIAM Journal on Computing 1993](https://epubs.siam.org/doi/10.1137/0222053) · [Literal printer and integer step finder](../experiments/small_bias_clone_addresses_for_paired_clauses.py)

## The old optimum and the physical decision

For a source clause \((a,b,c)\), introduce private \(y\), shared reference \(R\), and the two tests \(\mathrm{NAE}(a,b,y),\ \mathrm{NAE}(\neg y,c,R)\). Minimizing over \(y\) at each logical word gives exactly its old loss relative to \(R\). Print every test as two opposite ternary clauses on each of the \(hL\) address triples. Write \(M=4mhL\) for \(m\) original clauses. The logical reference and helper fibers each have \(L\) clones. A monochromatic triangle on spins \(u,v,w\) has indicator \((1+uv+uw+vw)/4\). The pair-marginal bound gives at most \(3\beta/4\) error per triangle per address in normalized units. The exact permutation average evaluates the logical gadget with one independent uniform representative per name. Hence the supremum error and minimum \(v'\) of the printed source satisfy
\[
               E\le (3\beta/8)M,\qquad
               hL v-(3\beta/8)M\le v'\le hL v ,
\]
where \(v\) is the original minimum. Uniform copies of the logical optimum give the upper bound, also achieving zero on every YES.

Start with the connected proper perfect-completeness gap with NO loss at least \(7m/64\), using the fixed slack in the preceding note. The shared reference also connects the logical gadget, and the pair-difference property connects the entire physical source. For \(\beta\le1/128\) the new NO loss is at least
\[
                   \left(7/256-3/1024\right)M>3M/128 .
\]
The calibrated \(2^{-22}\) physical estimator distinguishes zero from this loss on both prints, using the explicit threshold \((4G_0+M/40)/s_0\) with gate count \(G_0\) and parity-row count \(s_0\). The threshold follows from \(s_0\le39920M\) and the established bounds on the true mean. [Logical gadget, YES and NO thresholds](two-class-size-thresholds-for-signed-ternary-loss.md)

Choose fixed integers \(a,c>0\) with \(c/(1+a+c)>\alpha,\ a/(1+a+c)>2\nu\). Use the first power of four at least \(m^c\) for \(L\) and \(h=m^a\). The program's \(\beta=O(\sqrt{\log L/h})\) is eventually at most both \(1/128\) and \((8\kappa/3)M^{-\nu}\). The strict exponent margins absorb the logarithm and the factor of four in \(M\). Finite small inputs can be handled directly. In particular a deterministic estimator on this restriction puts SAT in P, and a bounded-error quantum estimator puts SAT in BQP. Obtaining either estimator on the hard region remains open.

The same table can retain a **maximal three-variable correlation** even when every pair is exactly independent. For the lowest coordinate pair set \((\chi_a,\chi_b,\chi_c)=(\chi_3,\chi_2,\chi_1)\), with masks numbered in binary. On every address their product is identically \(+1\). Under three independent representatives the expectation is zero. Thus the exact degree-two expansion of each paired predicate is essential. The replay checks 1,062 pair characters, all 8,192 sign-function triples at the two smallest tables, 70,176 pure-cubic address identities, 240 mixed gadget words, 352 uniform gadget words and the physical comparison. [Independent replay](../experiments/check_small_bias_clone_addresses_for_paired_clauses.py)

~~~sh
python3 -B experiments/check_small_bias_clone_addresses_for_paired_clauses.py
~~~
