# Full sampling cost on a switched loose clause cycle

Take the cyclic clauses \((x_i,x_{i+1},y_i)\), \(n\ge3\), with the bare or decorated five-row printer at \(t=2^{-256}\). The public input gives the geometry and reference signs. Each of \(2n\) hidden variable switches changes every occurrence of its variable. A coherent indexed query returns all three literal signs in a chosen source row. The target \(\pi_\theta\) is the entire native Gibbs word at switch \(\theta\), including every private name and the shared anchor.

For every fixed \(\alpha\) above the entry in the table, a uniform polynomial circuit uses at most \(\lfloor\alpha n\rfloor\) such queries. On every switch its proposal \(Q_\theta\) has reverse second moment \(\sum \pi_\theta^2/Q_\theta=1+e^{-\Omega_\alpha(n)}\). An upper bound on this moment controls the relative variance of the importance weights.

| Public reference | Bare sufficient fraction | Decorated sufficient fraction |
| --- | ---: | ---: |
| All positive up to variable switches | 0.417 | 0.439 |
| Arbitrary known signs | 0.497 | 0.502 |

In particular \(0.43n\) and \(0.45n\) reads suffice on the positive reference. The previously certified total-variation thresholds there are about 0.38728124 and 0.40952582. They give exponential full-moment lower bounds below their respective fixed lower margins. The interval between those lower bounds and the sufficient fractions here remains open. [Earlier whole-row theorem](whole-row-queries-on-a-switched-loose-clause-cycle.md)

## The conditional proposal

Use the fair anchor gauge and the literal private table at anchor zero. Measure bits in the orientation of their first reference occurrence, write \(\sigma_i\) for the disagreement of the two reference occurrences of \(x_i\), and remove other known reference signs by a known bit translation. A private packet at row \(i\) gives exponents \((u_i,v_i,w_i)\in\{0,1,2\}^3\) on its three false literals. If \(p=v_{i-1}\), the weights of \(x_i=0,1\) are proportional to \((t^e,t^f)\), with \((e,f)=(u_i+p,0)\) for \(\sigma_i=0\), or \((u_i,p)\) for \(\sigma_i=1\). The corresponding pair for \(y_i\) is \((t^{w_i},1)\). Conditioned on the private filling, all raw bits are independent. The change \(x,y\mapsto (x,y)\oplus\theta\) preserves the private marginal, also for incompatible public occurrence signs. Draw the actual private filling by the positive three-corner reference transfer, retaining its private registers. Equivalently draw a complete reference word, retain its values on the biased sites and discard its values on the fair ones. The retained biased values give exactly the conditional distribution of translated faces. [Literal fields, reference draw and named outputs](../experiments/signed_row_covers_on_a_loose_clause_cycle.py)

Let \(F\) be the set of biased sites. On a face the values on \(F\) are fixed and every other raw bit is fair. Let \(c(m)\) be the minimum number of rows covering the shared and leaf sites of mask \(m\). Put
```math
 A_F(T)=2^{-|F|}\#\{m\subseteq F:c(m)\le T\}.
```
Prepare the normalized uniform superposition on these masks. Place the known face orientation in the phases. Compute a minimum schedule reversibly, make \(T\) padded row queries in the answer-character basis, and uncompute the schedule. Each hidden switch in the mask now contributes its sign exactly once. Hadamards and measurement give, on the translated face, exactly \(A_F(T)\) times its uniform law. Indeed all surviving mask amplitudes add with the same phase on each such output. The normalization is the square root of the number of surviving masks, and the final Hadamard denominator is \(2^n\).

Mixture over the reference values on \(F\) gives \(Q_\theta(\cdot\mid z)\ge A_F(T)\pi_\theta(\cdot\mid z)\) at every raw word given private filling \(z\). Restore the fair anchor using its known permutation of private sites. Therefore the complete cost is at most \(\mathbb E_\pi[1/A_F(T)]\). Fields in this expectation have their actual interacting distribution around the cycle. The computation below controls exceptionally small returns.

## An inverse return bound from short blocks

Divide the rows into segments of size \(d=16\) in the positive case or \(d=4\) for arbitrary signs. Write \(n=dm+r\), \(0\le r<d\). Permit all last \(r\) rows to be read. In every remaining four-row block charge its first shared mark to its first row. The total of these open cover sizes plus \(r\) can cover every mark, so it bounds the cyclic minimum above. For an open block with fixed forced pattern \(H\) on its eight sites, \(g_H(z)=\mathbb E[z^{c_{\rm open}}]\) uses independent fair mask bits on \(H\). To compute its coefficients start with a virtual omitted predecessor. Given a shared mark \(s_i\) and a leaf mark \(a_i\), omit row \(i\) precisely when \(o_i=(1-a_i)(1-s_i o_{i-1})=1\). This achieves a minimum. A first eligible row can be omitted in an optimal solution by replacing the omission of its successor if necessary, without disturbing earlier choices. Iterate down the path.

The 256 forced patterns give 48 distinct rational polynomials \(g\). Each has positive consecutive coefficients up to its degree and log-concave coefficients, as checked by integer enumeration. Let \(G_{\sigma,h}\) be the three-by-three row weight matrix with incoming state \(p\), outgoing state \(v\), and forced pattern \(h={\bf1}_{e\ne f}+2{\bf1}_{w\ne0}\). Its entries sum the native private multiplicity times \((t^e+t^f)(t^w+1)\), with a common cleared factor. Products and their trace give the physical distribution of any cycle of patterns. In a four-row block write \(W_H=\prod_i G_{\sigma_i,h_i}\). Define
\[
 K(z)=\sum_H W_H\,g_H(z)^{-2},\qquad
 L(z)=\sum_H W_H\,g_H(z)^{-2}\mu_H(z),\qquad
 \mu_H(z)=z g'_H(z)/g_H(z).
\]
Let \(j=d/4\) and \(V(z)=\sum_{\ell=0}^{j-1}K(z)^\ell L(z)K(z)^{j-1-\ell}\). For each printer the integer certificate proves throughout \(0\le z\le1\), entrywise,
\[
                 V(z)\ \le\ d\alpha_0 K(z)^j,
\]
where \(\alpha_0\) is its displayed table entry. For \(j=4\) all four blocks have positive reference. For \(j=1\) each of the sixteen possible reference patterns has its own certificate.

For reproducibility, on an interval \([a,b]\) bound \(1/g(z)^2\) between its values at \(b,a\) and \(\mu(z)\) above by \(\mu(b)\). The latter increases because its log-coordinate derivative equals a variance. Sum with outward-rounded copies of \(W_H\), multiply the lower matrices for the denominator, and use upper matrices for every term of the numerator. All denominators in the certificate are strictly positive. Subdivide until all nine rational comparisons pass. The positive tests used 507 and 626 dyadic intervals. The tests for arbitrary reference signs used 758 and 830 in total. The fixed-point intervals enclose exact literal integer weights, including the \(2^{-256}\) thermal terms. [Executable integer certificate](../experiments/tilted_face_covers_on_a_loose_cycle.py)

Since \(V=-(z/2)(K^j)'\), integration entrywise from \(1\) gives \(K(z)^j\le z^{-2d\alpha_0}K(1)^j\) for \(0<z\le1\). Multiply these inequalities across segments, include the ordinary transfer for the last \(r\) rows, and take the trace. For \(G_F(z)=\prod_{\rm blocks} g_H(z)\) this gives
\[
                      \mathbb E_\pi G_F(z)^{-2}\le z^{-2dm\alpha_0}.
\]
At \(z=1\), \(V(1)/K(1)^j\) entrywise is the conditional mean open cover sum given the two boundary field states. It is at most \(d\alpha_0\). Given all segment boundaries, the actual segments and their independent masks are conditionally independent, with open cover sum in \([0,d]\) per segment. This also holds with the seam closed, by factoring the trace at the specified boundary states. For \(T=\lfloor\alpha n\rfloor\), \(\alpha>\alpha_0\), the cap \(T-r\) exceeds \(dm\alpha_0\) by a fixed linear margin for large \(n\). Hoeffding's inequality for these bounded segment sums gives \(\mathbb E_\pi(1-A_F(T))\le e^{-\Omega_\alpha(n)}\).

To price the reciprocal, fix the fields and let \(S\) have generating polynomial \(G_F\). Its probability sequence is log-concave with consecutive support. Indeed the associated Toeplitz matrices have nonnegative two-by-two minors by adjacent log-concavity, and the convolution is their matrix product, which preserves these minors by Cauchy–Binet. For \(b=T-r\ge1\),
\[
  \Pr(S\le b)^{-1}\le(n+1)\max_{0\le z\le1} z^b/G_F(z).
\]
If some mode is at most \(b\), take \(z=1\). Otherwise \(b\) lies strictly before the first mode. Tilting by the ratio \(\Pr(S=b)/\Pr(S=b+1)\) makes \(b\) a mode, so its tilted mass is at least \(1/(n+1)\). This gives the displayed inequality on undoing the tilt.

There are at most \((n+1)^{48}\) possible lists of multiplicities of the polynomials \(g_H\). Each list determines \(G_F\) and one maximizing \(z\). Sum the nonnegative contribution of each list to the second inverse moment, bounding it by the unconditional expectation at its own maximizing \(z\). For \(b\ge dm\alpha_0\) the transfer bound above gives
\[
 \mathbb E_\pi A_F(T)^{-2}
 \le(n+1)^{50}\sup_{0<z\le1} z^{2b}\mathbb E_\pi G_F(z)^{-2}
 \le(n+1)^{50}.
\]
Finally \(A^{-1}-1=(1-A)/A\). Cauchy–Schwarz and \((1-A)^2\le1-A\) give \(\mathbb E_\pi A_F(T)^{-1}\le1+e^{-\Omega_\alpha(n)}\).

## Uniform cost of the conditional preparation

At any prefix of the mask register, count its completions with \(m\subseteq F\) and \(c(m)\le T\). Sum the omitted-row recursion over its two seam states and keep the integer degree in the number of included rows. Every mask with a resetting row contributes exactly once. The sole nonresetting mask marks all shared sites and no leaves. If permitted by the forced set and the prefix, adjust the count by \((-1)^{n+1}\) at cost \(\lceil n/2\rceil\), since an even seam has two consistent alternations and an odd seam has none. The minimum itself is the cyclic vertex cover in this exceptional case. These prefix counts take polynomial time and \(O(n)\)-bit integers. Preparing each next mask bit with its two child counts as squared branch weights telescopes to the exact uniform state in the ideal rotation model. The row schedule is another two-state integer recursion. All public pre- and postprocessing is polynomial for the fixed printers.

There are \(O(n)\) Boolean sites and printed rows with bounded penalties. Every native word thus has probability at least \(2^{-c n}\) for a printer-dependent constant \(c\). Every \(A_F(T)\) is at least \(4^{-n}\) from the zero mask. Implementing the rational choices and the prefix-controlled rotations to total output error below \(2^{-(c+4)n}\) gives an exponentially small relative change on every target atom. The integer recursions have polynomial bit cost at that precision, and controlled real rotations admit polynomial-size finite-gate approximations there. Query access is still confined to the same padded batch. This gives the stated uniform finite-gate result.

The circuit instruction generator accepts actual public three-sign rows. Its output routine uses the two-child rotation weights, a known diagonal phase, the capped batch of indexed sign calls, and a Hadamard readout. A separate exact finite-state-vector backend exercises this interface. The replay checks 9,388 signed prefix histograms, 16,384 individual measured atoms, 1,920 conditional thermal atoms and 18 complete switched draws. The largest complete draws use seven rows, with 85 names on the bare printer and 106 on the decorated printer. [Circuit instructions and native constructor](../experiments/translated_faces_on_a_loose_cycle.py) · [Independent enumeration and literal rescore](../experiments/check_translated_faces_on_a_loose_cycle.py)

## A probability guarantee for every named word

The same cap also gives a uniform pointwise bound, \(\pi_\theta(x)\le(1+e^{-\Omega_\alpha(n)})Q_\theta(x)\) for every switch and every complete word \(x\). Change only the choice of private filling. Form successive open blocks of four rows, including a final shorter block if needed. Denote by \(B_F\) the probability that the sum of their independent open costs is at most \(T\). Reading all remaining rows in the previous segment proof was a feasible choice, so \(B_F\) is at least that proof's open-cover success probability. Also \(A_F\ge B_F>0\). The estimates for the actual open sums in the proof give \(D=\mathbb E_\pi[1/B_F]=1+e^{-\Omega_\alpha(n)}\).

Give each private word its original probability multiplied by \(1/(D B_F)\). Conditional on it, the original capped output contributes at least \(A_F\) times each target raw probability. After multiplication its joint contribution is at least \(\pi_\theta(x)/D\). At any finite cap this construction gives a computable rational \(D\).

To draw the new private law exactly, label each four-row block by its reduced polynomial coefficients. Pad a shorter final block with unforced sites of zero cost. Its label is again one of the 48 possibilities. For each ordered block and label compute the sum of its physical three-state field matrix over the associated forced patterns. Multiply these block transfers, recording the multiset of labels as an additional suffix index. The root trace at a multiset gives its ordinary field mass. Its polynomial product gives \(B_F\) by summing coefficients through \(T\) and normalizing at one. Select a multiset and seam with weight equal to its diagonal entry divided by \(B_F\). Trace backwards through block labels and boundary states. Within each block sample its forced pattern and internal states by their original transfer weights, then each literal private filling and its biased raw values by their original conditional weights. Applying the same query circuit generates the claimed full law. There are at most \((n+1)^{48}\) multisets and polynomially many bits in all rational sums, also when their denominators differ. The implementation can use the original private draw for the reverse moment or this reweighted draw for pointwise domination. [Exact private-law construction](../experiments/reweighting_loose_cycle_private_fields.py) · [Finite normalizers and named outputs](../experiments/check_reweighted_loose_cycle_private_fields.py)

There is also an envelope using a single scalar tilt in each transfer. This gives a lower-degree polynomial algorithm for the pointwise asymptotic bound when many blocks are present. Write \(G_F\) for the product of all open-block polynomials, including the shorter terminal block. The earlier ratio-of-neighbors argument bounds \(1/B_F\) by \((n+1)z_*^T/G_F(z_*)\) at some \(4^{-n}\le z_*\le1\). Every positive count has probability at least \(4^{-n}\), which bounds the ratio from below. For \(T=0\), the same comparison holds on choosing a positive grid endpoint below the first adjacent ratio, where zero is a tilted mode. Use
\[
        z_j=(n/(n+1))^j,\qquad 0\le j\le 2n(n+1).
\]
The last point lies below \(4^{-n}\). Rounding \(z_*\) down to the grid costs a factor at most \((1+1/n)^T<3\), since \(G_F\) increases. An alternative positive weight is therefore
\[
 L_F=1+3(n+1)(1-B_F)\sum_j z_j^T/G_F(z_j)\ \ge\ 1/B_F.
\]
Its mean is \(1+e^{-\Omega_\alpha(n)}\). Indeed the extra open polynomials from the at most \(r\) residual rows have product at least \(z^r\). Hence \(\mathbb E[z^{2T}/G_F(z)^2]\le1\) at large \(n\) by the same squared transfer inequality. Also \(\mathbb E(1-B_F)^2\le e^{-\Omega_\alpha(n)}\). Apply Cauchy–Schwarz to each of the polynomially many terms.

For a field draw proportional to \(L_F\), the constant branch uses the ordinary reference. For tilt \(z_j\) divide the physical matrix of each local pattern by its \(g_H(z_j)\). Attach the ordinary rational coefficients of \(g_H\) to a cost register, add the costs along the blocks and keep only terminal sums above \(T\). This multiplies the conditional pattern weight by \(1-B_F\). Each branch mass, including its prefactor \(3(n+1)z_j^T\), is a nonnegative rational obtained by a three-state marked transfer, and its backward choices sample the private filling whenever that mass is positive. At most \(O(n^2)\) such transfers are needed, each with \(O(n^2)\) bounded-size rational matrix updates. For a fixed tilt the denominators per block come from a fixed number of local patterns with polynomial bit lengths. Their product over the rows is a common denominator of polynomial bit length. Summing the polynomial number of branch masses preserves polynomial bit cost. The resulting pointwise constant is \(\mathbb E L_F\). The multiset implementation evaluates the specified finite constant \(D\) exactly. Independent replay checked 2,176 cyclic normalizer summands, 144 literal field transitions, 52 scalar tilt tests and 18 complete reweighted draws, including eight-row inputs.
