# How long a coherent prism can delay choosing its answer

## The interface

There are \(B\) independently addressable signs on a fixed numbered SAT host. A classical file \(w\) sets their bits. A call maps \(|i,b\rangle\) to \(|i,b\oplus w_i\rangle\), coherently in both registers. Other fields, locations and fixed XOR offsets are public. The bit that the two unobserved names are meant to reveal partitions the allowed files into two nonempty disjoint classes \(D_0,D_1\). The classification refers to the target ground sector. Errors of a finite-temperature sample are a separate price.

Fix probability laws \(\mu_h\) supported on \(D_h\). The reference samples once from \(\mu_h\) and then provides that file indefinitely. The simulator gets no class information through call \(t\). At this cut an external classical choice \(h\) becomes available. A private operation followed by further calls must reproduce the reference **for both choices, every adaptive entangled observer and every finite continuation**. The user can stop early. There is no reset or access to the private record. All resources that transmit information across the cut count as private memory, including classical labels unless explicitly free. Fresh independent workspace after the cut is allowed.

The [parity construction](the-cost-of-exposing-a-two-name-prism-from-an-opaque-gate.md) answers this question on one host. Here are the general prices.

* The exact hidden prefix has length \(\lfloor(d-1)/2\rfloor\), where \(d\) is the least degree of a differing Fourier moment. If the two laws can be chosen, replace \(d\) by the real threshold degree on the promise.
* At an attainable cut the minimum retained dimension is the rank of the common history Gram matrix. Even with an uncharged classical record, at least \(2t\) qubits are necessary. For \(t>0\), equality has a characterization by subcubes with signed copies.
* Rational laws invariant within a fixed number of blocks admit a uniform switch in polynomial time in the ideal rotation model. They also admit polynomial-time compression to the exact no-free-label dimension. Over a fixed universal gate set we give approximation with arbitrary prescribed precision. The example of divisibility by three hides linearly many calls and forbids equality in the free-label bound.

### What is already available

[Beals et al., Lemmas 4.1 and 4.2](https://arxiv.org/pdf/quant-ph/9802049#page=5) bound amplitudes and observation probabilities. [The spin-ring comparison](locally-indistinguishable-spin-rings.md#li-degree-exact-threshold-degree-and-table-query-cost) uses separated cosets. [Sherstov, Theorem 3.3](https://arxiv.org/pdf/0805.2135#page=11) gives the duality for total functions. [Gutoski, Rosmanis and Sikora, Theorem 10](https://arxiv.org/pdf/1704.04033v2#page=7) grant a common private channel for equal strategies. [Bisio et al., Proposition 3 and Theorem 3](https://arxiv.org/pdf/1112.3853#page=5) describe general memory cost with free classical storage by strategy decompositions. These results motivate the criterion. Our implementation needs a simultaneous operation on all sign histories, its conditional record costs and a uniform procedure to synthesize it. For comparison, [Utsumi et al., Theorem 1](https://arxiv.org/pdf/2509.03619v4#page=5) give a general purified-access algorithm whose stated bound depends on inverse minimum singular value or rank and error. The rank here can grow exponentially. We work from count probabilities directly.

## Exact choice after a prefix

For \(S\subseteq[B]\), put \(\chi_S(w)=(-1)^{\sum_{i\in S}w_i}\) and \(M_h(S)=\mathbb E_{\mu_h}\chi_S\). Let \(I_t\) contain all sets of size at most \(t\). Write
\[
 v_S^h=\sum_w\sqrt{\mu_h(w)}\chi_S(w)|w\rangle,\qquad
 G_h[S,T]=M_h(S\triangle T),\quad S,T\in I_t .
\]
Then \(G_h\) is the Gram matrix of these private vectors. Equality \(G_0=G_1\) is precisely agreement of the moments through degree \(2t\). Split any such set into two sets of size at most \(t\).

Necessity uses the two histories in superposition. In the answer Hadamard basis, a minus response at \(i\) acquires phase \((-1)^{w_i}\). A plus response supplies padding. Program the two histories, coherently undo their address registers after each call, and interfere. The plus probability is \((1+G_h[S,T])/2\). No later private action can change a result already sent to the observer. This proves a first nonzero difference, which can be much smaller than constant advantage.

For sufficiency purify the file draw with positive amplitudes, and apply the actual query controlled by the retained file. After each call a term toggles one index of \(S\) or leaves it unchanged. Purifying the caller's operations therefore gives
\[
                 \sum_{S\in I_t} a_S\otimes v_S^h
\]
with the same caller vectors \(a_S\) for both laws. Equality of the Gram matrices gives the well-defined isometry \(v_S^0\mapsto v_S^1\) on the whole span, since the squared norm of every linear combination agrees. Start on law zero. Apply that isometry at the cut for a change to one and otherwise do nothing. Every further operation now acts on the correct joint state. Tracing out the retained label gives the once-sampled file since controlled queries leave each label intact. Earlier stops agree by the smaller common Gram matrices. This also handles class choices conditioned on classical prefix outcomes by applying the identity on the corresponding instrument branches. The operation does not see the caller's state.

For disjoint supports some moment differs by Fourier inversion. This gives the stated length. When optimizing over laws, take the two convex hulls of the character lists through degree \(r\). The hulls intersect exactly when such moment matching is possible. If disjoint, strict separation of compact convex sets gives a sign polynomial of degree at most \(r\) on the promise, with its constant absorbed by the empty character. A sign polynomial conversely precludes matching. This proves the promise version without requiring a total extension, including zero mass on some permitted files.

## What must remain private

Give the caller a uniform superposition of **all** \(S\in I_t\) and query each associated history in superposition. Retain its register untouched. After the cut use fresh classical addresses to read out the entire file. The ideal ensemble in the caller's register, with later outcome \(w\), consists of the subnormalized pure states with mass \(\mu_h(w)\) and vector
\[
             a(w)=|I_t|^{-1/2}\sum_{S\in I_t}\chi_S(w)|S\rangle .
\]
All measurements on this register are available for the test. The pre-choice marginal is \(G_h/|I_t|\).

Suppose the private memory has dimension \(m\). Even if previous operations discarded an environment, write the joint density at the cut as a sum of rank-one terms whose vectors reshape to matrices \(A_\ell\) with \(m\) columns, indexed by the private basis. For one class the later dump is a POVM \(F_w\) on the memory, since the caller sends the same prescribed fresh addresses. Consequently
\[
 \sum_\ell A_\ell F_w^{\mathsf T} A_\ell^\dagger
            =\mu_h(w)a(w)a(w)^\dagger .
\]
For every supported \(w\), all images of \(A_\ell\sqrt{F_w^{\mathsf T}}\) lie on that line, and at least one is nonzero. A single generic linear combination \(A=\sum_\ell c_\ell A_\ell\) is nonzero after multiplication by every indicated square root. Only finitely many proper linear subspaces are excluded. Thus the range of \(A\) contains all these lines and \(m\ge\operatorname{rank}G_h\). This argument charges any retained classical information as well. With unrestricted gates, isometric compression onto the common span and decompression for the selected law attain the bound exactly. With qubits one takes the ceiling of the binary logarithm.

**Free classical memory.** Allow a finite classical record \(s\) transmitted for free. Now the exact minimum quantum dimension is
\[
 \min_{\mu_h=\sum_s p_s\lambda_{sh}}\quad
       \max_{s:p_s>0}\operatorname{rank}G(\lambda_{s0}),
 \qquad G(\lambda_{s0})=G(\lambda_{s1})\text{ for each }s .
\]
The weights \(p_s\) must be common. Indeed the record law for the test just given is fixed before the class choice. Conditional on \(s\), each nonzero later dump contribution still has to be on the same line \(a(w)\), by positivity. Its normalized outcome weights are some \(\lambda_{sh}\). Summing over outcomes gives a marginal independent of \(h\), proving the Gram condition. Apply the matrix argument in each branch. Conversely one may sample the indicated classical component in advance, using the pure implementation there. The necessity uses just one particular experiment, yet the reconstruction works on all experiments. No efficient decomposition algorithm is assumed.

### The least possible branch and its equality case

In one component take a smallest differing character, supported on \(J\) of size \(d'\ge 2t+1\). Restricted to \(J\) the difference of the two distributions is a nonzero multiple of the full parity vector, since every other Fourier coefficient there vanishes. Their union therefore projects onto every corner. Characters of degree at most \(t\) on those axes are independent there. Their average Gram matrix equals the common Gram matrix on these entries. Hence
\[
       m\ \ge\ \sum_{i=0}^t {d'\choose i}
         \ \ge\ \sum_{i=0}^t {2t+1\choose i}=4^t .
\]

Take \(t\ge1\). Equality forces \(d'=2t+1\), and the characters of degree at most \(t\) on \(J\) already span every history function on the union. In particular each extra sign has a unique representation \(g\) of degree at most \(t\) on the full projected cube. It is fixed by the projected corner. For \(|A|\le t-1\), the product \(g\chi_A\) must still have degree at most \(t\). A term on \(S\) of degree \(2\le |S|\le t\) contradicts this by choosing \(t-1\) axes disjoint from \(S\). Multiplication permutes the Fourier coefficients and cannot cancel the resulting high term. A Boolean sign of degree at most one is constant or a signed copy of one axis, by squaring its affine representation and comparing coefficients. Since the two original classes are disjoint, the projected difference now forces the uniform opposite parity halves, possibly exchanging their orientation.

Conversely any such embedding, with each extra sign constant or a signed copy, preserves degree at most \(2t\) under restriction. The parity halves agree on all these moments and the history rank is \(4^t\). Free-label equality is therefore equivalent to a mixture of these embeddings with common component probabilities. Compare [Krotov, Proposition 1](https://arxiv.org/pdf/1811.00015#page=6) on disjoint coordinate groups for affine supports of minimum-volume integer trades. Here the hypothesis is equality in a retained **rank** bound for arbitrary probability weights. We derived the affine support from that equality.

The uniform \(B\)-sign parity file attains \(2t\) qubits for \(2t<B\). Sample \(B-2t-1\) positions fairly into the classical label, and use the two parity halves on the remaining positions with orientation corrected by the sampled parity. If the class instead tests divisibility of the weight by three, no such embedding exists. Set the origin on the divisible side. Along three of the independent axes the weights are \(a+xu+yv+zw\) for integral increments \(x,y,z\), including signed copies. Divisibility at zero and all three pair flips forces \(x+y=x+z=y+z=0\bmod 3\), hence the single flips are divisible too. Thus whenever a positive delay is attainable, this task needs **at least \(2t+1\) qubits even with free classical storage**.

## Synthesis from block counts

Suppose some public sign offsets have been removed and the bits are partitioned into lengths \(n_i\). Take \(K=\prod_i(n_i+1)\). Each class is a union of count layers and each law is supplied by positive rational masses on some of its layers. Within each indicated layer all files are uniform. The construction costs polynomial time in \(B,K\) and the maximum input bit length. A bounded number of blocks gives polynomial \(K\).

To optimize the hidden length on a promised set of entire layers, average any feasible laws over the within-block permutations. This preserves every matching constraint. The moment for specified \(d_i\) distinct one-bits in block \(i\), averaged over a layer \(k\), is
\(\prod_i {k_i\choose d_i}/{n_i\choose d_i}\).
The Boolean monomials and characters span the same filtered spaces by expanding each sign as \(1-2w_i\). Thus \(K\) layer indeterminates per law and at most \(K\) moment comparisons suffice. Rational linear programming tests attainability for each length and a basic solution has polynomial bit length by determinants. Exact zeros on allowed layers are permitted. This step requires the allowed layers to be known.

### The relevant columns in the qubit Schur basis

In a block of \(n\) bits the raising operator \(U\) takes \(|S\rangle\) to the sum of all sets obtained by adding one unused bit. Use orthonormal chains with initial weight \(j\), copy index \(\alpha\) and current weight \(k=j,\ldots,n-j\), with
\[
 U|j,\alpha,k\rangle=\sqrt{(k+1-j)(n-j-k)}\,|j,\alpha,k+1\rangle
\]
and zero at the end. This is the [qubit Clebsch–Gordan recursion of Bacon, Chuang and Harrow, equation (6)](https://arxiv.org/pdf/quant-ph/0407082#page=3), up to basis conventions. For clarity start with the empty chain on zero bits. On appending a bit to a chain of length \(L+1\), number the old positions from zero. At new relative weight \(q=1,\ldots,L\), take the two columns
\[
  c|q,0\rangle+s|q-1,1\rangle,\qquad
  -s|q,0\rangle+c|q-1,1\rangle,\qquad
      s^2=\frac q{L+1},\quad c^2=1-s^2,\quad c,s\ge0 .
\]
The first belongs to the longer chain at position \(q\), the second to the shorter at \(q-1\). The two outer positions stay on the longer chain. Substitution in \(U\otimes I+I\otimes|1\rangle\langle0|\) gives the successive factors \(\sqrt{(q+1)(L+1-q)}\) and \(\sqrt{q(L-q)}\) respectively. These real orthogonal changes form a complete basis. The paths of long or short choices give \(\alpha\), with multiplicity \({n\choose j}-{n\choose j-1}\) by counting chain states at weights \(j\) and \(j-1\).

Consider all history vectors where a character is replaced by the indicator of a subset of \(s\) ones. In layer \(k\) these are the columns of the inclusion matrix \(U^{k-s}/(k-s)!\) for \(k\ge s\), scaled by the square root of the probability per file. For \(k<s\) the inclusion matrix is zero. Change the common column basis in layer \(s\) by that same Schur transform. Along each existing chain the unscaled coefficient at \(k\) is
\[
   {k-j\choose s-j}
      \sqrt{\frac{{n-2j\choose k-j}}{{n-2j\choose s-j}}}.
\]
This follows by multiplying the raising factors. The binomial is zero below \(s\).

Take tensor products of these formulas. Within a common chain tuple \(j,\alpha\), write \(k\) for the vector of legal layer positions. The history columns on law \(h\) span precisely
\[
        \sqrt{W_{h,j}(k)}\,p(k),\qquad
 W_{h,j}(k)=\mu_h(k)\prod_i
       \frac{{n_i-2j_i\choose k_i-j_i}}{{n_i\choose k_i}},\qquad
        \deg p\le t-\sum_i j_i .
\]
Here \(\mu_h(k)\) denotes the total layer mass. The shifted binomial polynomials above are triangular in ordinary monomials. A power beyond the grid degree in any coordinate reduces by the polynomial vanishing on that coordinate's grid. Importantly, the **same** coefficient combinations of history columns give the same \(p\) under either law. All changes of column basis so far are independent of \(h\).

For \(k_i\) between zero and \(n_i\) the binomial ratio, interpreted as zero off the legal chain, equals
\[
    \frac{(k_i)_{j_i}(n_i-k_i)_{j_i}}{(n_i)_{2j_i}}
\]
in falling factorials. Hence the two weighted inner products of any allowed \(p,q\) coincide by moment agreement through \(2t\). The additional factors cost \(2\sum j_i\) degrees. This recovers the common Gram structure in blocks of dimension at most \(K\), regardless of their multiplicities.

### Implementing and compressing the columns

Run ordinary rational orthogonalization in that common form on the ordered monomials. Discard a vector of zero norm, which vanishes under both weighted evaluations. For each surviving polynomial \(p_r\) let \(N_r\) be the squared norm. The two unit columns
\[
           u_{h,r}(k)=p_r(k)\sqrt{W_{h,j}(k)/N_r}
\]
are orthogonal across \(h\) by disjoint supports and across \(r\) by construction. One reflection normal to \((u_{0,r}-u_{1,r})/\sqrt2\) exchanges exactly that pair. Its signed squared amplitudes are rational, since either term vanishes at each layer. Compose over the surviving columns, conditioned only on \(j\), and reverse the basis transform. Every paired history vector, including all its relative phases, is now mapped correctly. The same chain recursion prepares the first prior from the \(j_i=0\) symmetric chains and the superposition with amplitudes \(\sqrt{\mu_0(k)}\).

For a real unit vector with signed squares \(a_\ell\), prepare it from position zero. At step \(\ell>0\) rotate positions \(0,\ell\) with nonnegative cosine and signed squared sine \(a_\ell/(1-\sum_{0<i<\ell}|a_i|)\). Skip zero terms and fix the sign at position zero last. Inverse preparation, a minus phase at zero and preparation realize the reflection. There are at most \(K\) tuples \(j\), \(K\) normals per tuple and \(2K+1\) two-level operations per normal. The chain basis takes \(O(B^3)\) controlled rotations by explicit enumeration of each step, height and weight. Address comparisons, controls and routing each take polynomially many elementary reversible gates. The construction never enumerates the copy labels \(\alpha\) for synthesis.

For compression exchange each \(u_{0,r}\) with a fresh basis label \(r\) on an orthogonal flag. Inverse preparation on the layer side, the single label transposition, and preparation exchange the two states while fixing the orthogonal complement. On the reachable space only the labels and \(j,\alpha\) remain. The flag is constant there. Decode with \(u_{h,r}\) after the choice. For \(r_j\) retained polynomials the exact cut dimension is
\[
                R=\sum_j r_j\prod_i
                     \left({n_i\choose j_i}-{n_i\choose j_i-1}\right).
\]
Index these labels contiguously. For each block the short steps of its path never outnumber its long steps on a prefix. For any height and remaining number of steps, the two successor counts with a given remaining number of short choices sum to the desired count. This finite recursion supplies lexicographic ranking and unranking in polynomial time, using \(O(B+1)\)-bit counts. Use mixed radix for products and cumulative offsets for the \(j\)'s. Reversible computation of both directions clears the original labels. Only \(\lceil\log_2 R\rceil\) qubits need cross the cut.

All the rational data have polynomial bit cost. Before orthogonalization clear denominators of the finite weighted moment system by their product. Monomial values have \(O(1+B\log(B+1))\) bits. Relative to earlier independent monomials each residual is the new monomial minus its projection, given by the linear equations of the earlier Gram matrix. Cramer's rule bounds its reduced coefficients by polynomial-size minors. Computing with reduced fractions, each of the polynomially many terms in a partial sum has polynomial bit length, as do the resulting norms and rotation parameters. There is no charge proportional to the inverse of a small eigenvalue. The [gate compiler](../experiments/delayed_choice_on_symmetric_prism_signs.py) specifies the ideal coefficients exactly. To realize error \(\epsilon\), approximate each of \(G\) elementary gates in operator norm to \(O(\epsilon/G)\), with a sufficiently small constant. Signed square roots of nonnegative rationals can be computed to that precision by integer bisection. Standard fixed-dimensional synthesis, for example [Dawson and Nielsen, Theorem 1](https://arxiv.org/pdf/quant-ph/0505030#page=4), costs polynomial time in the precision bits for a fixed inverse-closed universal gate set. Preserve controlled phases by compiling entire controlled rotations. Telescoping and contraction bound the joint error against every tester. Subsequent ordinary Boolean file calls can use exact reversible logic, so no unbounded sum of new approximation errors is required. Exact equalities and the exact memory lower concern ideal operations.

## A growing example and the obstruction at majority

For a total predicate of weight \(k\), the threshold degree equals the number \(d\) of sign changes between successive weights. Averaging a sign polynomial over permutations preserves strict signs and gives a univariate polynomial of no larger degree by the binomial formula above. Each change forces a distinct root. Placing a root halfway across each change attains the bound. Consequently strict majority offers no hidden call under any two laws, even if the first bias can be tiny.

For the answer \([k\bmod3\ne0]\),
\[
           d=2\lfloor B/3\rfloor+[3\nmid B].
\]
Choose one weight \(k_i\) in increasing order from each of the \(d+1\) successive constant runs. Give it mass proportional to \(1/\prod_{j\ne i}|k_i-k_j|\) in its own class. The signed weights annihilate degrees below \(d\) by comparing leading coefficients in Lagrange interpolation, so the two normalizations agree. Averaging the first-representative choice with every single change of a representative gives positive mass at every allowed weight with polynomial bit length. The hidden length \(\lfloor(d-1)/2\rfloor\) is linear.

For any attainable single-block laws on disjoint weight sets the rank equals \(\sum_{i=0}^t{B\choose i}\). Indeed their signed difference must change sign at least \(2t+1\) times along its nonzero weights, or a separating polynomial would contradict the moment constraints. Removing the outer \(j\) positions on both ends leaves at least \(2(t-j)+1\) changes. Both supports have at least \(t-j+1\) positions left, all with positive chain factor. Polynomial evaluation there is injective through degree \(t-j\). Thus \(r_j=t-j+1\) for \(j\le t\) and summing the multiplicities telescopes. At the maximum MOD3 delay this rank is exponential, even though the compiler works with polynomial lists.

The full MOD3 family has one physical sign per bit. Use the [exact-one compiler](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md) with \(E(z,z,\neg z)\) fixing zero. Store a one-hot triple \(a_r\) indexed cyclically modulo three, starting at \((\neg z,z,z)\). For step \(i\) write
\[
 \begin{split}
 E(s_r,m_r,\neg a_r)&\quad(r=0,1,2),\\
 E(m_0,m_1,\neg u),&\qquad E(u,m_2,\neg(z\oplus w_i)),\\
 E(s_r,m_{r-1},\neg a'_r)&\quad(r=0,1,2).
 \end{split}
\]
The occupied position must either stay or move. The two middle tests force exactly \(w_i\) moves. The last triple uniquely writes the next residue. Use \(E(a'_0,z,y)\) at the last step for the output marker \(y\). Only the polarity at the displayed \(z\oplus w_i\) changes. In the physical compiler this is one bit among the thirty comparison targets for the occurrence. Every file has one extension and the same positive logical lift count. The registered original temperature and repetition give the parent thermal error bound. The deterministic reading of all \(B\) signs distinguishes these ground classes. If used with the [one-mark search gate](the-cost-of-exposing-a-two-name-prism-from-an-opaque-gate.md), a continuing reader therefore satisfies \(p+Bq=\Omega(\sqrt N)\) for any constant whole-interaction distinguishing accuracy better than chance. Splitting exact promised search over the first \(t+1\) replies attains this order up to rounding, since \(t+1=\Theta(B)\) and the choice can occur just before that last reply. A single nonzero moment difference alone would supply no such constant-advantage lower bound.

### Direct integer coefficients for one block

The alternating supports need no enumeration even for an arbitrary nonconstant symmetric truth table \(f(0),\ldots,f(B)\). Put
\[
       P(x)=\prod_{i:f(i)=f(i+1)} (2i+1-2x),\qquad
       L_k={B\choose k}|P(k)|.
\]
Here \(0\le i<B\). The signs of \((-1)^k P(k)\) change exactly at the changes of \(f\). For \(r<d\) the polynomial \(x^rP(x)\) has degree below \(B\), so its alternating binomial sum vanishes by the \(B\)-th finite difference. The total masses on both classes are equal. Normalizing \(L_k\) separately on each class therefore gives another optimal positive pair of laws. The layer masses have \(O(B\log(B+1))\) bits.

For chain \(j\), combine the two inner products. At \(i=k-j\) the combined weights are proportional to
\({B-2j\choose i}|P(i+j)|\).
Through polynomial degree \(t-j\), each separate squared norm equals half the combined one with the same common scale. Start with the constant column. To get the next one multiply the current column by \(i\) and subtract its projections on the current and previous columns. Earlier projections vanish because multiplication by \(i\) is self-adjoint for the combined measure and raises the earlier degree by at most one. Clear denominators and cancel the positive gcd after each step. The primitive integer vector has the sign of the monic orthogonal polynomial, and its bit length is polynomial by the minor bounds above. The normal's signed squares are now the combined weighted squares divided by their sum, with signs determined by the column and the class. This uses \(O(B^3)\) arithmetic operations for all normals and does not require running the orthogonalization on every file.

The [integer implementation](../experiments/integer_reflections_for_delayed_symmetric_prism_answers.py) matched the rational compiler on the **same integer-derived laws** for all 1,004 nonconstant symmetric functions through eight bits. At 120 signs and the MOD3 answer it generated 820 normals in 40 blocks, delaying 39 calls. The largest reduced denominator had 238 bits for the layer probabilities and 1,636 bits for the signed squared amplitudes of the normals. These priors may differ from the single-change interpolation average used in the 36-sign control.

## Two costs on exactly the same physical signs

Use four raw switch bits \(c,a,b,d\) from least to most significant, with output
\[
       H=d\oplus((c\oplus a)\wedge(c\oplus b)).
\]
The [seven exact-one rows](../experiments/check_delayed_choice_on_four_physical_prism_signs.py) write \(c\), then \(c\oplus a\), then use the three-row AND with \(c\oplus b\) as its once-read operand, and finally XOR the output with \(d\). Together with the initial zero row this changes only four individual signs. At \(d=c\) the output is majority of the first three bits. In public offset coordinates \(x=(c,\neg a,\neg b,\neg d)\), the unrestricted output is \(x_4\oplus{\rm NAE}(x_1,x_2,x_3)\), where NAE is one unless its arguments are all equal. Consider three pairs of class laws.

1. Under uniform sampling within each class the fourth sign bias differs by one. There is no hidden call.
2. On weights \(0,1,3,4\) of \(x\), \(H\) equals the MOD3 answer. Put mass \(1/3\) on the one extreme file in each class and \(1/6\) on each of its four other files. This is the alternating interpolation above. One call can be hidden. The next can distinguish the laws. The rank is five. No three-axis signed-copy support avoids weight two. Indeed a constant fourth bit allows weight two, and a copy or negated copy does too. Even with free classical storage five dimensions are necessary.
3. Sample the first three bits with mass \(1/4\) per all-equal triple and \(1/12\) per other triple. Set \(x_4\) to get the required answer. These full-support class laws also hide one call. Choose an unordered pair uniformly among the first three positions. Tie those two and choose their common bit and the remaining bit independently and fairly. Exactly three choices lead to each equal triple and one leads to each unequal triple. Within a choice, NAE is the XOR of the two independent bits. Each component is thus a uniform parity half on three axes with one copied position. Four dimensions suffice and are necessary when the pair label is free. With every record charged, the three tied supports have no common nontrivial affine equation in the four coordinates, so their union has rank five. A second call suffices to detect a difference, since the character on \(x_4\) and two specified triple sites has bias difference of magnitude \(4/3\) by conditioning on the tied pair.

The [memory check](../experiments/check_private_memory_of_delayed_prism_laws.py) enumerated all 1,024 choices of an omitted position and its Boolean function of the remaining three. Exactly 32 representations have one-call rank four. They give three distinct compatible supports on the unrestricted host and none inside the second pair of laws. These are dimension costs for exact file simulation. A noisy read of the two physical names by itself need not enforce them.

Both received numbered layouts have 380 logical spins, repetition 791, and 1,064 observations. Only zero-based targets 510, 600, 930, 960 are programmed. All sixteen settings per layout gave 27,648 logical ground fillings for the correct XOR and none for the opposite XOR. Each word uses 1,053,170 pivots.

| Layout and probe names | Complete rows per word | Raw mask | Sample loss | Repaired loss | XOR before and after |
|---|---:|---:|---:|---:|---:|
| Ordinary 760136, 765015 | 600,306,900 | 0 | 2,875,191 | 201,611 | 0 |
| Ordinary 760136, 765015 | 600,306,900 | 15 | 2,969,320 | 200,029 | 1 |
| Decorated 905085, 986630 | 789,877,500 | 0 | 3,028,751 | 174,823 | 0 |
| Decorated 905085, 986630 | 789,877,500 | 15 | 2,871,342 | 174,032 | 1 |

The strict threshold is \(45P/16\). Two raw draws missed it. All four simultaneous repairs preserved the bundle parities and passed. The repeated scores use the actual recovered banks with distinct private and pivot names. The two four-sign laws with hidden calls agree with the growing construction only in the respective sense just given. The small physical host is not a full MOD3 truth table.

## Verification and scope

The [history check](../experiments/check_symmetric_prism_history_switch.py) compared 21 law pairs, 1,468 Fourier moments, 4,627 exact Gram entries and 163 interleaved continuation calls. The small Schur matrices, composed two-level rotations and complex continuations use numerical tolerances, while the layer weights and compiled gate parameters are rational. The memory check also tested 2,016 ballot paths and compression and both decodings of 87 history columns. At \(B=36\) the MOD3 circuit hides 11 calls with rank 990,134,948. Its 12 chain blocks use 78 normals and 4,630 conditioned two-level operations including zero-position sign changes. The largest signed squared rotation parameter used 3,355 bits in either numerator or denominator. These counts exclude the Schur transform, routing, and precision compilation.

[DelayedPrismMoments.lean](../lean/DelayedPrismMoments.lean), pinned Lean 4.19.0, checks **histories_iff** for finite common-denominator laws and **no_mod_three_parity_face** for arbitrary integral increments. From the lean directory run `lean --trust=0 -DwarningAsError=true DelayedPrismMoments.lean`. Both declarations use propext and Quot.sound. The memory characterization and uniform synthesis are mathematical proofs. This is an obstruction and a construction at the compiler interface. It gives neither a general two-name quantum sampler on ordinary files nor an implication resolving P versus NP.
