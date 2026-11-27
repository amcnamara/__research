# A clause-addressed fingerprint of the actual SAT loss

For every proper raw 3SAT formula, one explicit two-layer circuit has cross-layer collision probability affine in the **original number of violated clauses**, with a constant gap between a satisfying word and every word on a gap-NO input. Its contrast attains the sharp local comparison bound for all seven satisfying rows of a ternary clause. Nevertheless, intersecting independently sampled Fourier equations and returning a uniform survivor has exponentially small probability of passing any fixed threshold below \(m/8\), on **every** bounded-occurrence instance, including every YES. The obstruction holds for any fingerprint assembled from separate clause addresses with a collision probability depending only on that clause's pass/fail bit in the specified direction. The word decoder here is the identity on the shared raw bits. [General shift-density extraction](source-period-density.md)

## A circuit on the unmodified raw instance

Give each of \(m\ge1\) ordered clauses \(e\) three distinct sites \(I_e\) and forbidden word \(b_e\in\mathbb F_2^3\). Put \(M=2^{\lceil\log_2 m\rceil}\). The input of a Boolean fingerprint comprises a clause address \(e\) of \(\log_2 M\) bits, a three-bit form \(u\), a layer bit \(j\), and one global source word \(z\). For \(e\) outside the \(m\) clauses or \(u=0\) return zero. Otherwise return
\[
       u\cdot z_{I_e}+j(1+u\cdot b_e).
\]
All arithmetic in the circuit is binary. This is a polynomial-size reversible computation with its workspace uncomputed. Candidate shifts fix both address fields, flip the layer, and translate \(z\) by the candidate raw word \(s\). Writing \(V(s)\) for the number of failed original clauses gives exactly
\[
           C(s)=1-\frac{3m+4V(s)}{8M}.
\]
At an active address, equality requires \(u\cdot(s_{I_e}+b_e)=1\). Four of the seven nonzero forms pass at each satisfying local word, and none passes at the forbidden word. The zero form always collides. Hence every YES has maximum collision \(1-3m/(8M)\), while on a gap-NO with minimum loss at least \(\gamma m\) the maximum falls below the YES value by at least \(\gamma m/(2M)\ge\gamma/4\). Maximizing this correlation over shared translations therefore contains precisely the original minimization task.

For arbitrary functions \(P,Q\) on \(G=\mathbb F_2^k\) into the same finite set, put \(d(s)=\Pr_x[P(x)\ne Q(x+s)]\), \(x\) uniform. For any singled-out shift \(b\),
\[
       \sum_{s\ne b}d(s)\ \ge\ (|G|/2-1)d(b).
\]
Indeed write \(p,q\) for the two marginal output laws. An independent intermediary label with law \((p+q)/2\) and the triangle inequality give
\[
      d(b)\le 2-\tfrac12\sum_y(p_y+q_y)^2
            \le 2(1-\textstyle\sum_y p_yq_y)
            =2\,\mathbb E_s d(s).
\]
Apply this inequality conditionally and average to allow arbitrary common random probe addresses or separate orbits of the local word-translation subgroup. For \(k=3\), some satisfying row thus has defect at least \(3/7\) of the forbidden row's defect. The printed fingerprint attains equality at every satisfying row of every active clause after averaging its form address. Its local good and bad defects are \(3/8,7/8\). Diluting probes with ignored addresses scales both.

## Why the Fourier equations miss every bounded-occurrence YES

Assume each used old site occurs in at most \(D\) clauses and \(g\le1/8-\delta\) for fixed \(\delta>0\). Use any fixed number \(T\) of independent Fourier rows, intersect their homogeneous equations with the candidate shift slice, and return a **uniform raw word** in the intersection, failing when empty. Then
\[
                  \Pr[V(s)\le gm]\le \exp(-\Omega_{\delta,D}(m)).
\]
The bound is uniform over all \(T\). It holds in the following larger class. A common probe address selects a clause with arbitrary weights and may contain additional seed bits. Its shift is fixed at zero. At a selected clause the layer and the three raw coordinates are the only translated inputs affecting the fingerprint. Other independent data may be frozen as part of the probe. The averaged local cross-layer collision must equal \(a_e-\Delta_e\mathbf1[s_{I_e}=b_e]\) with \(\Delta_e\ge0\). Neither \(a_e\) nor \(\Delta_e\) need be constant between clauses. The contrast may even approach zero with the size. Ignored addresses emitting no projected equation are allowed. All these local tables may have been chosen after seeing the entire formula.

After ignoring the Fourier output coordinates for the fixed probe address, the law of a row on layer and old sites is the mixture of the corresponding local row laws. One can trace out the address before applying its Hadamard transform. The claim also follows by computing all character expectations on the candidate coordinates. In the explicit circuit, conditional on a valid clause address and \(u\ne0\), the projected row is zero with probability \(1/2\), and otherwise imposes the protecting parity
\[
                       u\cdot(s_{I_e}+b_e)=1.
\]
For the general case let \(w_{\ell,u}\) be the local probability of row \((\ell,u)\) at one clause, with \(u\) its three raw coefficients. The row imposes \(u\cdot s_{I_e}=\ell\). The cross-layer character expectation is the local collision by the Fourier shift identity. Fourier inversion at every \(u\ne0\) gives
\[
 w_{0,u}-w_{1,u}=-\tfrac{\Delta_e}{8}(-1)^{u\cdot b_e}.
\]
Thus for **each** nonzero \(u\) the probability of its protecting equation exceeds that of its opposite by exactly \(\Delta_e/8\), allowing equality. For \(u=0,\ell=1\) the slice is already inconsistent. Dropping these rows can only create extra nonfailed trials, and dropping zero rows has no effect.

Call a row active when \(u\ne0\). Given its clause of origin and activity, three independent active rows are inconsistent on this single triple with probability at least \(p=28^{-3}\). To see this, let \(r_e=\sum_{u\ne0,\ell}w_{\ell,u}>0\). If \(\Delta_e\ge4r_e/7\), every protecting equation has conditional mass at least \(1/14\). Take three distinct forms \(u,v,u+v\) in that order. The three required right sides on \(s_{I_e}+b_e\) are all one and sum to one. Otherwise the sum over nonzero forms of the smaller of their two equation masses is \((r_e-7\Delta_e/8)/2>r_e/4\). At least one form has both conditional right sides of probability at least \(1/28\), so two opposing rows already suffice.

Conditional on their total number \(L\), the active rows are independent draws from the one-row law conditioned on activity. Mark each by its generating clause, retaining this mark only for the proof. For \(K=\lfloor\delta m/(3D)\rfloor\) split the analysis as follows, for sufficiently large \(m\).

* If \(L<K\), the scopes of the active rows touch at most \(3DL\) clauses counting every clause sharing a site with one of these scopes. Conditional on any consistent rows, all raw bits outside the selected scopes are independent fair bits under the uniform survivor. The clauses disjoint from the selected scopes have expected loss at least \((m-3DL)/8\), exceeding \(gm\) by at least \(\delta m/2\). Their loss alone has a lower-tail bound \(\exp(-\Omega_{\delta,D}(m))\) by bounded differences, since the sum of squared site occurrences is at most \(3Dm\).
* If \(L\ge K\), retain only the first \(K\) active rows. With probability \(1-\exp(-\Omega_{\delta,D}(m))\) they already contradict each other. Write \(N_e\) for their clause counts with arbitrary address probabilities \(\pi_e\). The number of disjoint same-clause triples available is at least \(H/3\) for \(H=\sum_e(N_e-2)_+\), since \(\lfloor k/3\rfloor\ge(k-2)_+/3\). The function \(h(q)=\mathbb E[(\mathrm{Bin}(K,q)-2)_+]\) is convex. For example its second derivative is \(K(K-1)\) times the expectation of the nonnegative second finite difference of \(k\mapsto(k-2)_+\) at \(\mathrm{Bin}(K-2,q)\). Therefore \(\mathbb EH=\sum_e h(\pi_e)\ge m h(1/m)=\Omega_{\delta,D}(m)\), using the probability of exactly three hits in a \(\mathrm{Bin}(K,1/m)\) draw. Changing one address changes \(H\) by at most two, giving an exponentially small lower tail. Given the addresses, pack disjoint triples deterministically by their positions. Row choices in these packs are independent, with inconsistency probability at least \(p\) each. All later equations preserve any earlier contradiction.

The result holds for every \(L\), so the activity rate and the total budget do not enter the exponent. It concerns the uniform-survivor rule, including the density criterion that lower-bounds that rule. A different solver may deliberately choose rows, discard conflicts, or optimize the native score inside the surviving affine space.

## How many local reference tables can a shift selector use?

For explicit constant-size local tables, compare one source table \(P\) with a prescribed list of reference tables \(Q_j\). A local shift \(s\) is accepted when \(P(x+s)=Q_j(x)\) for all \(x\) for **some** listed \(j\). Every nonempty set for a single \(j\) is one coset of the same translation stabilizer of \(P\). Over the binary field the union of two cosets of the same subspace is affine, including coinciding cosets. Thus even with arbitrary overlap of the raw scopes and separate lists of up to **two** references per scope, simultaneous exact transport is found or excluded deterministically by enumerating each local table, writing its affine equations and performing one global elimination. When its accepted shifts protect the printed raw clauses, this directly returns a word. More generally carrying a private binary shift along in one exact table comparison preserves affinity on existential projection.

Three references suffice for a sharp change. In three bits take any nonzero direction \(d\) and the four-valued table \(P(x)=[x]\) in \(\mathbb F_2^3/\langle d\rangle\). Take as references \(P(x+s_j)\) for each of the three classes other than \([b]\). The simultaneous rule on a raw scope now forbids exactly \(b,b+d\). If \(d\) has weight one, the two fixed coordinates give an ordinary binary clause and all such lists glue by 2SAT. For weight three the relation is signed NAE. For weight two it is a literal guard or else a specified parity of the other two sites.

The weight-two case already transfers the full **original raw optimum** to missed local transports. For each old clause with literals \(\ell_1,\ell_2,\ell_3\), introduce three private bits \(t_1,t_2,t_3\). Give each guard \(\ell_i\) one three-reference list on its site and \(t_i,t_{i+1}\), cyclically. It accepts exactly
\[
                   \ell_i\ \lor\ (t_i+t_{i+1}=c_i),\qquad
                   c_1+c_2+c_3=1 .
\]
When an old literal is true, the remaining parity edges form a forest and can be filled exactly. If all three are false, the odd cycle contradicts and two edges can still be filled. Independent private completions across clauses give min-missed-transports at each old word exactly \(V(s)\). There are \(3m\) factors with distinct unordered scopes and bounded occurrence. A gap \(\gamma m\) therefore becomes fractional gap \(\gamma/3\) for local reference selection. There is an even stronger distinction if one prints only **one** of the two forbidden corners of each factor as an ordinary raw clause. Choose the corner with \(t_i=1\). Then all private bits zero are an evident ordinary witness on every input while feasibility of the stronger local three-reference system still decides the old SAT instance. This last promise distinguishes list feasibility from raw feasibility on that modified formula. The collision and Fourier theorems above concern the unmodified raw formula itself.

The list model permits an independent disjunction at every clause. It does not itself realize all those choices as periods of a single assembled fingerprint. The explicit single fingerprint above implements a graded comparison without assuming a choice of template or a supplied witness.

**Reproduction.** Run `PYTHONDONTWRITEBYTECODE=1 python3 experiments/clause_shift_construction.py`. It compares the exact Fourier transform on 1,024 inputs with the derived projected row law, scores all 16 words on overlapping scopes, verifies the distortion inequality on 65,536 binary table pairs and 2,048 multivalued comparisons, and tests 12,730 two-reference unions. It also checks all 56 ternary quotient controls, 64 signed triangle word optima, and the exact uniform-survivor process for 21 budgets on two independent clauses. [Exact checker](../experiments/clause_shift_construction.py)
