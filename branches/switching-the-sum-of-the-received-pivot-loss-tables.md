# Switching the sum of the received pivot loss tables

On the compact balanced source, **one common change of pivot signs making the total loss submodular can be recognized in polynomial time**. The test evaluates mixed derivatives *after summing* the relevant component tables on the same pin context. It recovers the signs and returns a globally optimal named word on every input passing the test. On other inputs a measured upper bound prices both omitted components and positive mixed derivatives. A growing nonplanar family has an exactly switched submodular sum with a nonzero third derivative, although every nonconstant component table has an inconsistent switch requirement.

On the sharp reduction with thirty different components at each pivot, *every* factorwise approximation by switched submodular functions has total error oscillation at least \((1/8-9\eta)s>3s/32\). A deterministic modification retaining the actual strict SAT gap also forces the **whole** loss function to have uniform distance at least \(\lfloor 2^{-18}s\rfloor/4\) from every switched submodular function. On the relevant face the distance is exact. Another modification adding \(o(s)\) rows makes the computable pair-correction and whole-component deletion budgets exceed the verifier even after combining arbitrary term cancellations and switches. Here \(s\) counts ordinary rows before the specified modification. [Compact hard reduction](enumerating-every-exterior-component-in-the-balanced-sat-reduction.md) · [Distinct component slots and the \(2h\) obstruction](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

## Testing the full signed input

Recover the pivot names and exterior components from received clauses as in the compact reduction. For component \(C\) write \(f_C(z)=\min_x L_C(z,x)\). Enumerate its exact integer table on its distinct pivot neighbors. The full conditional minimum is \(F(z)=\sum_C f_C(z)\), and the minimizing exterior word at a given \(z\) is executable. On the hard variant each component has \(b=O_\eta(\sqrt{\log(s+3)})\) exterior sites and at most \(w\le\Delta b\) pivot neighbors for fixed maximum occurrence \(\Delta\). The procedure also works with arbitrary signs and repeated component neighbors whenever the input's measured enumeration budgets suffice.

For two pivot names \(i,j\), take just the tables containing both. Enumerate all other bits in the union of their scopes. Compute the minimum \(l_{ij}\) and maximum \(u_{ij}\) of
\[
      \Delta_{ij}F=F_{00}+F_{11}-F_{01}-F_{10}
\]
over those common contexts. Every other table cancels. A pivot occurs in at most thirty component tables, so the union contains at most \(30w\) variables. The total work is polynomial at any \(b,w=O(\log s)\) with measured constants, including the recovered compact input. Taking a sum of separate extrema would miss actual cancellations.

Switching coordinate \(i\) by \(\sigma_i\) multiplies this derivative by \((-1)^{\sigma_i+\sigma_j}\) and permutes its contexts. Submodularity means every mixed derivative is nonpositive, by telescoping the diminishing-return inequalities along a chain. A positive value requires opposite switches, a negative value equal switches, and a pair taking both signs rules out an exact switch. Simple parity propagation finds a common solution whenever one exists, including disconnected and constant factors.

The same ranges price an inexact switch. For a retained sum \(F_R\) and any recovered \(\sigma\) put \(b_{ij}=\max(0,u_{ij})\) at equal switches and \(b_{ij}=\max(0,-l_{ij})\) at opposite switches. The integer function
\[
          G(y)=2F_R(y\mathbin{\rm xor}\sigma)
                       +\sum_{i<j}b_{ij}|y_i-y_j|
\]
is submodular since the mixed derivative of the added cut on its pair is \(-2b_{ij}\). The implementation chooses the cheaper requested parity on a spanning forest and measures the corrections on **every** pair. This finds cost zero whenever any switch does. A uniform method to select an exactly best positive-cost switch is unnecessary for the certificate. On a single violating square of size \(d\), an additive correction with mixed derivative at most \(-d\) needs oscillation at least \(d/2\), attained by \(d|y_i-y_j|/2\).

Let \(\hat z\) minimize the corrected function in the original coordinates. In every omitted whole component with its pivots fixed, fair exterior bits violate on average one quarter of its active rows. Exact completion only improves on this. If \(A_D(\hat z)\) counts all rows of omitted components with false pivot literals at that very boundary, then
\[
       F(\hat z)\le\min F+\frac12\sum b_{ij}
                          +\frac14 A_D(\hat z).
\]
In particular \(2\sum b_{ij}+\sum_{C\in D}m_C<3s/8\) suffices for strict passage on every perfect original instance. No witness or gauge needs to be supplied. The implementation can try all sets of up to any fixed number of additional omissions and choose the least measured worst-case price. The named optimum at the returned boundary is scored on the received ordinary formula or either microscopic print. A high certificate cost leaves its actual output available for direct verification. [Cost tables, correction and full-word algorithm](../experiments/switching_the_total_loss_of_pivot_tables.py)

### Exact minimization with rational comparisons

Use the Lovász extension on the unit cube. Sort the current coordinates in decreasing order and visit the vertices obtained by switching on the coordinates successively. The extension is the expectation of the table value over a uniform common threshold. Successive table differences along the sorted chain give a subgradient. For completeness their linear form, plus the value at the empty set, minorizes the function at every vertex by diminishing returns. It equals the extension on this sorted cone. Maximizing over cones proves convexity and the subgradient property. [Lovász, *Submodular functions and convexity* (1983)](https://doi.org/10.1007/978-3-642-68874-4_10)

With \(n\) involved coordinates let \(B\) bound the squared gradient norm. The coordinate bound is \(2\min(15,\sum_{C\ni i}\operatorname{osc} f_C)+\sum_j b_{ij}\), since changing a balanced pivot changes the retained loss by at most fifteen. Take the sum of the squares of these bounds. A constant objective is immediate. Otherwise use the fixed step \(1/(2B)\), projecting onto the cube by clipping each coordinate. Integer numerators with denominator \(2B\) suffice throughout. In \(T=4nB\) iterations the usual squared-distance inequality to an optimal vertex gives average objective gap at most \(nB/T+1/4=1/2\). Each chain contains a vertex at most its threshold average. The best integer vertex seen therefore attains the exact minimum. This is a polynomial bound since the objective, all mixed derivatives and the number of variables are polynomial in the explicitly printed rows. For early certification any average of the greedy gradients gives another affine minorant. Minimizing it coordinatewise yields the exact lower bound used for early exits. Recompute the original loss and the two private printer completions after undoing the inferred switch.

## Why local submodular approximation loses the verifier budget

Use the unmodified compact **distinct-component** reduction of Theorem 1 in the preceding note. A local row sees a different pivot from all other rows in its component. Let \(t\) be the boundary activating every row, in any proposed pivot switch. Then \(f_C(t)=\tau_C=\min_x T_C(x)\), the fewest all-false exterior pairs. Draw independent fair exterior bits. Starting at \(t\), change precisely the pivots of the critical rows to satisfy their literal. The resulting random boundary \(Z\) satisfies \(f_C(Z)=0\) surely, with marginal \(3/4\) on coordinates where \(t_i=1\) and \(1/4\) on coordinates where \(t_i=0\). Edges sharing exterior sites cause no problem.

For any submodular surrogate \(H\), convexity of its Lovász extension gives
\[
       \mathbb E H(Z)\ \ge\
               \tfrac14 H(\mathbf0)+\tfrac12 H(t)+\tfrac14 H(\mathbf1).
\]
Indeed these are precisely the three threshold vertices of \(\mathbb E Z\), also allowing coincident vertices. Subtract the true costs, using \(\mathbb E f_C(Z)=0\), to obtain
\[
   \operatorname{osc}(H-f_C)
      \ \ge\ \tfrac14[f_C(\mathbf0)+2\tau_C+f_C(\mathbf1)]
      \ \ge\ \tau_C/2 .
\]
This also gives uniform distance at least \(\tau_C/4\). It holds even with a different switch, arbitrary interaction order and arbitrary additive constant for each surrogate. A nonzero table has \(\tau_C>0\) since the all-active boundary maximizes its loss. Summing, \(\sum_C\tau_C=\min_x T(x)\ge(1/4-18\eta)s\) on the actual bulk. Replacing selected factors by the whole-component worst-case charge \(m_C/4\) cannot lower the half-sum bound. Thus a certificate based on accumulating the pointwise oscillations of separate switched submodular approximations costs strictly more than \(3s/32\). The proof leaves open cancellations among the original factors when they share pivots. [The every-word bound on critical pairs](choosing-compatible-local-words-on-the-complete-balanced-printer.md#thirty-distinct-right-questions)

## A hard family with noncancelling mixed derivatives

For each nonzero component find a minimally unsatisfiable set of its all-active signed binary edges by greedy edge deletion using 2-SAT. It has at least \(2h\) edges for exterior girth \(h\), and omitting any one of its edges permits zero loss. Pick one such edge \((p,a,b)\) with its signed pivot and two signed exterior literals. Replace it by
\[
       (p,a,y_1),\quad (w_1,-y_1,y_2),\quad\ldots,\quad
                     (w_k,-y_k,b).
\]
Here the \(y\)'s and \(w\)'s are fresh. Fill out each \(w_j\) to 15+15 with 29 private pairs whose clauses can all be satisfied at either pivot value. When \(p\) or some \(w_j\) satisfies its row, this chain permits any values on the old endpoints with zero loss. With all its pivot literals false it costs exactly the old signed binary disjunction: only the two false endpoints force a violated implication, and one failure suffices. For any fixed assignment of private pivots the operation thus keeps or releases one old row. The absolute unrestricted minimum can decrease by at most one per chosen row. Every perfect word lifts.

This is a subdivision of the old clause-to-second-exterior incidence with fresh trees attached. It preserves connectedness and does not shorten any ordinary cycle. Every old name retains its degree, all new exterior sites have degree one or two, each fresh pivot meets thirty distinct exterior components, and every original pivot keeps that property. For the original component take \(k_C=2(\lceil\sqrt{A m_C}\rceil+1)\), for any fixed integer \(A\ge1\). It gains \(k_C\) exterior sites. Since \(m_C\le\Delta n_C\), compactness survives. As \(h\) grows and \(m_C\ge2h\) at each affected component, \(30\sum_C k_C=o(s)\) new rows suffice. The construction is deterministic and polynomial. The sharp asymptotic SAT gap and both native encodings survive. For any fixed error the finitely many small inputs before this bound can be handled at fixed cost.

In one marked component pin the original rows of its minimal obstruction active and all its other original rows inactive. Distinct local pivot names make this consistent. On the private coordinates the local cost is the AND of all \(k_C\) active bits. No other nonconstant factor sees any of them. For every pair of private coordinates, activating the rest gives a mixed difference \(+1\) in active coordinates. Under any switch, pairs on the same side of its partition retain this positive sign. There are at least
\[
      2{\tbinom{k_C/2}{2}}=(k_C/2)(k_C/2-1)\ge A m_C
\]
such pairs. The same lower bound holds for the **summed** range test even if arbitrary other components have been omitted, provided this component remains. Exact switching requires omitting every marked component. Components carrying all but \(s/8000\) original rows were already nonzero. Even with \(A=1\), a retained such component costs at least \(m_C/2\) under the global pair correction, and dropping it at the worst-case quarter-row charge costs at least \(m_C/4\). Their sum exceeds the verifier budget on the modified family for all sufficiently large sizes. This prices the specified certificates. The next construction gives a distance bound against unrestricted submodular functions.

## Extensive distance from every switched submodular objective

Again start with the compact distinct-component reduction, prior to the preceding optional subdivision. Compute a boundary \(z_0\) with \(F(z_0)>0.12s\). To justify its existence, take fair independent pivots. For a fixed exterior word in a component the active critical count has mean at least \(\tau_C/2\). Its centered lower tail has exponential moment at most \(\exp(\lambda^2m_C/8)\), since the \(m_C\) boundary pivots are distinct. A union bound in exponential moments over \(2^{n_C}\) exterior assignments yields
\[
  \mathbb E f_C(z) \ge \tau_C/2-\sqrt{m_C n_C\log(2)/2}.
\]
Sum using Cauchy–Schwarz, \(\sum_C n_C\le40\eta s\) and \(\sum_C\tau_C\ge(1/4-18\eta)s\). At \(\eta=2^{-25}\) the lower bound is \((1/8-9\eta-\sqrt{20\eta\log2})s>0.12s\). Conditional expectation on the explicit rational local tables chooses \(z_0\) deterministically, and exact component backtracking gives one actual optimum \(x_0\) at that boundary.

Choose \(r=\lfloor 2^{-18}s\rfloor\) distinct ordinary rows **failed by this same word**. Use the above chain with three fresh pivot links on each. At the fixed old \(z_0\), a chain with an inactive private link releases its old row. Releasing any subset of size \(j\) lowers the exact conditional minimum by exactly \(j\): the old optimizing word violates every selected row, and deleting a unit row can save at most one. This proves a single common restriction of the total measured objective,
\[
       F_{\rm new}\big|_{z_0}=F(z_0)-r+\sum_{\ell=1}^r
                                  {\rm AND}_3(y_{\ell 1},y_{\ell 2},y_{\ell 3}),
\]
with pairwise disjoint private triples in active coordinates. The graph gains \(90r\) rows, and each component gains at most \(3m_C=O_\eta(n_C)\) exterior sites. The earlier connectedness, degree and girth conclusions apply. The far fraction on the modified print is at least
\[
    \frac{(h_{15}(1/4)-80\eta)/(1+18\eta)-2^{-18}}{1+90\cdot2^{-18}}
            > 0.0938655 >3/32.
\]
Perfect completeness is unchanged. Smaller fixed marking densities allow any desired fixed accuracy for the sharp gap, with correspondingly smaller positive distance constants.

**Exact face distance.** For a sum of unit indicators of individual corners on disjoint blocks, fix any switch. Let \(a,b\) be the numbers of ones and zeros in a block's distinguished corner and \(d=\max(a,b)\). The minimum uniform distance to an arbitrary submodular function is exactly the sum over blocks of \((1-1/d)/2\). For the lower bound, in each block start at the distinguished corner and turn over one uniformly random coordinate of its larger same-value class. Take all these choices together. The sum of indicators vanishes on every resulting word. The common-threshold distribution on the mean vector hits each block's corner with probability \(1-1/d\), whether its larger class is zero or one. Convexity gives error oscillation at least the sum of these probabilities, and hence the stated lower bound in the uniform norm. For the matching upper bound on a mixed block, average \(x_i(1-x_j)\) over ones \(i\) and zeros \(j\) of the corner. This is submodular, equals one at the corner and ranges from zero to \(1-1/d\) elsewhere. For a homogeneous corner use the fraction of coordinates matching it, a modular function. Center each approximation's error interval and sum. This upper bound also allows all joint submodular functions in the comparison.

Every switch of a triple has \(d\ge2\), and a two-to-one split attains \(d=2\). Thus the exact best distance on the displayed face over **all** switches is \(r/4\). Restriction of a submodular function is submodular. The whole objective therefore has distance at least \(r/4\) in maximum absolute error on this connected hard family, even after arbitrary changes of coordinates by independent complements. This extensive lower bound has coefficient much smaller than \(3/32\). Wider additive approximations to the total are still an open route. [Compiler and boundary selection](../experiments/switching_the_total_loss_of_pivot_tables.py)

## A positive family where summing the tables matters

On four new exterior sites take the three perfect matchings of \(K_4\). Use positive exterior literals on the first two matchings and negative literals on the third. The six binary rows together cannot pass. Their four positive edges form a cycle whose minimum two-site covers are the two opposite pairs, each forbidden by one negative edge. Fewer than six rows are satisfiable by the \(2h\) result at \(h=3\). Assign the two rows of each matching to the same signed pivot, using three distinct pivot names. This is allowed by distinct **exterior sites** within each pivot's slots. Activating all three wrong pivot bits therefore costs one, while all other configurations cost zero. The table is a single specified three-bit corner and no switch makes it submodular. It also needs at least three exterior entries to represent its entire zero table: each boundary activating exactly two matchings must be completed by a word whose nonempty demands concern only the missing matching.

Use three such packets on the same pivot triple to charge corners \(100,101,110\). Their total is \(x-xyz\), genuinely cubic and submodular. Put one such term at each vertex of a square torus, with that vertex as \(x\) and its east and north neighbors as \(y,z\). Zero loss in one slab forces all its bits equal because the directed torus is strongly connected. Use two slabs. Force the first to zero and the second to one via two auxiliary pinned bits and equality penalties. A binary forbidden corner uses two packets summed over a fresh third bit, and a unary penalty uses four packets over two fresh bits. Add one directed edge penalty forbidding \(1,0\) between separate sites of the two slabs. In each initial torus a site uses eight positive and ten negative slots. Its one extra equality uses four more of each sign, or its one bridge uses four of one sign. Each auxiliary pin uses at most twelve occurrences of a sign. Fill all pivots to 15+15 with private pairs. The true local tables come from the literal signed rows after this step.

The component–pivot interaction graph is connected, nonplanar and contains growing square grids as minors (keep a separate torus packet at each tail and contract it to that tail). Arbitrary gauges, names and row order are allowed. The total range test discovers a submodular switch from the received clauses. Its minimizer finds the two different required slab values and a complete word of loss zero. No single nonconstant packet passed its own switch test. The positive construction permits the two contacts of a pivot in a packet. The hard obstruction above has one contact per pivot and component. A separate actual eight-site exterior component, obtained by linking two packets with a binary row whose pivot can deactivate it, has a fixed pair taking mixed differences \(-1\) and \(+1\) at different pin contexts.

The checker compared 20,460 common-context derivatives to full enumeration, tested 5,040 complete switches and verified the integer minimizer against every word on 120 random table systems. Its 1,288 descent iterations used only rational comparisons. It scored 6,144 literal packet entries, 4,320 rows in omission tests, and 55,440 pinned microscopic clauses on the growing-chain construction's six-edge base. The Jensen test counted 8,192 feasible boundary atoms and 45,056 single-corner approximation cells. On three marked, previously failed rows sharing old pivot names, all 512 private faces gave the predicted loss, and 79,200 original microscopic clauses verified costs 0 through 3. On tori of side 3, 5 and 8 it recovered zero on 870, 1,830 and 4,170 ordinary clauses. The first additionally gave zero on both shuffled printers, covering 38,280 clauses. [Run the complete checks](../experiments/check_switching_the_total_loss_of_pivot_tables.py)

The witness algorithm applies to the exact and measured approximate classes above. A uniform procedure that furnishes a sufficiently accurate total objective and a verified strict word on every reduced YES would still be required to decide SAT on this route.
