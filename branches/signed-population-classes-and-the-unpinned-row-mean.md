# Signed population classes of the original clause loss

The signed clauses can have a loss function invariant under interchanging sites even when their printed scopes distinguish every site. For a nonempty proper ternary source let \(m\) be its clause count and \(v\) its minimum loss. For the registered side-thirteen parity reprint let \(s\) and \(G\) be its numbered row and gate counts. Compute the complete signed cubic of the recovered old loss. Its signed transpositions give population coordinates directly from the print. On an exact quotient with \(O(\log m)\) such coordinates, a deterministic polynomial algorithm returns a named word within \(2^{-18}m\) of \(v\), and the unpinned physical row mean within \(2^{-22}\) on either original printer. Exact source satisfiability uses at most five states per coordinate. The algorithms also apply to growing numbers of classes when the products of state counts at the supplied elimination steps are polynomial. [Population solver](../experiments/signed_population_classes_on_robust_row_inputs.py) · [Unpinned thermal calibration and original-source parser](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)

Finite partial exchangeability and enumeration of a small sufficient statistic are established ways to perform probabilistic inference, including mode search. Niepert and Van den Broeck developed this principle in their peer-reviewed AAAI 2014 paper. Here the statistic is recognized from the signed loss itself. Arity three gives the sharp five-site satisfiability threshold, a sharp factor-ten endpoint approximation and a quadratic grid error for the actual verified word. The transfer to the unpinned native row mean uses the original-count calibration. [Niepert and Van den Broeck](https://cobase-www.cs.ucla.edu/papers/NiepertAAAI14.pdf)

## Recognition and the cost of an approximate symmetry

Use spins \(s_i=(-1)^{x_i}\) and write \(8V(x)=m+\sum_{0<|I|\le3}a_I\prod_{i\in I}s_i\). Each signed clause supplies eight coefficients. A signed transposition on \(i,j\) sends \((s_i,s_j)\) to \((\eta s_j,\eta s_i)\), \(\eta\in\{-1,1\}\), leaving all other spins fixed. It preserves the loss exactly when \(a_{T\cup i}=\eta a_{T\cup j}\) for every \(T\) disjoint from the pair. Missing keys have coefficient zero. This follows by uniqueness of the multilinear expansion, including cases where several clause contributions cancel.

The pairs admitting some sign form disjoint complete graphs. Conjugating one signed transposition by another gives the corresponding transposition between the remaining endpoints, with the product of signs. Test each new site against the representatives already found. Gauge it by the successful sign so exchanges with its representative become ordinary swaps. If both signs work on any pair, their product flips that pair of spins. Ordinary permutations then give every even number of flips within the class. A connected component with conflicting signs around a cycle has both signs on an edge, which propagate to its representative. The resulting sufficient statistic of an ordinary class is its number \(h\) of one bits after gauging. A class allowing even flips retains only parity. For size greater than three, all nonconstant characters on such a class average to zero in a degree-three loss, so a single parity value suffices.

The same test can be run on the coefficient table rounded to multiples of a positive integer. Odd rounding under a sign change preserves the recognition rule. Let \(\bar V\) be the average of the **original** loss under the inferred group. In the chosen gauge, collect original coefficients by the multiset of class labels in \(I\). A multiplicity \(r_C\) gives orbit size \(M=\prod_C\binom{|C|}{r_C}\). Assign each coefficient in the orbit the common mean, counting absent keys as zero. In a class allowing even flips any \(0<r_C<|C|\) instead kills the entire orbit. Orthogonality gives these projected coefficients exactly. The computable number
\[
\delta=\tfrac18\sum_{I\ne\varnothing}|a_I-\bar a_I|
\]
bounds \(|V-\bar V|\) pointwise. Consequently \(v\le\min\bar V\le v+\delta\). The first inequality holds because every orbit average is an average of original word scores. Exact recognition has \(\delta=0\).

For a specified false pattern with \(u\) ones and \(z\) zeros in a class of size \(L\) and population \(h\), its probability is
\[
 \frac{\binom h u\binom{L-h}z}{\binom L{u+z}\binom{u+z}u}.
\]
For a parity class, a proper subset of \(r\) sites is fair with probability \(2^{-r}\) for the pattern. Fixing the whole class has probability \(2^{1-L}\) if its parity agrees and zero otherwise. Multiply across classes and sum the actual clause multiplicities. This calculates \(\bar V\) as a sum of factors on at most three coordinates. Minimum-sum elimination records a minimizing state. For an exact group any member of the selected orbit has the computed loss. For an approximate group, fix the named bits successively to a feasible value minimizing the conditional mean, updating the remaining populations or parities. Conditional expectation yields a word with loss at most the selected average. Only one allowance \(\delta\) is needed.

## A sharp endpoint reduction

In ordinary classes with \(L\ge5\), retain just \(h=0,L\). Keep all counts for \(L\le4\) and the indicated parity states. Let \(b\) be the minimum group-averaged loss under these restrictions. Then
\[
 v\le V(\widehat x)\le b\le 10(v+\delta).
\]
At exact symmetry this decides perfect satisfiability. For the YES verifier at strict loss \(3m/32\), the same construction suffices whenever \(10\delta<3m/32\). The retained factors have domains of size at most five.

To prove the estimate, begin at the orbit of an original minimizer. In each large ordinary class choose the all-one endpoint with probability
\[
 q(h)=\frac{\binom h3}{\binom h3+\binom{L-h}3}
\]
and independently take the all-zero endpoint otherwise. At least one binomial is positive. A false pattern requesting both bit values in one rounded class disappears. For a pattern requesting \(r\) ones there, the old probability is \(p_r=\binom h r/\binom Lr\), with zero requests obeying the same bounds by complementation. A pattern initially impossible remains impossible. For \(r=3\), \(q/p_3\le10\). Indeed the denominator is least at a balanced split. For \(L=2t\ge6\) the extremal ratio is \(4+6/(t-2)\), and for \(L=2t+1\ge5\) it is \(4+6/(t-1)\). For \(r=2\) and \(h\le L/2\) one has \(q/p_2=(q/p_3)(h-2)/(L-2)\le5\) when \(h\ge3\). Smaller \(h\) gives \(q=0\). At \(h\ge L/2\), \(p_2\ge1/5\) for all \(L\ge5\). For \(r=1\), \(q\le h/L\) below the midpoint because \((h-1)(h-2)\le(L-h-1)(L-h-2)\) when both binomials are positive. Above the midpoint \(p_1\ge1/2\). The three possible multiplicity partitions therefore inflate a row's failure probability by at most \(10,\ 5\cdot2,\ 2^3\). Averaging and minimizing prove the bound. Enumerating endpoints and derandomizing the selected orbit use no old solution.

On five sites forbid both monochromatic corners on every triple. The true minimum is one and either endpoint loses all ten triples. On four sites the same construction admits exactly the balanced two-and-two solutions and neither endpoint is feasible. These are proper ordinary inputs. They certify the sharp factor and the sharp uniform size cutoff independently.

## A quadratic population-grid error

For mesh \(K\), keep all populations if \(L\le K\). Otherwise retain \(\lfloor jL/K\rfloor\) for \(0\le j\le K\). Round a population independently to its two neighboring retained values \(a,b\) with the original mean. This preserves every one-site marginal. A clause can involve at most one class twice or more, so only the repeated class needs a second-difference bound. For \(r=2\) identical requests the forward second difference of their probability is \(2/[L(L-1)]\), and it is negative for mixed requests. For \(r=3\) the upper bound is \(6/[L(L-1)]\). For example three ones give numerator \(6h\) over \((L)_3=L(L-1)(L-2)\), and two ones and a zero give \(2L-6h-4\) over the same denominator. Complementation gives the other two patterns.

If \(\Delta^2 f\le M\), subtracting \(Mh^2/2\) produces a discretely concave sequence. Linear interpolation raises \(f\) by at most \(M(h-a)(b-h)/2\). Write \(d_C\) for the largest grid gap in class \(C\). Each printed old clause with \(r\ge2\) positions in a population class adds at most
\[
  \binom r2\,\frac{\lfloor d_C^2/4\rfloor}{L_C(L_C-1)}
\]
to the certified grid error \(e\). The remaining positions preserve their mean independently. Thus the minimizing grid value \(u\) yields the rigorous bracket
\[
  \max(0,\lceil u-\delta-e\rceil)\le v\le V(\widehat x)\le u .
\]
With \(K=1024\), \(d_C\le\lceil L_C/K\rceil\le2L_C/K\) on nontrivial grids. The per-clause error is at most \(3(1+1/K)/K^2<2^{-18}\). This gives the physical precision for exact classes. For approximate classes the actual bracket and the thermal interval determine the certified radius. A fixed mesh reduces arbitrarily large populations to at most 1,025 states. The algorithm takes polynomial time for \(O(\log m)\) classes, with a potentially large fixed exponent.

The quadratic order is necessary for this uniformly spaced grid. Encode equality penalties on every pair of \(L=2K\) primary sites using two opposite helper signs for each forbidden equal pair. The resulting \(4\binom L2\) proper clauses have loss \(\binom h2+\binom{L-h}2\). For odd \(K\) the true minimum at \(h=K\) is one below the best even grid count. Its fractional loss gap is thus of order \(K^{-2}\).

## Dense rigid sources

Take \(L\ge7\) primary sites and three markers. On each primary triple forbid the all-zero corner on YES. On NO forbid precisely the five corners of weights \(0,1,3\). For each primary pair add a zero-zero penalty by two opposite signs of a marker. Use the second marker on the edges of a tree whose unique degree-three center has three arms of lengths \(1,2,L-4\), and the first marker on all other pairs. Add one positive clause on the three markers. Apply arbitrary sitewise sign switches and site renamings to the result. All clauses are proper and distinct.

The unsigned support degrees distinguish primary sites from markers and distinguish the three markers from each other. The marked tree fixes its center, then each entire arm. Thus it fixes every primary site. A pure sign switch preserving the signed rows fixes every variable as well. The primary patterns on each triple have odd cardinality and admit no nonzero translation, and the unique marker-only row fixes all marker signs. Nevertheless the entire loss has only two population classes. Minimizing the marker term costs zero. With \(h\) primary ones, the remaining losses are
\[
 \binom{L-h}{3}+\binom{L-h}{2}
 \quad\hbox{and}\quad
 \binom L3-\binom h2(L-h)+\binom{L-h}{2}.
\]
The first has a perfect word. On the second, \(h^2(L-h)\le4L^3/27\), so for \(L\ge32\), the subtracted term is less than half of \(\binom L3\), whereas \(3[5\binom L3+2\binom L2+1]/32<\binom L3/2\). This gives the original NO gap. The essential primal interaction graph contains \(K_L\). The NO loss has second difference \(3h+3-L\) on a primary pair as the other count varies, which rules out submodularity in every switching. At \(L=32\) the exact minima were 0 on 5,953 YES clauses and 2,695 on 25,793 NO clauses. The largest population table on either source had 132 entries.

## Literal and finite checks

~~~sh
python3 experiments/check_signed_population_classes_on_robust_row_inputs.py
~~~

The checker compared 770 signed swap tests with complete truth tables, 1,736 word scores, 10,143 discrete second differences, 36,135 grid interpolations and 3,630 endpoint ratios. It recovered all 200,304 numbered parity rows across three controls and read 1,931,776 actual microscopic clauses across both printers on the smallest source. On three asymmetric one-row perturbations the rounded coefficient classes certified the interval \([127,128]\) and produced a word of verified optimum 128. [Constructor and certificate](../experiments/signed_population_classes_on_robust_row_inputs.py) · [Replay](../experiments/check_signed_population_classes_on_robust_row_inputs.py)
