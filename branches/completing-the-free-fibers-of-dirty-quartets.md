# Completing the free fibers of dirty quartets

**Theorem.** In a binary four-row lift of a simple tripartite ternary base, suppose some assignment satisfies every received odd-parity equation except for a matching of rows. A deterministic polynomial-time algorithm returns a word failing at most \(m/12\) of the \(m\) original signed clauses. The passing threshold \(3m/32\) leaves slack \(m/96\). The algorithm receives the signed rows and their twin pairs. It can recover the pairs from open primal neighborhoods when those distinguish the base sites. It needs neither a tripartition nor any locations of the hidden errors. Two different base triples may share two fibers. [Received quartet representation and matching promise](recovering-a-hidden-matching-from-four-row-fibers.md)

## Reducing the problem to components

Write \(C,D\) for the numbers of clean and dirty quartets, so \(m=4(C+D)\). The XOR of the four right sides distinguishes the two types. Distinct rows of a quartet share a site, so a dirty quartet contains exactly one planted parity error and a clean quartet contains none. Each twin pair belongs to at most two dirty quartets. Call a pair *occupied* if it occurs in a clean quartet and *free* otherwise. First choose a uniform solution of the clean parity equations on the physical source sites, including all free bits. We derandomize this choice below.

Write the values at a twin pair as \(x_{i^t}=z_i+t d_i\), using arithmetic in \(\mathbb F_2\). The four lifted row patterns on \(e=(i,j,k)\) have coordinates \((p,q,\sigma+p+q)\). In a dirty quartet the parity-error indicator as a function of \((p,q)\) has odd Hamming weight. It takes the form \(pq+Up+Vq+W\), where
\[
 U=u_e+d_i+d_k,\qquad V=v_e+d_j+d_k,\qquad
 W=w_e+z_i+z_j+z_k+\sigma d_k .
\]
The constants come directly from the received right sides. The quartet has three current errors exactly when \(M_e=UV+W=1\), and one when \(M_e=0\). This follows by writing the indicator as \((p+V)(q+U)+UV+W\). Its only quadratic terms in the slopes are \(d_i d_j+d_i d_k+d_j d_k\) after reducing Boolean squares. Flipping both bits of a free pair toggles \(z_i\) and every incident \(M_e\), preserving \(d_i\) and the clean equations.

Make the dirty quartets vertices. A free pair in two quartets gives an edge, and a free pair used once gives a half-edge. Repeated graph edges remain distinct pairs. A connected component with a half-edge can clear all its \(M_e\) by representative flips. In a component without half-edges the solvable vectors have even sum. In both cases a spanning tree moves all discrepancies to the root, where a half-edge can clear a final odd bit. These operations leave neighboring components unchanged.

In a component without half-edges, take two free pairs whose graph edges meet at exactly one vertex. In the sum of the \(M_e\) their two slopes have a mixed quadratic coefficient of one, since only that quartet contains both pairs. Holding the other bits fixed, one of the four choices of these two slopes makes the sum zero. The algorithm can therefore clear this whole component. If no such pair exists, every edge incident to any nonisolated vertex has the same mate vertex. The remaining components are single all-occupied quartets or pairs of quartets joined by one or two parallel edges. Three parallel edges would repeat the same base triple.

## Pricing the exceptional components

Let \(U,B_1,B_2\) count the singletons and the two kinds of pairs respectively. Each component can be completed with exactly its initial discrepancy \(\bigoplus_{e}M_e\) wrong majorities, a number in \(\{0,1\}\). Consider its mean under the uniform clean solution.

- For a singleton meeting several clean components, choose a component containing a proper nonempty subset of its three sites. Flip both twin bits on two shores in this component, choosing the shores to toggle an odd number of that subset. This preserves every clean equation, fixes slopes and toggles the singleton intercept. Its discrepancy is fair. Inside one clean component, the pairwise differences of all slopes are fixed by the clean equations. Thus the slopes in the quartet can change only by one common bit, which adds the same constant to the four row errors. The discrepancy is affine on the clean solution space, and the promised assignment sets it to zero. Its mean is at most \(1/2\).
- A pair joined by one free fiber has a discrepancy of degree at most two on the clean affine space and at least one feasible zero, given by the promised assignment. Its mean is at most \(3/4\). For a genuine mixed monomial, every assignment of the other bits leaves at least one zero among the four choices for that pair. The affine case costs at most \(1/2\).
- In a pair joined by two free fibers \(a,b\), the two remaining occupied fibers \(c,c'\) have the same shore. If they lie in different clean components, a two-shore flip at just one of them toggles the discrepancy. If they lie in the same component, \(d_c+d_{c'}\) is fixed. The terms \(d_a d_b\) cancel, leaving mixed part \((d_a+d_b)(d_c+d_{c'})\), which is affine on the clean solution space. The planted zero again gives mean at most \(1/2\).

These uses of feasibility are local. Clean consistency and degree at most two on the dirty incidences suffice if, for each exceptional component, some solution of the clean rows also has zero component discrepancy. Different components can use different solutions for this test. Existence can be checked by the quadratic sign sum or by enumerating the projection to the at most twelve sites in the component. The shore hypothesis enters the half-probability arguments and the final rounding.

There are at least \(U+2B_1+2B_2\) dirty quartets. The exceptional components use \(3U+4B_1+2B_2\) occupied incidences, at most \(6C\) since there are at most \(3C\) occupied pairs. Consequently the expected count \(E\) of physical parity errors after the component completions satisfies
\[
 E\le D+U+\tfrac32 B_1+B_2\le\tfrac43(C+D).
\]
For the last inequality use \(D+4C\ge3U+(14/3)B_1+(10/3)B_2\).

Compute the clean solution space by binary elimination. Each exceptional discrepancy is an explicit degree-two Boolean polynomial of the free coordinates. Its conditional mean is exactly evaluable by summing its quadratic sign, or by enumerating the constant-size local marginal. Fix each coordinate to the value with smaller total conditional mean. This gives the same bound deterministically. Complete the open and nonparallel components as above. Solve the representative equations by elimination, assigning one wrong majority if needed in each exceptional component.

Finally apply a uniform base-incidence kernel word by flipping both members of each selected twin pair. It preserves every parity error. On every row its restriction is uniform over the four even flips because the kernel contains the global two-shore flips. Hence each parity error gives an ordinary failure with probability \(1/4\), and all other rows pass. Fix the kernel coordinates by literal conditional expectation. This gives the asserted \(m/12\) bound, with no promise that this word recovers the generating matching or satisfies every clause. The quartet assumption limits the result to this reduction family. [Kernel rounding and exact quadratic scores](../experiments/partial_intercepts_on_four_lifts.py)

## Reproducing the construction

Run `python3 -B experiments/free_fiber_components_on_four_lifts.py`. The public entry point `passing_word_by_components(received)` returns the named raw word, actual literal loss, parity-error count and component counts. The checker exercises the nonparallel, half-edge, singleton and single-edge-pair cases on 32 signed sources each. Another 64 controls exercise both clean-component configurations of double-edge pairs. The controls compare the returned assignments against all 118,272 printed clauses in their two native extensions. Twenty-four scrambled chains test recognition and joint completion of multiple components. The 216 inputs contain 5,728 original rows. [Executable construction and checks](../experiments/free_fiber_components_on_four_lifts.py)
