# Hamiltonian matching probability after optimal face assignment

For a cubic polyhedron with the two holes beside an anchor, give each nonhole face \(f\) an activity \(z_f>0\), and each hole activity zero. Draw a physical perfect matching with edge factors \(z_f+z_g\). If its complement is Hamiltonian, the unique valid face assignment is recoverable from its two dual trees. Even with that optimal reassignment there is a 10-site marked YES for which the supremum of the success probability over all face activities is exactly \(3/4\). The same example allows a genuine matching to be the unique maximum-weight matching. [Face-assignment bijection](hamiltonian-face-assignments.md)

## The convex criterion for physical matching sampling

Group all eligible matching terms by whether their complements give the required route. Let their nonnegative polynomials be \(U(z)\) for successful and \(V(z)\) for unsuccessful complements, each nonzero. This also applies to a punctured polyhedron with a prescribed port state by deleting the common matched exterior edge factor and using the internal weights. Set identically zero activities to zero before taking supports.

The supremum success probability is strictly less than one if and only if \(\operatorname{Newt}(U)\subseteq\operatorname{Newt}(V)\), where the Newton polytope is the convex hull of the exponent vectors. Indeed if an exponent \(a\) of \(U\) lies outside, a rational separating vector \(s\) makes \(s\cdot a\) strictly exceed all unsuccessful scores. Taking \(z_f=T^{s_f}\) drives \(V/U\) to zero as \(T\) grows. In the other direction, write each successful exponent as a convex combination of unsuccessful exponents. Weighted AM–GM bounds its monomial by the largest monomial of \(V\), hence by \(V\) divided by its smallest nonzero coefficient. Summing gives a uniform finite bound on \(U/V\). With fixed activities equal to one the same argument uses only the remaining free coordinates.

## A 10-site obstruction on the original marked sampler

Specify the sphere embedding by these face boundaries, with the two holes listed in the first column and the other faces labeled by their activities.

| Hole | Boundary | Nonhole | Boundary |
|---|---|---|---|
| First | 0,1,4,9,7 | \(a\) | 0,1,2,3 |
| Second | 0,3,6,8,7 | \(b\) | 1,2,5,4 |
| | | \(c\) | 2,3,6,5 |
| | | \(d\) | 7,8,9 |
| | | \(e\) | 4,5,6,8,9 |

The anchor is 0–7. The six eligible perfect matchings and their factors after dividing by \(ade\) are below. All other perfect matchings use the zero-weight anchor. The checker also tests connectivity after deletion of every pair of sites.

| Complement | Physical matching | Weight divided by \(ade\) |
|---|---|---|
| Hamilton | 01, 23, 45, 68, 79 | \((a+c)(e+b)\) |
| Disconnected | 01, 23, 49, 56, 78 | \((a+c)(e+c)\) |
| Hamilton | 01, 25, 36, 49, 78 | \(c(b+c)\) |
| Disconnected | 03, 12, 45, 68, 79 | \((a+b)(e+b)\) |
| Hamilton | 03, 12, 49, 56, 78 | \((a+b)(e+c)\) |
| Hamilton | 03, 14, 25, 68, 79 | \(b(b+c)\) |

Writing \(x=abcde\), expansion gives \(U=V+4x\). The two unsuccessful matchings contribute terms \(x\,b/c\) and \(x\,c/b\), so \(V\ge2x\). It follows that \(U/(V+U)\le3/4\). With \(b=c=d=1\) and \(a=e\) tending to zero, \(V/x\) tends to two, proving sharpness. In contrast the physical matching in the third row is uniquely heaviest at \(c=2\), \(b=d=1\), \(a=e=1/10\). This separates the probability question from selecting one maximum-weight matching. A bound on one native graph gives no exponential rejection result on the guarded reduction. Repeating this construction with disjoint anchor holes would change the two-hole model.

## Optimizing the private prism activities with the old routing supplied

In the 11-site punctured hexagonal prism, fix which of the three exterior links is used in the perfect matching. Call the corresponding port the matched port. Index the top ring by \(0,\ldots,5\), remove top site 0, call the square from \(j\) to \(j+1\) face \(S_j\), and let \(U,D\) be the top and bottom faces. The three exterior faces are \(S_0,S_5,U\). Assign each exterior face activity one or zero, with at most two zeros. For each of these seven choices and each of the three matched ports, there are integer exponents on the five private activities \((S_1,S_2,S_3,S_4,D)\) in \([-3,3]\) for which at least one spanning traversal exceeds every disconnected filling by at least one in tropical score.

To reproduce the certificate, cap the puncture and enumerate all perfect matchings containing the prescribed edge at site 0. Remove that edge from each weight calculation. A spanning traversal occurs exactly when the capped complement is connected. Give a nonzero exterior face exponent zero. Each remaining edge contributes the maximum exponent of its incident nonzero faces to the tropical score. For example, with all exterior activities one, the private choices are \((2,1,0,-1,-1)\) for the matched rail from 0 to 1, its reflection for the other rail and \((-2,-1,-1,-2,-2)\) for the matched rung. The checker contains all 21 integer certificates and compares each one against every competing filling.

If \(z_f=T^{s_f}\), every disconnected filling has weight at most \(2^5/T\) times the weight of a best spanning filling, since the five internal matched edge factors each have at most two summands. The number of fillings is fixed. In the substituted graph, condition on the entire lifted triangle routing of an old Hamiltonian cycle, including each exterior prism link. These fixed edges must have positive weight. All still-unassigned nonhole exterior activities may be fixed at one. Private activities are independent choices because every private face belongs to one punctured prism. The matching law then factors over its prisms. For \(N\) prisms, taking \(T=O(N/\delta)\) with a sufficiently large absolute constant makes the conditional probability of a Hamiltonian physical matching at least \(1-\delta\), including in the presence of the two physical holes. Finding an old route and prescribing the exterior links remain hypotheses of this construction. The exponential bound for independently assigning face labels on the same substitution still applies to that original label proposal.

## Testing a prescribed matching against competing matchings

There is a simple obstruction to isolating a *particular* traversal by increasing face weights down its three rooted trees. For every spanning traversal at that port its internal matching claims each private face exactly once in its canonical assignment. Thus its matching polynomial contains the common monomial \(x=\prod_{f\ \mathrm{private}}z_f\). Making every child strictly heavier in exponent than its parent makes \(x\) a leading term for the prescribed traversal. Every competing spanning traversal already scores at least the exponent of \(x\). If there are two, that ordering cannot give the prescribed one a strict lead.

With a prescribed matching and a proposed heavier face at each of its edges, strict tropical exposure among *all* matchings at the port has an exact polynomial feasibility test. Remove the common exterior matched edge, impose the port restrictions and discard edges with two zero incident activities. Give the nonzero faces unknown exponents \(s_f\). Impose the claimed weak order at each prescribed matching edge. Its total tropical score \(L(s)\) is now linear. For every competing matching and every choice of one nonzero incident face per edge, require the sum of chosen exponents to be at most \(L(s)-1\). The unit gap is equivalent to strict exposure by common rescaling when fixed nonzero exterior exponents are zero. To separate these inequalities at a candidate vector, weight every eligible edge by the larger incident exponent and find the best competing perfect matching. It suffices to delete each prescribed matching edge in turn and take the largest feasible optimum. An optimizing assignment picks a heavier face on each competing edge. All inequalities have polynomial-bit integer coefficients, so rational linear programming with this separation oracle decides feasibility in polynomial time. The heavier-face choices or an exposing order still have to be found if they are not supplied.

For finite activities there is also a linear sufficient condition with all nonzero exterior activities adjustable and no holes. For a prescribed internal matching \(M\) solve \(s_f+s_g+p_u+p_v=\mathbf1[e\in M]\) on every allowed internal edge \(e=uv\) between faces \(f,g\). At \(z_f=1+\varepsilon s_f\), all matchings start at the same weight. The derivative at zero of the log weight of \(M\) exceeds that of a competitor \(M'\) by \(|M\setminus M'|/2\), since the vertex potentials cancel. Thus a sufficiently small positive rational \(\varepsilon\) makes \(M\) uniquely heaviest. With \(B=\max(1,\max_f|s_f|)\) and \(m\) matching edges, any \(0<\varepsilon<1/(16mB^2)\) works. Indeed each log edge factor has second derivative of absolute value at most \(4B^2\) over that interval, leaving the linear gap positive for every competitor. Rational linear algebra supplies polynomial-bit data when the equations are feasible. This certifies a most likely matching. It gives no lower bound on that matching's sampling probability.

Run `python3 experiments/reassigning_hamiltonian_faces.py` for the matching counts, polynomial identity, sharp bound, an exposed Hamiltonian mode, and the 21 private-face certificates.
