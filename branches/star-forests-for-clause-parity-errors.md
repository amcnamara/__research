# Rounding cubic clause terms on a forest of stars

For a proper ternary formula of \(m>0\) clauses let \(w_{ij}\) be the number of clauses containing both \(i\) and \(j\), counting multiplicity and ignoring signs. Choose vertex-disjoint stars on the variable sites, with designated centers, and let
\[
                  \beta m=\sum_{ij\text{ a chosen star edge}}w_{ij}.
\]
A clause can contribute twice, so \(0\le\beta\le2\). For any rational \(0<b\le1\) with \(\beta\ge b\), a deterministic polynomial-time algorithm in the input size and \(1/b\) returns a word on **every satisfiable input** with raw loss fraction at most
\[
  \frac18-\frac{\tau}{64\lceil\log_2(48/\tau)\rceil},
                    \qquad \tau=\frac{b^2}{1008}.
\]
No parity-error locations, satisfying witness or bound on the number of leaves of a star are supplied. A forest with \(\beta m\ge\frac14\sum_i\max_{j\ne i} w_{ij}\) is constructible from the native scopes. This gives a further restriction of the [NP-hard near-parity promise](rounding-low-order-clause-energy.md) on both YES and NO.

## The local law

Write \(f_{Ci}\) for a forbidden corner sign, \(V\) for raw loss, and \(8V=m+U+Q+T\) for its expansion by degree. Use one mark at each site, independently for the analysis. A site is single with probability \(1/2\), a proposed leaf with dyadic probability \(\rho\in[b/36,b/18]\), and ordinary otherwise. A proposed leaf is active if it belongs to a chosen star and its center is nonsingle. A nonsingle center uses its own uniform gauge sign \(R\). Give inactive nonsingle sites other than centers their own independent fair signs.

For the outer optimization introduce a candidate sign \(c_i\) at each single site and a sign \(d_i\) at each active leaf. Draw two shared biases \(p,\lambda\) as follows. With probability \(8/35\), both are \(-1\). Otherwise \(p=2/3\), and \(\lambda=2/3\) with conditional probability \(13/18\) and \(-2/3\) with conditional probability \(5/18\). A single site's output is \(c_i\) times a sign of mean \(p\). An active leaf's output is \(R d_i\) times a sign of mean \(\lambda\), using its own center's \(R\). All site multipliers are independent given the two biases and the gauges. Direct arithmetic gives
\[
 \mathbb E p=2/7,\quad \mathbb E p^2=\mathbb E\lambda^2=4/7,\quad
 \mathbb E[p\lambda]=8/21,\qquad
 \mathbb E p^3=\mathbb E\lambda=\mathbb E[p\lambda^2]=0.
\]

Fix the marks. The full conditional objective \(8\mathbb E[V]-m\) is a polynomial of degree at most two in the candidate signs. Its surviving terms, with their original forbidden-sign coefficients, are exactly the following.

| Native term and positions | Conditional replacement |
| --- | --- |
| Unary at a single \(i\) | \(2c_i/7\) |
| Pair of singles \(i,j\) | \(4c_i c_j/7\) |
| Pair of active leaves \(i,j\) with a common center | \(4d_i d_j/7\) |
| Triple on a nonsingle center, its active leaf \(i\), and a single \(k\) | \(8d_i c_k/21\) |

An independent fair site or an odd gauge count kills any other term involving it. A center–leaf pair has mean zero since \(\mathbb E\lambda=0\). Three singles have zero cubic moment, and two active leaves sharing a center together with a single have mean zero since \(\mathbb E[p\lambda^2]=0\). Distinct native sites in a surviving pair yield distinct candidate variables. The total absolute coefficient mass is bounded by \(3m(2/7)+3m(4/7)+m(8/21)<3m\).

## Estimating the optimum without knowing a witness

For the analysis only, use a satisfying \(w\), and choose \(c_i=w_i\) and \(d_i=w_iw_h\) for a leaf of center \(h\). Let \(Q_F(w)\) sum the native pair terms on two leaves of the same designated star before marking. Let \(T_F(w)\) sum the full cubic clause signs, one copy for each chosen star edge in the clause. Average the table over the marks. Single unaries receive coefficient \(1/7\), and two-single pairs also receive \(1/7\). Two leaves are active together precisely when both are proposed and their common center is nonsingle, with probability \(\rho^2/2\). A specified center–leaf edge survives in its clause if the center is nonsingle, the leaf proposed, and the third site single, with probability \(\rho/4\). Thus
\[
  8\mathbb E V-m=(U(w)+Q(w))/7+(2/7)\rho^2 Q_F(w)+(2/21)\rho T_F(w).
\]
Only marginals on up to three sites entered, even for stars of unbounded size.

If \(e\) is the witness's fraction of preferred-parity errors then \(U(w)+Q(w)=-2em\). A parity error can occur with multiplicity at most two in \(T_F\), so \(T_F(w)\le(-\beta+4e)m\). Finally \(|Q_F(w)|\le3m\). Consequently
\[
 (8\mathbb E V-m)/m
 \le (-2/7+8\rho/21)e -(2/21)b\rho+(6/7)\rho^2
 \le -b^2/504 .
\]
The first coefficient is negative, and the quadratic bound is largest on the interval at \(\rho=b/36\). Thus at least one choice of marks has a quadratic objective with sign optimum at most \(-2\tau m\).

Use a field of size \(2^k\) at least the number of sites and divisible by the denominator of \(\rho\); choose the next power of two meeting these conditions. The evaluations of a uniform quadratic polynomial at the distinct site labels are three-wise independent by the Vandermonde determinant. Split the field alphabet in the required proportions to mark the sites. Enumerate all \(2^{3k}\) seeds. One may construct this finite field by testing binary degree-\(k\) polynomials for irreducibility in time polynomial in \(2^k\). Taking \(\rho=2^{-\lceil\log_2(18/b)\rceil}\) ensures this whole construction is polynomial in \(n\) and \(1/b\).

For each marked quadratic apply the deterministic [clipped SDP rounding and precision bound](rounding-low-order-clause-energy.md#clipped-projections-and-deterministic-extraction). That statement for coefficient mass at most \(6m\) takes an optimum at most \(-2\tau m\) to an actual quadratic value at most \(-\tau m/(8\lceil\log_2(48/\tau)\rceil)\), before any cubic filtering. Here the quadratic is *already* \(8\mathbb E V-m\). After fixing its candidate signs, enumerate the three bias pairs. Then fix the independent gauges, independent fair sites and private multipliers by conditional expectation of the raw loss. Each clause depends on a bounded number of those bits, with known rational probabilities. Return the best verified raw word over the seeds.

For a matching the two-leaf term is absent and each parity error contributes at most once in \(T_F\). One can use \(\rho=1/2\) directly. The last display then improves to \((8\mathbb EV-m)/m\le-b/21\), giving \(\tau=b/42\) in the same construction. The [earlier matching flat](constructing-source-flats.md) uses the aggregate *signed pair* coefficient. The present coverage counts native cubic occurrences even when all the signed pair coefficients cancel.

## An explicit restriction on the hard instances

Put \(B=m^{-1}\sum_{i}\max_j w_{ij}\), contributing zero for unused sites. For each used site select a favorite neighbor realizing its maximum. Split sites independently into potential centers and leaves with probabilities \(1/2,1/2\). Retain a directed edge from a leaf to its favorite neighbor whenever that neighbor is a center. These edges form vertex-disjoint stars, with expected total weight \(Bm/4\). Fix the roles by conditional expectation to obtain this weight deterministically.

Fix constants \(0<\eta,\kappa\le1\) and set \(b=\kappa/4\). Take Håstad's perfect-completeness gap reduction with
\[
 0<\zeta<\min\left\{\Delta(\eta),
              \frac{\tau}{64\lceil\log_2(48/\tau)\rceil}\right\},
 \quad \gamma=1/8-\zeta,
\]
where \(\Delta\) is the [unrestricted energy advantage](rounding-low-order-clause-energy.md). Start with that note's reduction to the near-parity promise. If \(B<\kappa\), leave the input as is. Otherwise run the star algorithm. Its output has loss below \(\gamma m\) on every YES; on NO no such word exists. Replace this case with a fixed YES or fixed NO according to the verified loss. To make both replacements satisfy the desired structural restriction, take all scopes on \(N>1+6/\kappa\) sites, each with either the four odd forbidden corners (YES) or all eight forbidden corners (NO). The first enforces every preferred parity exactly on every satisfying word, and the second has loss exactly \(m/8\) for every word. Both have \(B=6/(N-1)<\kappa\).

The resulting proper-3CNF promise is therefore NP-hard. On both sides \(B<\kappa\), and hence the number of used sites is less than \(\kappa m\) because every used site has a neighbor of positive codegree. On YES every satisfying word additionally has fewer than \(\eta m\) preferred-parity errors. On NO all words have raw loss at least \(\gamma m\). The restriction on \(B\) controls partner concentration locally: sampling a uniform clause incidence at \(i\), the expectation of \(\max_j w_{ij}/\deg(i)\) is \(B/3\). No bound is asserted at each individual site.

For example, on the scopes \((h,i,j)\) for all distinct leaves \(i<j\), take four odd forbidden corners on every scope and add one further clause with forbidden corner \((-,-,+)\) on an existing scope. The all-plus word satisfies the formula. Opposite preferred parities on the exceptional scope make exact parity elimination inconsistent. The total absolute unary and pair coefficient masses are each three, independent of the number of leaves. The best variable matching captures only \(O(1/N)\) of the cubic occurrences on \(N\) leaves, because it uses the center at most once and each leaf pair appears in at most five clauses. The star centered at \(h\) captures each native clause twice. The unrestricted near-parity, small-\(B\) constructor remains open. A polynomial quantum solver there would give \(\mathrm{SAT}\in BQP\), and the further conclusion \(P=NP\) uses \(P=BQP\).

## What every surviving witness does at individual sites

One can impose an additional, witness-dependent condition in this same hard promise. Fix any constant \(0<\lambda\le1\), use the earlier energy procedure also at parameter \(\lambda/2\), and take \(\zeta<\Delta(\lambda/2)\) in addition to the previous requirements. If that procedure fails to produce a passing word, then \(\min_x L(x)>-\lambda m\) for \(L=U+Q\): any word of smaller or equal energy would have sufficed for the SDP and cubic-filtering proof, irrespective of its raw loss. Both dense replacements have \(L\equiv0\). Thus this lower bound can be required on both outcomes of the reduction.

For a satisfying \(w\), let \(k_i(w)=V(w^{\{i\}})\) count the clauses uniquely satisfied by \(i\), equivalently the failures created by flipping just \(i\). Let \(a_i\) be the unary coefficient, \(a_{ij}\) the pair coefficient, and \(e_i\) the number of parity errors containing \(i\). Define the signed local force
\[
              d_i=a_iw_i+\sum_{j\ne i}a_{ij}w_iw_j .
\]
From a clause with exactly one true literal its uniquely true site contributes \(-3\) to \(d_i\), and the other two sites contribute \(+1\). All three contributions are \(+1\) on an all-true clause and \(-1\) on the two-true parity errors. Hence
\[
                        d_i=\deg(i)-4k_i(w)-2e_i .
\]
Write \(A=\sum_i\max(0,d_i)\). Starting from \(w\), independently flip each site with positive \(d_i\) with probability \(p=A/(12m)\le1\); the absolute sum of all signed incident contributions is at most \(9m\). The new expected \(L\) is at most \(L(w)-2pA+12p^2m\), bounding the corrective term on two flipped endpoints by four times the pair coefficient mass. Since \(L(w)=-2em\le0\) and all words have \(L>-\lambda m\), this gives \(A\le \sqrt{12\lambda}\,m\). Similarly, sampling sites independently with mean \(-t\,\operatorname{sgn}a_i\), \(t=\sum_i|a_i|/(6m)\), gives expected energy at most \(-(\sum_i|a_i|)^2/(12m)\). Thus \(\sum_i|a_i|\le\sqrt{12\lambda}\,m\).

Now \(\sum_i d_i=U(w)+2Q(w)=-4em-U(w)\), and \(e<\lambda/2\). Combining these identities and \(\sum_i e_i=3em\) gives the simultaneous sensitivity bound
\[
       \sum_i |\deg(i)-4k_i(w)|
       \le 2A+10em+|U(w)|
       \le (3\sqrt{12\lambda}+5\lambda)m .
\]
For every fixed accuracy one may therefore require, on **every** satisfying word in the restricted reduction image, that the number of clauses uniquely relying on a site is within small aggregate error of a quarter of its degree. This concerns the incidences of the witness, not just its single global parity-error count.

[Exact gauge and bias checks, forest controls and integral replacement formulas](../experiments/star_forests_for_clause_parity_errors.py)
