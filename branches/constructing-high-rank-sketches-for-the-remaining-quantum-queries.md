# Constructing high-rank sketches for the remaining quantum queries

For every fixed rational \(0<\rho<1\) a deterministic polynomial-time compiler produces exactly \(N-\lfloor\rho N\rfloor\) independent binary parity observations of an \(N\)-bit assignment. On every syndrome of the expanding raw and both numbered gap negatives, returning a genuinely failed clause still costs \(\Theta_\rho(\min\{N,\log(1/\delta)\})\) supplementary quantum bit queries for \(0<\delta\le1/3\), and \(\Theta_\rho(N)\) with certainty. At the same rank, a coordinate disclosure needs zero supplementary reads for every \(\rho\) satisfying the original occurrence and loss inequality, including \(2^{-140}\). A second explicit construction works when the count \(h\) of unrevealed binary degrees of freedom is sublinear. It yields a quantitative lower bound and allows exact recovery by \(h\) additional reads. [Full physical syndrome theorem and coordinate comparison](individual-sketch-syndromes-in-the-full-native-word.md)

## A uniform compiler at fixed rate

It suffices to produce a binary linear row space of positive relative distance. Let \(\theta=\rho/16\), \(g=\lceil\log_2(8/\theta)\rceil\), and \(\alpha=\theta/(4g)\). The binary entropy satisfies \(H_2(\alpha)\le\alpha\log_2(e/\alpha)<\theta\), since \(\log_2(e/\alpha)\le g+\log_2(2g)<2g\). Let \(t=\lceil\log_2(N+1)\rceil\) and \(a=\lceil t/(1-2\theta)\rceil\).

Construct an inner binary code of length \(a\), dimension \(t\), and minimum distance at least \(d=\lceil\alpha a\rceil\). For \(d\ge2\), choose its parity-check columns in \(a-t\) dimensions, one at a time, excluding the sums of up to \(d-2\) earlier columns. The number excluded is bounded by \(\sum_{j\le d-2}\binom aj\le 2^{H_2(\alpha)a}<2^{a-t}\). A first dependent set of fewer than \(d\) columns would express its final member as such an excluded sum. The kernel has dimension at least \(t\); take \(t\) independent rows as a binary generator. For \(d=1\) use coordinate vectors directly. Exhaustive column and subset enumeration is polynomial time in \(N\) because \(a=O_\rho(\log N)\).

Use the field with \(2^t\) elements. A monic irreducible of degree \(t\) can be found by enumerating candidates and testing divisibility by all irreducibles or all monic polynomials through half the degree. This takes \(2^{O(t)}\) bit operations times a polynomial in \(t\). Set \(s=\lfloor N/a\rfloor\), \(k=\lfloor(1-2\theta)s\rfloor\). Evaluate all polynomials of degree less than \(k\) on \(s\) distinct field points, and encode each symbol with the inner binary generator. Pad the unused tail of the \(N\) sites with zeros. A nonzero field polynomial has at most \(k-1\) roots, so the binary distance is at least \(d(s-k+1)\). The binary dimension is exactly \(tk\). For all sufficiently large \(N\),
\[
   {t\over a}\ge1-3\theta,\qquad {k\over s}\ge1-3\theta,\qquad
   {as\over N}\ge1-\theta .
\]
Consequently \(tk/N\ge1-7\theta>1-\rho\), and \(d(s-k+1)\ge\theta\alpha N\). Retain the first \(N-\lfloor\rho N\rfloor\) independent binary rows. This preserves the distance and implements the requested sketch as an explicit matrix, with polynomial construction and evaluation time. The implementation uses the power-check construction below at finite lengths where the concatenation has insufficient rank. Only the asserted asymptotic distance uses sufficiently large \(N\). The field evaluation code is the classical Reed–Solomon construction. [Reed and Solomon, JSIAM 1960](https://doi.org/10.1137/0108018)

## Fewer hidden dimensions

For a length-\(N\) word choose any hidden dimension \(1\le h<N\), and use \(t=\lceil\log_2(N+1)\rceil\). Let \(u=\lfloor h/t\rfloor\), with \(N\) distinct nonzero field elements \(a_i\in\mathbb F_{2^t}\). Impose on a potential **sketch row** \(w\) the power checks
\[
               \sum_i w_i a_i^j=0,\qquad j=1,3,\ldots,2u-1 .
\]
These impose at most \(tu\le h\) binary linear equations. Repeated squaring supplies every even exponent through \(2u\), because \(w_i\) is binary. If a nonzero codeword had support size \(s\le2u\), the equations with exponents \(1,\ldots,s\) on that support would have an invertible matrix: factor out the nonzero \(a_i\) from the ordinary Vandermonde columns. This is impossible. Retain any \(N-h\) independent rows of the kernel. It is the **values** of those rows on the unknown word that are disclosed. This finite power-check certificate gives
\[
                   \Delta_W\ge 2\lfloor h/t\rfloor+1 .
\]
The compiler uses polynomial time in \(N\) for every \(h\), including all Gaussian operations printing the actual sketch. [Classical binary power-check codes, Bose and Ray-Chaudhuri, 1960](https://doi.org/10.1016/S0019-9958(60)90287-4)

For an existence comparison, a rank-\((N-h)\) random kernel avoids every nonzero vector in a ball of radius \(a\) except with probability at most \(2^{-h}(\sum_{j\le a}\binom Nj-1)\), before conditioning on full parity-check rank. The independent rank failure probability is at most \(2^{h-N}\) as an additional union-bound term. If \(1\le h\le N/2\), put
\[
             a=\left\lfloor{h\over4\log_2(2eN/h)}\right\rfloor .
\]
For \(a>0\) the volume is at most \((eN/a)^a\le 2^{h/2}\). To see the last step set \(v=\log_2(2eN/h)>2\) and evaluate the increasing function \(s\log_2(eN/s)\) at \(h/(4v)\); the remaining factor \(v+1+\log_2 v\) is at most \(2v\). For \(a=0\) the volume is one. This gives distance greater than \(a\) with the stated high probability. The code also computes the largest finite radius for which the squared ball volume is at most \(2^h\).

For any certified distance \(\Delta_W\), use
\[
        M=\left\lfloor\min\{b/2,(\Delta_W-2)/32\}\right\rfloor ,
\]
where \(b=\Theta(N)\) is the original small-set expansion threshold. When \(M\) grows, the previous theorem on every syndrome gives
\[
   T_\delta=\Omega\!\left(
       \min\left\{M,\ {\log(1/\delta)\over\log(2m/M)}\right\}\right),
       \qquad T_{\rm exact}=\Omega(M).
\]
Indeed \(J=\lfloor7(2T+3)/3\rfloor\). Either \(J+1>M\), or the distance condition holds and \(\delta\ge(4em/M)^{-J}\). Zero queries have success at most \(1/8\) on the uniform word of the fiber whenever \(\Delta_W>3\), absorbing the additive constants for \(0<\delta\le1/3\). Here \(m=\Theta(N)\) counts the original clauses throughout. The deterministic upper bound \(h\) queries follows by choosing \(h\) free coordinate sites of the revealed affine fiber and reconstructing the entire word. Uniform clause testing gives the separate upper \(O(\log(1/\delta))\).

For example, \(h=N^\xi\) with fixed \(0<\xi<1\) leaves an explicit worst-case exact lower bound \(\Omega_\xi(h/\log N)\) on every syndrome, and an upper bound \(h\). The same lower order holds at error \(\exp(-h)\). The random-code estimate changes constants in this power-law range and improves the distance guarantee when \(\log(N/h)\) is much smaller than \(\log N\). At fixed positive \(\rho\), the deterministic concatenated code gives the full linear endpoint. These lower and upper bounds do not determine the exact sublinear-codimension tradeoff.

The proofs concern the unknown assignment after the public instance and its sketch are supplied. A simulation of unrestricted SAT decision, under the external premise \(\mathrm P=\mathrm{BQP}\), remains a separate requirement.

## Reproduction

    python3 -B experiments/check_constructing_high_rank_clause_search_sketches.py
    python3 -B experiments/check_linear_sketches_and_partial_native_parity_blocks.py

The compiler checker independently evaluates 6,912 field symbols over 848 complete messages, checks 31 truncated ranks, 442 power identities, excludes 91,322 low-weight words and exhausts 3,396 binary words in the manageable power-code fixtures. It also checks 540 fixed-rate combinations, 1,081 exact random-radius budgets and 12 large integer parameter enclosures. Those enclosures use lengths \(2^j-1\) through \(j=4096\) and certified arithmetic without materializing the enormous matrices. The second program checks the full native conditioning for actual finite sketches. [Deterministic compiler](../experiments/constructing_high_rank_clause_search_sketches.py) · [Independent code and budget checks](../experiments/check_constructing_high_rank_clause_search_sketches.py)
