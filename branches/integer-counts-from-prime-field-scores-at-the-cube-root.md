# Counting all witnesses from random prime-field scores at the cube-root scale

Let \(p(N)\) be the least prime at least \(32N^{1/3}\). Suppose a uniform evaluator returns the exact witness scalar \(\sum_{x:F(x)}\prod_i u_i(x_i)\) with probability at least \(2/3\) for each connected proper ternary input \(F\) on \(N\) named variables of maximum occurrence eight. The probability is joint over independent uniform projective activities in \(\mathbb F_{p(N)}\) and the evaluator's randomness. Then a randomized polynomial-time reduction to the evaluator returns the **full integer \(\#\mathrm{SAT}\)** of any input with probability at least \(2/3\). Conversely, access to bounded-error exact integer \(\#\mathrm{SAT}\) gives the requested evaluator. These statements apply to classical or quantum algorithms. They concern exact average-case score agreement.

On the small-field side, the unrestricted-incidence support bound is \(\exp[-N/(224(q+1)^3)]\) in every characteristic. Here the connected examples attaining support \(\exp[-\Theta(1/(q+1)+N/(q+1)^w)]\) for \(w=2,3\) extend to **all finite fields**. The arithmetic distinction at the upper side is consequential. Varying the field characteristic on the single fixed schedule above permits integer reconstruction. With only characteristic two the recovered unweighted sum is a parity. [Uniform support theorem](the-cube-root-field-threshold-at-unrestricted-clause-occurrence.md) · [Characteristic-two reduction](typical-zero-scores-and-ternary-path-padding-for-three-cnf.md)

## The padding estimate in arbitrary characteristic

On a consecutive path forbid both constant words on each triple. For site activity \((a,b)\) the four last-pair amplitudes update by
\[
 T(a,b)(A,B,C,D)=(aC,\ b(A+C),\ a(B+D),\ bB).
\]
These are ordinary field sums. When \(ab\ne0\) the transfer is invertible in every field. A live state can be killed only at a pinned activity. The relevant two normal spaces are spanned respectively by \(e_3,e_2+e_4\) and \(e_1+e_3,e_2\).

For completeness, for a row space \(S\) let \(p_j(S)\) be the probability that a live state at step \(j\) annihilates \(S\). Let \(A_0,A_1\) be the transposes of the two pinned transfers, and set \(S_i=A_iS,\ J=S_0+S_1\). Define \(P\) as the sum of the images of the rows of \(S\) supported on the odd coordinate positions under \(A_0\) and those supported on the even positions under \(A_1\). For \(z=1/(q+1)\),
\[
 p_{j+1}(S)\le p_j(J)+z\bigl(
 [\dim S_0<2]p_j(S_0)+[\dim S_1<2]p_j(S_1)+[\dim P<\dim S]p_j(P)\bigr).
\]
At a pin a two-dimensional image leaves no live output satisfying the tests. At a nonpin, unless both coefficients vanish for every row, at most one point \((a,b)\) solves the equations, and the input must annihilate \(P\). If pure rows generate \(S\), the nonpin requires that the input annihilate \(J\). The images of the two pure planes are independent over every field, so the dimension comparison detects this case.

Initialize bounds by one on non-full spaces and zero on the full space, keeping the trivial zero-space upper bound one. For either pinned kernel the depth-five bound is
\[
  27z^2+85z^3+76z^4+21z^5\le65z^2\qquad (q\ge2).
\]
The finite certificate forms each transpose image, sum, and pure intersection by rational row reduction. In a pure intersection it moves the two forbidden coordinates to the first two columns before selecting rows with zeros in those positions. Every pivot used at these depths is \(1\) or \(-1\), so every row operation and rank in the certificate specializes unchanged in every prime characteristic. Scalar extension preserves these ranks. The executable verifies each coefficient and all the pivots. Thus the probability of a fresh kill after five preparatory transitions is at most \(130z^3\), uniformly in the earlier state. [Exact finite certificate](../experiments/characteristic_independent_nae_path_certificate.py)

Five preparatory transitions are necessary for a uniform cubic bound over arbitrary incoming states. From \((1,0,-1,1)\), each of the next three steps has one killing activity and \(q\) activities giving the next projective direction in the sequence \((-1,0,1,0),(1,0,0,0),(0,1,0,0)\). From the last direction the next two transitions have exactly one ordered pair of activities giving a fresh kill on the second. Thus fresh extinction on the fifth transition has probability \(q^3/(q+1)^5\). This is a statement about arbitrary incoming states.

There is also a direct sharp two-step terminal estimate. For two new activities \((a,b),(c,d)\), the terminal sum from an incoming state is the bilinear form with matrix
\[
 \begin{pmatrix}B+D&B+C+D\\ A+B+C&A+C\end{pmatrix}.
\]
This matrix is zero only at the zero state. A nonzero rank-one or rank-two form vanishes on \(2(q+1)-1\) or \(q+1\) projective point pairs, respectively. Starting from \((1,0,0,1)\) attains the first value for *live* terminal cancellation: the two-step vector is \((ca,da,cb,db)\). Thus the worst live terminal cancellation after two fresh sites is \((2(q+1)-1)/(q+1)^2\).

The first seven sites' nonzero truth tensor retains a nonzero score with probability at least \((1-z)^7\), by successive one-site contractions. A surviving prefix score implies a live prefix state. Adding fresh kills, terminal cancellation, and the three fixed-zero connector pads gives, conservatively, \(\Pr(D=0)\le16/(q+1)+130d/(q+1)^3\) for a padding path of \(d\) sites. For shorter paths use the successive contraction bound directly. At width two the no-adjacent-ones path has update \((X,Y)\mapsto(a(X+Y),bX)\). From a point with both \(X+Y,X\) nonzero the output is projectively uniform. From either exceptional live direction a surviving update is a coordinate axis. Consequently a live sum-zero input has probability at most \(z\), a live \(X=0\) input at most \(2z\), and each fresh kill has probability at most \(3z^2\). The same initial, terminal and pad accounting gives \(4z+3dz^2\). These statements use \(X+Y=0\) in the actual field.

The block construction in the unrestricted theorem now works unchanged: for \(K=q+1\ge256\), split into nearly equal paths of at most \(\lfloor K^w/1040\rfloor\) sites, using fixed-zero pads and clauses true on the pads to connect consecutive blocks. Each factor's failure is at most \(16/K+130d/K^w\le3/16\). There are at most \(1+2080N/K^w\) blocks. Their survival probabilities multiply exactly. At \(K<256\) a connected satisfiable path has support at least \((1-1/K)^N\), which suffices with absolute constants at these bounded orders. This proves the claimed matching scale for every finite field and both widths. [Connected construction and counts](the-cube-root-field-threshold-at-unrestricted-clause-occurrence.md#matching-support-on-connected-proper-inputs) · [Direct odd-field controls](../experiments/check_projective_path_scores_in_arbitrary_characteristic.py)

## Recovering one prime residue

Begin with a proper ternary formula. A general Boolean verifier can first be encoded parsimoniously by forcing its gate values and using fixed-zero pads to complete shorter clauses. The zero-name case can be counted directly. Use the existing parsimonious connected core with \(n\) named sites and maximum occurrence eight, including every clone and pad. Fix a prime \(p\ge256(n+1)\), and append the printed path and pads to reach \(N\ge n+6\), with \(p^3\ge16384N\). The printed scalar factors as the core scalar times the explicitly computable \(D\). Write \(P(x)\) for the core scalar at \((1,x_i)\). Its total degree is at most \(n\), and \(P(\mathbf1)=\#F\bmod p\).

Draw independent uniform \(a,b\in\mathbb F_p^n\) and sample \(P(\mathbf1+t a+t^2 b)\) at \(L=64(n+1)+1\) distinct nonzero \(t\). Each core sample is uniform on the affine chart, and different samples are pairwise independent since the two-parameter determinant is \(st(t-s)\ne0\). Use fresh projective padding activities and fresh oracle randomness at every query. Divide the true printed answer by \(D\) when nonzero and supply zero at \(D=0\). The affine chart on the core has probability at least \(1-n/(p+1)\). Even when the oracle concentrates all its errors there, the error probability at each evaluation is at most
\[
 \frac{1}{3(1-n/(p+1))}+\frac{16}{p+1}+\frac{130N}{(p+1)^3}<\frac38 .
\]
Errors are pairwise independent, so their count has variance at most \(L/4\). The sampled word has degree at most \(2n\) and unique-correction radius \(e=(L-2n-1)/2\ge31L/64\). Chebyshev bounds the chance of exceeding the radius by \(1024/(49L)<1/5\).

The implementation interpolates the received polynomial \(R\) at the sample sites with vanishing polynomial \(G\). Run Euclid until the remainder \(r\), congruent to \(vR\bmod G\), has degree at most \(2n+e\). The degree of \(v\) is at most \(e\): the multiplier starts at one and each Euclidean quotient increases its degree by the drop in the previous two remainder degrees. Thus its degree is \(L\) minus the degree of the preceding remainder. On at least \(L-e=2n+e+1\) correct sites, \(r\) agrees with \(v\) times the true curve polynomial. Their degrees force equality. Divide, check the radius and return the value at zero. This also covers the zero polynomial. [Gao's Reed–Solomon decoder](https://www.math.clemson.edu/~sgao/papers/RS.pdf) · [Prime-field implementation](../experiments/counting_witnesses_from_prime_field_scores.py)

## One schedule suffices to recover the integer

Let the old formula have \(m\le n\) names and put \(B=512(n+1)\). Enumerate primes \(B<p\le B^2\) until their product exceeds \(2^m\). There are enough. In \(\binom{B^2}{B^2/2}\), each prime power contributes at most \(B^2\) (each term in the factorial valuation difference is zero or one), and a prime above \(B\) occurs to at most the first power. The binomial coefficient is at least \(2^{B^2/2}\) by its product formula. Hence the product of primes in the interval is at least \(2^{B^2/2}/B^{2B}>2^m\). Trial division through this polynomial interval suffices.

Choose \(N=\lfloor p^3/32^3\rfloor\) separately for each prime. Then \(N\ge n+6\), \(p^3\ge32768N\), and \((p-1)^3<32^3N\le p^3\), since \(p^3-(p-1)^3>32^3\). Thus the prescribed prime \(p(N)\) is exactly the desired \(p\). Both \(N\) and the number of explicitly printed rows are polynomial in the old input length. For \(r\) selected primes take an independent majority at each prime using \(8\lceil\log_2(3r+1)\rceil+1\) runs. The per-prime failure is below \(1/(3r)\), for example by bounding the upper half of the binomial tail by \(2^\ell(1/5)^{\ell/2}\) for \(\ell\) runs. With probability at least \(2/3\) all residues are correct. Chinese remaindering yields the unique count in \([0,2^m]\), including \(2^m\) itself.

For the converse, on a prescribed prime-field input let a nondeterministic computation guess a satisfying word, compute its full product as an integer \(w\) in \([0,p-1]\), then accept on exactly \(w\) additional branches. Its ordinary accepting path count modulo \(p\) is the specified score. Parsimonious Boolean circuit encoding reduces this integer count to \(\#\mathrm{SAT}\), giving every required output bit with bounded error. A uniformly efficient quantum prime-field evaluator on this schedule would therefore compute integer \(\#\mathrm{SAT}\) with bounded error and decide SAT in BQP. Its existence is open. [Finite residue and integer recovery checks](../experiments/check_integer_counts_from_cube_root_prime_scores.py)
