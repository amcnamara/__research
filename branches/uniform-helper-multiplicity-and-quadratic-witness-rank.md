# How many quadratic equations can uniform helper fibers save?

On explicit degree-three verifier prints, exactly \(\log_2 k\) residual quadratic equations are necessary and sufficient even if a solver may give every complete witness \(2^u\) preimages for an arbitrary \(u\). At that optimal rank the smallest possible \(u\) is \(2(k-1)-\log_2 k\). Here \(k\ge2\) ranges over powers of two. The construction gives an exact expected-polynomial sampler for the complete named words and an explicit projection back to the original comparator input. [Construction](../experiments/uniform_quadratic_witnesses_on_comparator_prints.py) · [Parsimonious bound and original decoder](quadratic-carry-rank-through-the-original-boolean-verifier.md)

## A count invariant insensitive to binary padding

Let \(w(n)\) be the minimum number of signed powers of two whose sum is the positive integer \(n\), with \(w(0)=0\). Equal exponents in a minimal representation cannot cancel or occur twice with the same sign. Either operation would shorten the representation. Therefore \(w(2n)=w(n)\) and
\[
 w(2n+1)=1+\min(w(n),w(n+1)).
\]
Suppose a single reduced quadratic chart on \(d\) binary coordinates has \(s\) equations and \(2^f\) uniform restorations. Suppose also that every one of the \(M\) target words has exactly \(2^u\) preimages. Then
\[
 2^{u+s}M=2^f\sum_{\lambda\in\mathbb F_2^s}G_\lambda .
\]
Every nonzero quadratic sum \(G_\lambda\) is a signed power of two, and \(G_0=2^d\). Multiplication by a power of two preserves signed weight. Consequently
\[
 w(M)\ \le\ 2^s
\]
for every such chart, even with unbounded \(u\). This requires only the count identity. It allows arbitrary restoring and target-decoding algorithms.

## The optimal rank and multiplicity on a growing family

Set \(M_k=(4^k-1)/3\). Its binary expansion has a one in every even position from zero through \(D=2(k-1)\). This is its **unique** minimal signed representation and \(w(M_k)=k\). To verify uniqueness, put \(M_0=0\) and use \(M_j=4M_{j-1}+1\). Inductively \(w(M_j)=w(M_j+1)=j\) for \(j\ge1\). Indeed \(w(M_j+1)=w(2M_{j-1}+1)=j\) by the odd recurrence (also for \(j=1\)). In representing \(M_j\), the low digit \(+1\) leaves \(2M_{j-1}\) after division by two, of weight \(j-1\). The choice \(-1\) leaves \(2M_{j-1}+1\), of weight \(j\). The first choice is forced, and division by two again reduces to \(M_{j-1}\).

Choose \(k=2^s\). Any quadratic chart for \(M_k\) with uniform binary multiplicity must have rank at least \(s\). At rank \(s\), all \(k\) Gauss sums must survive, and their powers in \(2^f\sum_\lambda G_\lambda\) must give the unique minimal signed expansion of \(2^{u+s}M_k\). The largest exponent is \(f+d\), since \(G_0=2^d\) and \(|G_\lambda|\le2^d\). The smallest is \(u+s\), and is at least \(f+\lceil d/2\rceil\) by the polar-rank formula. The exponent range is \(D\), so
\[
 f+d=u+s+D,\qquad u+s\ge f+\lceil d/2\rceil.
\]
Thus \(d\ge2D\) and \(u\ge D-s+f\). In particular, the logarithmic-rank realization still needs a linear number of bits of uniform multiplicity.

For attainment take \(s\) independent equations \(x_j\cdot y_j=0\) on pairs of binary vectors of widths \(t_j=2^{j+1}\) for \(0\le j<s\). Each equation produces one digit in an alphabet of size \(2^{t_j}+1\). Nonzero \(x_j\) yields its own integer value, and \(x_j=0\) yields either zero or \(2^{t_j}\) according to the first bit of \(y_j\). Every digit has \(2^{t_j-1}\) preimages. The product of the alphabet sizes is
\[
 \prod_{j=0}^{s-1}(1+4^{2^j})=1+4+\cdots+4^{k-1}=M_k.
\]
Read the digits as a mixed-radix integer. Since \(\sum_jt_j=D\), the uniform multiplicity is exactly \(2^{D-s}\). Independent rejection of each nonorthogonal pair uses fewer than two expected trials per digit. The chart has \(d=2D\) and no free restorations.

## Recovering complete verifier words

Take the original Boolean verifier to be an unsigned binary comparison with \(M_k-2\). Process bits from low to high. When the current bound bit is zero, the next less-than flag is the previous flag AND the complement of the input bit. For bound bit one, use OR instead. Each gate is printed as the four proper signed triples excluding the four inconsistent flag values. A fixed initial zero and final one are imposed with four ternary rows each using two existing input sites. Every input below the bound has exactly one full assignment to the flags. The number of bits and the size of the proper Boolean verifier are \(O(k)\).

Its pure, one-order degree-three addition print consequently has exactly \(M_k\) named witnesses. For a label below \(M_k-2\), evaluate the comparator flags and the compiler in its computational phase. The last two labels select the two constant references. This realizes the exact count and both optimal parameters on the actual native clause list. The computation works because the interval has a known efficient conversion from its rank to a witness. Supplying only the cardinality of an arbitrary SAT solution set would leave this conversion open. Independent uniform witnesses from this generator are also valid inputs to the existing exact completion of the balanced physical template at fixed retained order. [Physical completion theorem](completing-uniform-witnesses-on-the-balanced-physical-template.md)

The finite checker independently enumerates minimal signed expansions, computes all character sums through \(k=16\), and enumerates all orthogonal input fibers and scores each distinct complete printed word for \(k=2,4\). [Exact checks](../experiments/check_uniform_quadratic_witnesses_on_comparator_prints.py)
