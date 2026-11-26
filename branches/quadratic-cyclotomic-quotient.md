# A norm-four Euler coefficient that preserves every cyclotomic sign test

Let \(F\) be the given Boolean formula on \(n\ge1\) bits, \(N=\#F\), and \(q_j\) the original \(2n\) distinct odd literal primes. Put \(M=\prod_j q_j\). There is a uniform polynomial-size quotient of the cyclotomic scheme and an auxiliary quadratic field, both constructible from this input. For every original multiquadratic query \(C\) of dimension \(c\), the modified scheme has the same parity of the number of field components as the original query. Its ordinary Dirichlet coefficient at **four** and its reciprocal Euler factor at the prime two, evaluated at \(s=2\), are respectively

\[
                 a_4=2^{n+c}N,\qquad R=(15/16)^{2^{n+c}N}.
\]

These two formulas are unconditional. With the project's AZ-DIR dependency the modified and original signs agree at \(3/4\); their limiting signs immediately left of one also agree without that dependency. The construction changes the Euler coefficients while preserving the individual tests that determine sign density. [Original scheme, query and analytic dependency](cyclotomic-sign-density.md)

## A canonical quotient and a disjoint field

Let \(\Gamma=(\mathbb Z/M)^\times\) act by powering the roots of unity. Quotient the finite scheme \(X_F\) by its subgroup \(\Gamma^2\) of squares. On the component indexed by satisfying support \(S\) of size \(n\), the quotient replaces \(K_S=\mathbb Q(\zeta_{\prod_{j\in S}q_j})\) by its maximal multiquadratic subfield

\[
 B_S=\mathbb Q(\sqrt{q_j^*}:j\in S),\qquad q_j^*=(-1)^{(q_j-1)/2}q_j.
\]

Indeed, CRT gives an independent cyclic group of order \(q_j-1\) on each selected coordinate, and its quotient by squares is quadratic. The independent square classes give \([B_S:\mathbb Q]=2^n\). Every subfield of \(K_S\) lying in the multiquadratic \(L_C\) already lies in \(B_S\). Hence \(K_S\cap L_C=B_S\cap L_C\). The degree \(2^n\) is minimum among equivariant quotients of this orbit preserving all original queries. If another quotient field \(D\subseteq K_S\) loses a quadratic character \(\chi\) supported in \(S\), take \(C\) spanned by \(\chi\) and \(n-1\) independent vectors supported outside \(S\). This is the kernel of an allowed \(n\)-by-\(2n\) matrix. Its intersection with the coordinate space on \(S\) is exactly the line of \(\chi\); the numbers of split components are two for \(K_S\) and one for \(D\). Thus all preserved characters force \(B_S\subseteq D\). [Cyclotomic character groups and their fields](https://math.mit.edu/classes/18.785/2019fa/LectureNotes20.pdf)

Use the auxiliary field \(L_0=\mathbb Q(\sqrt{1+4M^2})\), presented by \(u^2-u-M^2=0\). Its discriminant parameter lies strictly between \((2M)^2\) and \((2M+1)^2\), is coprime to \(M\), and is \(5\bmod 8\). Its squarefree part therefore has an odd prime divisor outside \(M\). That prime ramifies in \(L_0\), whereas \(\mathbb Q(\zeta_M)\) is unramified there. Thus \(L_0\cap\mathbb Q(\zeta_M)=\mathbb Q\); the construction requires no factorization of \(1+4M^2\). The polynomial at two is \(u^2+u+1\), so two is inert and unramified in \(L_0\). Replacing the original base field by \(L_0L_C\) leaves \(B_S\cap L_0L_C=B_S\cap L_C\), by linear disjointness. Since the extensions are abelian, each support has exactly its original number \([K_S\cap L_C:\mathbb Q]\) of field factors. [Ramification and Frobenius in quadratic and cyclotomic fields](https://math.mit.edu/classes/18.785/2017fa/LectureNotes7.pdf)

The quotient has a presentation of polynomial bit length even at the prime two. Give coordinate \(j\) an idempotent \(b_j\) and a variable \(t_j\), with

\[
       (1-b_j)t_j=0,\qquad b_j\bigl(t_j^2-t_j+(1-q_j^*)/4\bigr)=0 .
\]

When \(b_j=0\) it has its one inactive value, and when \(b_j=1\) it gives the quadratic field. The separate bit keeps the two cases disjoint at two. Require exactly one active flag per literal pair and run \(F\) on the flags. The generic scheme has exactly the stated quotient orbits. Each active quadratic is étale at two. A basis of \(C\) supplies \(c\) additional independent quadratic equations of the same integral shape using products of the \(q_j^*\); append the displayed equation of \(L_0\). Circuit gates on flags have uniquely determined Boolean outputs. The full list of equations can be written without finding any satisfying support.

## The positive Euler factor

After this base change the total rational degree above each satisfying support is \(2^{n+c+1}\), the product of the quotient and base degrees. Every field component is multiquadratic, unramified at two, and contains \(L_0\). Its Frobenius at two is nonidentity by restriction to \(L_0\) and has order at most two. Hence each prime above two has residue degree **exactly two**, giving half the total degree as the number of primes there. The whole local factor is \((1-4^{-s})^{-2^{n+c}N}\). There are no norm-two prime ideals, so the ordinary coefficient of \(4^{-s}\) is exactly \(2^{n+c}N\), also for the global Dirichlet series. Equivalently there are no \(\mathbb F_2\)-points and exactly \(2^{n+c+1}N\) points over \(\mathbb F_4\). Every active quadratic has two roots in the latter field. [Unramified decomposition and residue degree](https://www.jmilne.org/math/CourseNotes/ANT210.pdf)

Pin dummy input bits to zero to ensure \(n\ge6\). If \(N=0\) the reciprocal factor at \(s=2\) is one. If \(N\ge1\) it is at most \((15/16)^{64}<e^{-4}<1/8\). A deterministic additive \(1/8\) estimate on these succinct equations decides SAT by thresholding at \(1/2\). Conversely a SAT decider gives such an estimate by returning one or zero. The reciprocal of the global zeta function at two obeys the same separation since every other reciprocal Euler factor lies in \((0,1]\). Thus a single positive Euler factor on this family has an unconditional deterministic approximation criterion equivalent to \(\mathrm{P}=\mathrm{NP}\). There is no increasing exponent applied to the zeta function and no requirement to construct a splitting prime. Exact extraction of \(a_4\) from the succinct input computes the full witness count in one call.

A variant using literal primes at least five works at three without \(L_0\). All active quadratics split over \(\mathbb F_9\); every satisfying support contributes at least \(2^{n-1}\) prime ideals above three, of norms \(3\) or \(9\). Its reciprocal factor at \(s=2\) is therefore at most \(\exp(-2^{n-1}/81)\) for any positive instance, which is below \(1/8\) for \(n\ge10\). The norm-four construction keeps the original prime assignment.

## What the original gamma and conductor inputs can measure

For the original unquotiented \(X_F\), set \(W=\sum_{S}\varphi(\prod_{j\in S}q_j)\), summed over satisfying supports, and let \(W_j\) restrict the same sum to \(S\ni j\). At \(q_j\) the complex permutation module of embeddings, restricted to inertia, is

\[
       (W-W_j)\mathbf 1\ \oplus\
       \frac{W_j}{q_j-1}\operatorname{Reg}(C_{q_j-1}).
\]

At primes outside \(M\) inertia acts trivially. At infinity it is \((W/2)\operatorname{Reg}(C_2)\), since each original field is totally imaginary. The inertia formula follows from the CRT action on each primitive orbit: inertia operates regularly on its \(j\)-th factor when that literal is selected. Base change as a rational étale algebra tensors the module with the embedding module of the supplied field. Consequently all archimedean factors and all finite Artin conductors, even after fixed additional twists or operations on the representation such as tensor or exterior powers, depend on \(F\) only through these weighted unary marginals.

For example, the discriminant exponent at \(q_j\) of the original base change by \(L_C\), divided by \(2^c\), is

\[
   \left(1-\frac1{q_j-1}\right)W_j+
   \tfrac12\,\mathbf1_{\{C\text{ has nonzero projection at }j\}}(W-W_j).
\]

The inertia is tame, and the conductor of a permutation module equals its degree minus its inertia-invariant dimension here. For the singleton support \(S=\{1,3\}\) in four coordinates, the two codes spanned by \(1100,0011\) and by \(1010,0101\) have full coordinate support and dimension two. They give identical gamma and conductor data, but their intersections with the coordinate space on \(S\) have dimensions zero and one. Their individual signs therefore differ under AZ-DIR.

Even extracting the original archimedean degree \(W\) is #P-complete under a one-call metric reduction, for the original consecutive odd primes paired in order. Replace each of the \(n\) input bits by the parity of \(k=3n+3\) fresh bits. Under the distribution that weights each new bit by \(q_j-1\) on its chosen literal, its bias has magnitude at most \(1/3\): if the adjacent primes are \(q<q'\), Bertrand's postulate gives \(q'\le2q-1\). Each decoded parity has bias at most \(3^{-k}\), independently across blocks. Let \(W_{\rm all}\) be the product of the sums of the two literal weights per new bit. For the transformed verifier, \(2^n W/W_{\rm all}\) differs from its original count \(N\) by at most \(2^n(\exp(n3^{-k})-1)<1/2\). Round to the nearest integer. All numbers and the parity-block circuit have polynomial bit length. Membership in #P follows by guessing a satisfying word and one of \(q_j-1\) labels per selected coordinate. The reduction also works on always-satisfiable inputs by first adjoining a bit whose zero branch accepts every input, then subtracting \(2^n\). Thus the original completion data confine the query dependence to unary information while still demanding weighted model counting from the formula.

The finite checker compared the actual original cyclotomic and modified quadratic embedding orbits on 268 support-code pairs, using every binary code in four coordinates. Direct Frobenius cycle enumeration over the quadratic charts verified the norm-four coefficient on 1,072 formula-code pairs. Integer parity-block recurrences verified the rounding reduction on 192 truth tables through six variables. [Checker](../experiments/quadratic_cyclotomic_quotient.py)
