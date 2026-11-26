# One cut evaluation for existential witnesses with a sharp probe budget

Let a verifier have \(n\) witness bits and write \(W\) for its set of accepting strings. The source of randomness and the number of calls to the verifier on each nondeterministic branch can both be charged. With \(N=2^n\) truth bits, budget \(b\ge1\) and \(R\) equally likely seeds, the optimal worst-case number of false-negative seeds is exactly
\[
                  \min\{R,\lceil N/b\rceil-1\}
                  \qquad (1\le R\le 2^b+1).
\]
This is an oracle statement. Each seed produces the parity of a verifier that can probe the unknown truth bits adaptively at most \(b\) times per nondeterministic branch. All seeds must produce zero on the empty set. The optimum allows arbitrary internal computation. The construction achieving it is uniform and polynomial in \(n,b\) and the size of the original, explicitly supplied verifier. It gives a single graph on which **every edge is evaluated at the same fixed non-Boolean element of** \(\mathbb F_4\). The result of that cut evaluation is a bit. The formula also holds for an arbitrary address range of length \(N\) by rejecting guesses outside the range.

Randomized reductions from NP to parity, including efficient constructions through error-correcting codes and amplification to high success probability, are established. The quantity determined here is the exact minimax resource tradeoff for this probe model and seed range, with the matching compiler into the tied cut evaluation. The construction detects witnesses via sums and tuples. It does not require a unique witness to survive. Priority for the coding and probabilistic-polynomial statements is unclaimed. [Naik, Regan and Sivakumar, journal version, 1995](https://cse.buffalo.edu/~regan/papers/pdf/NRS95.pdf) · [Dell, Kabanets, van Melkebeek and Watanabe, discussion of parity amplification, §1.3](https://www2.cs.sfu.ca/~kabanets/papers/DKMW.pdf) · [Fixed-point cut compiler, DC-PROJECTION and DC-COLOR](diagonal-cut-projection.md)

## The uniform upper bound

Take \(F=\mathbb F_{2^b}\) with polynomial basis \(e_i\), \(0\le i<b\), in which \(e_0=1\). Regard addresses as integers starting at zero. Set \(D=\lceil N/b\rceil-1\) and
\[
               P_W(T)=\sum_{w\in W}e_{w\bmod b}T^{\lfloor w/b\rfloor}.
\]
This packs the truth table injectively into coefficients of degree at most \(D\). At each selected finite seed \(t\in F\), form its evaluation. An additional seed at infinity uses the coefficient of \(T^D\). A nonzero polynomial vanishes at at most \(D\) of these projective points. Indeed, if its leading degree is below \(D\), it has at most \(D-1\) finite roots and vanishes at infinity. Choose any \(R\) distinct points of this list. Empty sets vanish everywhere. For \(R=2^r\le 2^b\), exactly \(r\) random bits sample the first \(R\) finite points. For other \(R\) the theorem uses a uniform draw from the stated finite set.

Write \(a_t(w)\) for a single witness's contribution at the chosen seed. For the infinity seed it is zero outside the last coefficient block. The bit testing the field sum is
\[
    P_W(t)^{2^b-1}=\prod_{j=0}^{b-1}\sum_{w\in W} a_t(w)^{2^j}.
\]
Give the parity verifier \(b\) independently guessed witness strings. It accepts when all strings pass the source verifier and the coefficient of \(e_0\) in \(\prod_{j=0}^{b-1}a_t(w_j)^{2^j}\) equals one. The expansion and binary linearity give the displayed bit, including when some guessed strings coincide. Powers of \(t\) at an address are computed with repeated squaring from its \(n\)-bit exponent. Field addition, products and Frobenius powers use polynomial-size binary circuits. A degree-\(b\) irreducible polynomial over \(\mathbb F_2\) can be constructed in deterministic polynomial time. The parity verifier therefore has polynomial size without materializing its exponentially many truth bits. DC-PROJECTION turns it into one simple, connected, bipartite, subcubic graph and preserves the exact bit at the fixed \(\mathbb F_4\) point. The growing field is used inside the verifier. [Shoup, *New algorithms for finding irreducible polynomials over finite fields*, 1990](https://www.shoup.net/papers/detirred.pdf) · [DC-PROJECTION](diagonal-cut-projection.md)

With \(r=b\), the smallest positive \(r\) satisfying \(r2^r\ge 2^{n+k}\) gives error at most \(2^{-k}\). It has \(r=n+k-\log_2(n+k)+O(1)\) for \(n+k\ge2\). This is a randomized polynomial-time many-one reduction when \(k\) is polynomially bounded. After a successful decision evaluation, at most \(n\) further evaluations recover an actual source witness with the same seed. At each prefix test its zero child with the **original address weights**. If its sum is zero, the other child's sum equals the nonzero parent sum. Verify the resulting string with the original predicate.

## The lower bound, including nonlinear adaptive probes

For a fixed seed and fixed nondeterministic tape, each computation is a Boolean decision tree of depth at most \(b\) in the source truth bits. An accepting leaf has indicator given by a product of its queried literals. Summing over its leaves and all tapes gives a binary multilinear polynomial \(p\) of degree at most \(b\), with \(p(0)=0\). Fix any \(m\le R\) seeds with \(bm<N\). The polynomial
\[
                         1+\prod_{j=1}^m(1+p_j)
\]
has degree at most \(bm\). OR on any chosen \(bm+1\) of the addresses, after setting every other bit to zero, has multilinear degree \(bm+1\). These functions agree at zero and must differ at some nonempty subset of those chosen addresses. All \(m\) seeds miss that subset. Take \(m=\min(R,D)\); when \(m=0\) the lower bound is immediate. In particular a short deterministic seed list can have an adversarial witness set with at most \(bm+1\) strings. The lower bound applies when all access to the source predicate passes through its truth-bit oracle. A compiler inspecting the syntax of a circuit may use other information.

For a nonuniform distribution on at most \(R\) seeds, choose the \(m\) heaviest seeds in the same proof. Their total probability is at least \(m/R\), so uniform sampling also attains the minimax error among distributions of that support size.

For every seed budget, there is also an error floor. When \(b\le N\), a nonzero Boolean polynomial of degree at most \(b\) has support of size at least \(2^{N-b}\). One proof takes a maximum-degree monomial, fixes all variables outside it arbitrarily, and observes that its coefficient survives. Each resulting subcube contains a nonzero value. Apply this to \(1+p\), then average over nonempty truth tables. The worst-case false-negative probability is at least \((2^{N-b}-1)/(2^N-1)\). With no restrictions on randomness or construction cost this floor is exact. Choose a uniform codimension-\(b\) binary linear space in the truth-table domain and accept outside it. The OR of its \(b\) parity checks uses at most \(b\) source probes per branch by parity sums and products. Symmetry makes every nonzero truth table lie in the same fraction of the spaces. Describing a generic such space takes exponentially many bits in \(n\).

There is a uniform approach to this floor using fewer probes than the field dimension. Take \(s\ge b\), form the packed polynomial over \(\mathbb F_{2^s}\) with blocks of size \(s\), and sample independent uniform field elements \(t,u\) using \(2s\) random bits. Test whether any of the first \(b\) binary coordinates of \(uP_W(t)\) equals one. Each coordinate is a parity sum of single-witness bits; their OR is one plus the product of their complements, implemented with at most \(b\) source probes. Conditioned on a nonzero evaluation the scaled result is uniform, giving error at most
\[
     2^{-b}+(1-2^{-b})\min\!\left(1,
                    \frac{\lceil N/s\rceil-1}{2^s}\right).
\]
In particular two source probes per branch suffice for error at most one third with \(2n+O(1)\) random bits. The sharp small-seed theorem and the unrestricted-seed error floor measure different constraints.

## An extra seed in characteristic two

If \(2b<N\le3b\), the exact finite-seed result extends to \(R=2^b+2\). Besides the projective evaluations use the linear coefficient of the packed quadratic \(A+BT+CT^2\) as an additional seed. When \(B\ne0\) this does not add a miss. When \(B=0\) and \(C\ne0\), squaring is bijective and there is only one finite root; the leading coefficient is nonzero. For a nonzero constant the two exceptional seeds are its only zeros. Thus every nonempty set has at most two missed seeds, which matches the same lower bound. These are the conic and nucleus coordinates of the usual even-characteristic projective-plane hyperoval.

## Deterministic multiplicity promises

For a promised witness set that is either empty or has size **nonzero modulo \(2^h\)**, one evaluation gives an exact deterministic reduction with \(B=\min(N,2^h-1)\) probes per branch. It runs in polynomial time when \(B\) is polynomial in the source length. Guess a length from 1 through \(B\) and a strictly increasing tuple of that many witnesses, requiring a unique length encoding and zero padding on every unused bit. Checking membership of every entry gives parity
\[
                         \sum_{j=1}^B { |W|\choose j}\pmod2.
\]
In characteristic two the coefficients up to degree \(2^h-1\) in \((1+T)^{|W|}\) agree with those of \((1+T)^{|W|\bmod 2^h}\). The sum of their positive-degree coefficients is one exactly for a positive residue, by evaluation at \(T=1\). On the subcube of any \(B\) addresses, every nonzero weight is promised. Hence the degree of OR on this subcube proves that \(B\) is optimal for deterministic oracle parity verifiers. This includes arbitrarily large even multiplicities when \(h\ge2\). Similarly, a promise of at most \(K\) witnesses admits an exact deterministic budget \(\min(K,N)\), by summing tuples of these lengths.

### Exact cost for every modulus

Write \(m=Hu\ge2\), where \(H\) is a power of two and \(u\) is odd. For the promise that the witness set is empty or has size nonzero modulo \(m\), the optimal deterministic oracle parity budget is
\[
                      d_m(N)=\max_{0\le M\le N}
                         \{M-H\lfloor M/m\rfloor\}.
\]
For odd \(m\) this is \(N-\lfloor N/m\rfloor\). For powers of two it is \(\min(N,m-1)\). For fixed \(m\) its asymptotic coefficient of \(N\) is \(1-1/u\), so the fixed moduli admitting polynomial deterministic branch-probe budgets in the witness bit length \(n\) are precisely the powers of two.

The condition at the empty truth table matters. For coprime moduli Beck and Li study the minimum degree of a polynomial supported on the divisible weights and nonzero somewhere. Their Theorem 3.4 gives a lower bound of half the dimension. The empty-or-positive promise here fixes the nonzero value of the rejecting polynomial at the origin. [Beck and Li, Theorem 3.4, 2013 preprint](https://arxiv.org/pdf/1304.0713)

**Lower bound.** Let \(p\) be the acceptance polynomial of degree at most \(d\), and let \(q=1+p\). It takes value one at zero and vanishes on each weight nonzero modulo \(m\). Restrict all but any \(M\) truth-table entries to zero and form the ordinary weight enumerator over \(\mathbb F_2\),
\[
                         Q(T)=\sum_x q(x)T^{|x|}.
\]
Its constant term is one, and \(Q=A(T^m)\) for a polynomial \(A\) of degree at most \(\lfloor M/m\rfloor\). Each square-free monomial of degree \(j\) in \(q\) contributes exactly \(T^j(1+T)^{M-j}\) to this enumerator. Hence the multiplicity of the root one is at least \(M-d\) when that number is positive. If one has multiplicity \(s\) in \(A\), its multiplicity in \(A(T^m)\) is exactly \(Hs\), since \(T^m+1=(T^u+1)^H\) and \(T^u+1\) has a simple root at one. This includes \(s=0\). Maximizing the resulting bound on \(d\) proves the claim in one direction.

**Matching construction.** Set \(h=H-1\). On \(m+2h\) Boolean variables define the symmetric function \(f\) accepting the two weights \(h\) and \(m+h\). Its square-free coefficient at a monomial of size \(j\) is
\[
                    {j\choose h}+{j\choose m+h}\pmod2
\]
by the Boolean Möbius transform. Both terms vanish unless the low binary digits at the one positions of \(h\) are also one in \(j\), as follows from the binary factorization of \((1+T)^j\). Among \(m\le j\le m+2h\) only \(j=m+h\) meets this condition, and there the terms cancel. For \(H=1\) this range consists of \(j=m\) alone. Thus \(\deg f\le m-1\).

For each \(k\ge0\) construct an indicator \(q_k\) on \(km+h\) truth bits with \(h\) distinguished final positions. It equals one at zero, has support only on weights divisible by \(m\), and has degree at most \(k(m-H)+h\). Begin with the all-zero indicator on the \(h\) positions. Given the old ordinary bits \(A\), old final bits \(Z\), fresh \(m\)-bit block \(B\), and fresh \(h\) final bits \(Y\), put
\[
               q_{k+1}(A,B,Y)=
               \sum_{Z\in\{0,1\}^h}q_k(A,Z)\,
                         f({\bf1}-Z,B,Y).
\]
A surviving contribution requires \(|A|+|Z|=0\pmod m\) and \(|B|+|Y|=|Z|\pmod m\). Hence the external weight is divisible by \(m\). On the all-zero external assignment, the only potentially contributing old final string is zero, since \(h<m\); that contribution equals one. Summing a binary multilinear polynomial over all \(Z\) retains exactly its terms containing every \(Z\) variable and deletes these variables. The degree therefore grows by at most \((m-1)-h=m-H\).

Write \(N=km+r\) with \(0\le r<m\). For \(k\ge1\) the maximum in the theorem is \(k(m-H)+\max(r,h)\): the last point of the preceding complete interval is \(km-1\), and earlier complete intervals have no larger maximum. For \(r<h\) fix \(h-r\) final coordinates of \(q_k\) to zero. For \(r\ge h\) append \(r-h\) coordinates and require all of them to be zero. These give exactly the stated upper degree. When \(k=0\), the all-zero indicator on the \(N\) bits suffices and has degree \(N\).

Any binary polynomial of degree \(d\) is the parity of a nondeterministic verifier with at most \(d\) truth-bit probes per branch, by guessing a monomial with nonzero coefficient and checking every factor. For these polynomials the coefficient calculation is uniform, with time polynomial in \(N,m\). In fact \(q_k(A,Z)\) depends on the old final bits only through their weight. There are an odd number \(\binom{h}{z}\) of such strings of every weight \(0\le z\le h\). The recurrence at a fresh final weight \(y\) thus selects the unique old weight \(z=(|B|+y)\bmod m\) if \(z\le h\), and gives zero otherwise. Starting with final weight \(y\), run backwards through the blocks, testing this residue bound at each step and requiring initial weight zero. To find the coefficient indexed by \(S\), sum this acceptance over assignments supported in \(S\). A dynamic program stores the parity at each of the \(H\) possible residues; a block containing \(v\) allowed bits contributes each weight \(j\) with parity \(\binom vj\). The restricted or pinned positions in the last paragraph are handled directly. At the outside, use \(1+q\) as the parity decision bit. For fixed \(u>1\) the proven probe count itself is exponential in \(n\). The simple tuple compiler above supplies the polynomial-time realization for fixed powers of two.

Under this same promise a randomized compiler with \(b\) probes per branch and \(R\) seeds has at least \(\min(R,\lceil d_m(N)/b\rceil-1)\) simultaneously missed seeds on some promised nonempty table. Combining that many seed predicates by OR would otherwise yield a deterministic promise solution of degree below the proved optimum.

### Changing the counting characteristic

The same optimum holds over **every field of prime characteristic \(p\)** for the minimum degree of a polynomial that equals one at the origin and vanishes at every weight nonzero modulo \(m\). In the formula take \(H=p^{v_p(m)}\). For the lower bound replace the weight enumerator by \(\sum_x q(x)(-T)^{|x|}\). A monomial of degree \(j\) now contributes \((-T)^j(1-T)^{M-j}\). The root-multiplicity argument applies since \(T^m-1=(T^u-1)^H\).

For the upper bound set \(h=H-1\). Give the local factor \(f\) values one at weight \(h\) and \((-1)^{m+1}\) at weight \(m+h\), and zero elsewhere. Its degree-\(j\) coefficient is \((-1)^{j-h}\bigl(\binom jh-\binom j{m+h}\bigr)\) for \(j\ge h\). The low base-\(p\) digits of \(h\) are all \(p-1\), so for \(m\le j\le m+2h\) only \(j=m+h\) can contribute and both binomial coefficients there are one modulo \(p\). This digit rule follows by expanding \((1+T)^j\) using Frobenius in base \(p\). Insert the sign \((-1)^{|Z|}\) into the port sum. This signed sum annihilates every term missing a port variable and preserves the value one at the origin. The same degree and support proof follows. In fact \((-1)^z\binom{H-1}{z}=1\pmod p\), so the residue-state computation still uses a single allowed previous weight, with the local scalar supplied by \(f\).

For parity machines every nonzero residue equals one. At an odd counting prime the pointed formula gives the exact multiple-probe cost for verifiers that must output residue **one** on each promised yes instance and zero on the empty instance. If any nonzero residue is permitted on yes instances, raising the acceptance polynomial to \(p-1\) yields the same lower bound divided by \(p-1\), rounded up. For a pure power of the counting prime the signed tuple formula \(\sum_{j=0}^{H-1}(-1)^j\binom{|W|}{j}\) gives the zero-residue bit in polynomial time for fixed \(H\), by reduction of \((1+T)^{|W|}\) modulo \(T^H\) and evaluation of the resulting polynomial at \(-1\). In particular, at each fixed counting prime the fixed-modulus polynomial/exponential dichotomy is unchanged. This corollary concerns Boolean-cube polynomials and modular counting verifiers. The graph compiler used above realizes the binary case.

With unrestricted SAT, DC-COLOR makes deterministic polynomial-time many-one reduction to the single numerical zero test equivalent to \(\mathrm{NP}\subseteq\oplus\mathrm P\). A deterministic polynomial-time evaluator on these graphs would give \(\mathrm{RP}=\mathrm{NP}\) by the randomized construction. Deterministic polynomial time for unrestricted SAT remains open.

The [finite checker](../experiments/witness_probe_isolation.py) enumerates truth sets, verifies the worst miss count for each seed-prefix length, independently expands the accepting witness tuples, tests same-seed witness recovery and verifies the multiplicity and projected-coordinate identities. It also solves the deterministic promised problem independently in small dimensions by binary linear elimination over all possible witness truth tables.

Validation covered 72,100 truth-table/seed pairs, 348 seed-prefix lengths, 2,148 literal tuple expansions, 8,224 successful search recoveries, 48,776 arbitrary polynomial seed multisets, 1,080 scaled-projection failure counts and 1,542 binomial identities. Independent elimination recovered the optimum in 132 dimension/modulus pairs. Möbius transformation confirmed the degrees of 137 constructed polynomials, including the 19-coordinate, three-block instance at modulus six. Signed Möbius transforms also verified 220 constructions over the fields of orders three and five.
