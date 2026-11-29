# Verifying Simon's hidden period on every compressing table

Let \(N=2^m=2M\), \(m\ge2\). An auxiliary oracle supplies values of \(f:\mathbb F_2^m\to[M]\). An exact Simon table of period \(s\ne0\) gives a different label to each of the \(M\) pairs \(\{x,x+s\}\). Every other table is also a legal input to the search problem below. A *read* returns one complete value. A query to a specified bit costs at most one such classical read or two coherent value queries.

Consider a relation with at least one valid classical witness on **each** table. For each possible name \(u\), specify a set \(S_u\) of periods on which it can be valid. Soundness on exact tables requires that \(u\) be invalid on every exact table of period outside \(S_u\). This includes reporting the period itself, a list containing it, or a bit that splits the periods into two comparable classes. An exceptional certificate that can occur only on unstructured inputs has \(S_u=\varnothing\). A fixed classical base independent of the auxiliary table may be used throughout.

**Theorem 1.** Suppose \(|S_u|\le L\) for all names. A deterministic sound verifier using \(v\) reads has no collision-free accepting transcript if
\[
                         \binom v2 < N-1-L .
\]
If \(N-1-L\ge\nu(N-1)\) for a fixed \(\nu>0\), an everywhere-correct generator with success at least \(2/3\) and this verifier must together use \(\Omega(M^{1/3})\) quantum queries or \(\Omega(\sqrt M)\) classical queries. The numbers of valid and invalid witness names off the exact Simon family are unrestricted.

**Proof.** On a transcript reading a set \(X\) of \(k\) distinct sites without a collision, the compatible periods are precisely
\[
    (\mathbb F_2^m\setminus\{0\})\setminus\{x+x':x,x'\in X,\ x\ne x'\}.
\]
A listed difference puts two differently labeled sites in the same pair. For each surviving period the sites belong to \(k\) distinct pairs, so exactly \((M-k)!\) bijections complete the recorded labels. Repeated reads preserve this computation. Every accepting transcript for the fixed name would also accept the name at all its completions. There are at least \(N-1-\binom k2\) possible periods.

Run the generator on a uniform random function, then run the verifier and retain the addresses and values it measures. When the displayed inequality holds, every valid generated name yields a collision in these observations. The resulting algorithm succeeds with constant probability. The random-function collision theorem gives the quantum lower bound. For a randomized classical algorithm, the next unseen site has a fresh uniform value, giving a collision probability at most \(\binom{q+v}{2}/M\) for \(q\) generator reads. If the displayed inequality fails, \(v\) itself already has order \(\sqrt M\) under the balance hypothesis. [Zhandry, Theorem 1.1, v3 (2013), published in *Quantum Information & Computation* (2015)](https://arxiv.org/abs/1312.1027v3)

The exact combinatorial threshold depends on the difference set of the actual queried sites. The union of two coordinate axes of complementary dimensions \(\lfloor m/2\rfloor,\lceil m/2\rceil\) has \(2^{\lfloor m/2\rfloor}+2^{\lceil m/2\rceil}-1\) points. Every nonzero vector is a difference of two of them. For \(m\ge5\) these sites can all receive distinct labels. Such a transcript excludes every period, giving a certificate of inconsistency at the square-root scale.

### Randomized verification of a classical name

**Theorem 2.** Suppose the finder outputs a name encoded in \(w\) bits. Suppose a fresh randomized verifier reads the auxiliary table classically at most \(v\) times, accepts every valid name with probability at least \(2/3\), and accepts any given incompatible name on an exact Simon table with probability at most \(1/3\). In the balanced case of Theorem 1,
\[
 q+O((w+1)v)=\Omega(M^{1/3}) \quad\text{for a quantum finder},\qquad
 q+O((w+1)v)=\Omega(\sqrt M) \quad\text{for a classical finder}.
\]
The verifier can perform quantum computation between its measured table reads. The witness is a classical string and the repetitions use independent verification randomness. The argument allows the choice of name to depend on coherent queries to the actual table.

**Proof.** Repeat verification with the same name and take the majority of an odd \(O(w+1)\) independent trials. Chernoff's bound makes the error at most \(\epsilon=2^{-w-6}\), at a cost \(d=O((w+1)v)\). For a fixed name set \(B=(\mathbb F_2^m\setminus\{0\})\setminus S_u\). Compare a random unrestricted table \(U\) with a uniformly chosen period in \(B\) followed by a random bijection of its pairs, giving law \(E_B\). At a collision-free transcript with \(k\) distinct sites \(X\), their two likelihoods, apart from their identical conditional verifier choices, are
\[
              M^{-k},\qquad
              \frac{|B\setminus\Delta(X)|}{|B|(M)_k},
       \qquad (M)_k=M(M-1)\cdots(M-k+1).
\]
Fixing the measured history determines the distribution of the next classical address under either law, including for internal quantum computations. Thus the formula also holds for prefixes of an adaptive verifier and for early stops. If \(2\binom d2\le |B|\) then the second likelihood is at least half the first. The probability under \(U\) of accepting this fixed name with no observed collision is at most \(2\epsilon\).

For each fixed unrestricted table, the finder chooses a distribution over names. Its probability of no-collision acceptance with independent verification coins is at most the sum of the no-collision acceptance probabilities for all fixed names on that table. Averaging gives at most \(2^{w+1}\epsilon\), even for a finder correlated with the table. The probability of acceptance is at least \((2/3)(1-\epsilon)\) from total search correctness. Consequently the measured verification transcripts supply a collision with constant probability. The same two collision lower bounds apply. If \(2\binom d2>\nu(N-1)\), the charged \(d\) already supplies the desired bound. Variable-length encodings of length at most \(w\) can use one extra bit to index all names.

### An optimal everywhere-total extension

Use two disjoint formats. A nonzero period \(s\) is accepted when \(f(s)=f(0)\). An ordered pair \(x<y\) is accepted when \(f(x)=f(y)\) and \(f(0)\ne f(x+y)\). At an exact table only its unique plain period is valid. On every table some collision exists. Given one, compare \(f(0)\) and \(f(x+y)\) to return either its period or its pair. Verification takes at most four reads. In the bit-addressed encoding a fallback proof may also supply one differing bit. The complete-word query bounds below are tight, and bitwise simulation incurs at most a factor \(O(m)\).

On exact tables, Fourier sampling returns a uniform vector in \(s^\perp\). With \(m+2\) samples, the probability their span is proper there is at most \((2^{m-1}-1)2^{-m-2}<1/8\), by a union bound over nonzero linear functionals on \(s^\perp\). The unique nonzero vector in the orthogonal complement then gives the plain name. For a uniform exact table, before any collision a deterministic classical algorithm sees fresh different labels, and conditioning on such a transcript leaves the period uniform on the compatible set. Equivalently run its queries against distinct random labels without replacement, then choose a period independently. A collision occurs only if the period is one of the at most \(\binom q2\) transcript differences. Adding the possible guessed period gives success at most \((1+\binom q2)/(N-1)\), for \(q\le M\). [Simon, *SIAM Journal on Computing* (1997)](https://doi.org/10.1137/S0097539796298637)

On **every** table, the classical bounded-error cost is \(O(\sqrt M)\) and the quantum cost is \(O(M^{1/3})\). Here is the worst-case argument allowing arbitrary occupancies. Sample \(k\) distinct random sites and read their values. At most \(M\) of the \(2M\) sites have singleton labels. Hence the expected number of sampled sites with a nonsingleton label is at least \(k/2\). Since this number is at most \(k\), it is at least \(k/4\) with probability at least \(1/3\). An internal collision finishes the trial. Otherwise each sampled nonsingleton has a distinct unsampled partner. On the good event at least \(k/4\) unsampled sites have a sampled label. Classical sampling finds one with constant probability in \(O(N/k)\) more reads. Coherent search finds one with constant probability in \(O(\sqrt{N/k})\). For the latter, mix one random site with a uniformly random number \(0\le j<J\) of Grover iterations, \(J=\lceil 2\sqrt{N/k}\rceil\). If the marked fraction \(a\ge1/2\), one sample suffices. For \(k/(4N)\le a\le1/2\), write \(\sin^2\theta=a\). The mean success is \(1/2-\sin(4J\theta)/(4J\sin(2\theta))\ge1/4\). Check the two returned values and repeat a constant number of trials. Choosing \(k\) of order \(\sqrt M\) classically or \(M^{1/3}\) quantumly proves the upper bounds. This uses the sample-and-search method of Brassard, Høyer and Tapp with a direct count for nonuniform bins. [BHT, LATIN 1998](https://arxiv.org/abs/quant-ph/9705002)

The classical check can be printed in proper ternary clauses on the returned value bits. Each equal pair of bits costs two binary implications. A named differing pair costs two binary clauses requiring opposite bits. Pad each binary clause with a free bit of both signs. At fixed returned bits the resulting minimum equals the number of failed comparisons, and the existing optimal five-row section gives the same minimum on both original native prints at either anchor. These clauses verify a named comparison after reading the indicated entries. The table remains an oracle, and this construction supplies no separation for explicitly presented SAT. [Five-row identity](sat-loss-at-five-row-private-junctions.md)

The earlier multiplicity bound applies to total relations with few names on every table. Here the obstruction uses transcript compatibility on the structured family while allowing all other tables arbitrarily many valid names. Combined with the matching collision algorithm, it rules out this locally verified Simon search as a polynomial-query separator on the full cube. The unrestricted conditional project objective remains open. [Bounded-multiplicity theorem](how-many-verifiable-witnesses-can-a-quantum-oracle-search-need.md)

The executable checker enumerates the complete eight-site example, every incompatible-period class, adaptive verifier probabilities, Fourier outputs, worst-case occupancy controls and optimizing sections evaluated against the signed clauses of both printers. Run the [checker](../experiments/check_verifying_hidden_periods_on_every_table.py) with Python 3.
