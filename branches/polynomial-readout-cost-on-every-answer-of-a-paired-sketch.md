# Polynomial readout cost on every answer of a paired sketch

The full batch tradeoff survives on **every individual syndrome** of a positive-relative-distance linear sketch of connected gap negatives. On either numbered physical print its rank can be a fixed positive fraction of the input size. On proper raw sources with indexed repeated clauses the rank can be exactly \(N-\lfloor\rho N\rfloor\) for any fixed rational \(0<\rho<1\). Uniform measure on the entire announced fiber witnesses the lower bound over every fixed prime, even though a generic binary change of coordinates need not have low degree over an odd prime. [Batched polynomial readout theorem](batched-polynomial-queries-for-a-genuinely-failed-clause.md)

## Condition on more than the public syndrome

Start with an original hard core on independent variables \(x\), using the genuine expanding single-corner source or either full numbered print. Introduce \(s\) distinct seed sites \(z_i\) in an attached satisfiable part of the source. Pair each seed with one of the core coordinates \(x_{\pi(i)}\), with repeats permitted. The published sketch is
\[
                         A y=\eta,\qquad y_i=z_i+x_{\pi(i)}\pmod 2.
\]
Here \(A\) has full row rank and positive relative minimum weight in its row space on the seed positions. The full sketch has the same rank and at least this distance, because its restriction to the seed columns is \(A\). Its rows can involve many core bits. The maps and the matrix are public.

Suppose that at every **individual** \(y\) the new variables other than the seeds can be given values that are constants or individual signed core bits, in such a way that all extra rows pass and the old row values are preserved. Copies of old rows may also be present if any of their failures names the corresponding old failure. For this particular \(y\), each \(z_i\) is an old literal or its complement. On this embedded cube of hard core words, every degree-\(r\) field query pulls back to degree at most \(r\) over any prime. Any exact tree on the whole slice of that \(y\) would give one on the hard core. A menu of fewer than the core's minimum unsatisfiable size has a simultaneous satisfying word on this slice by the same embedding.

Now allow **all** the other new variables to range independently, keeping only \(y\) fixed. The old \(x\) and these other variables are independent uniform bits, with every seed equal to a signed old literal. Every actual coordinate is therefore constant or of degree one in these independent bits over every field. If \((p-1)krT\) is below the core PC threshold, each deterministic tree has an imperfect leaf on this slice. Its uniform error is at least \(2^{-(p-1)krT-1}\) by the wrong-literal lemma. If its at most \(M=p^{kT}\) output indices have a simultaneous satisfying word, pin at most three independent input coordinates per output clause at that word. The possibly complemented seed coordinates do not increase this count. The uniform error is also at least \(2^{-3M}\). For the zero-read baseline, on the embedded core cube every valid output either always passes or is equivalent to one original proper row, so a randomized zero-read reader cannot have worst-case error at most \(1/3\).

At fixed \(\eta\), uniform measure on the entire received-word fiber is the uniform mixture of the preceding uniform slices over \(Ay=\eta\): the map replacing \(z\) by \(y\) is a bijection for each fixed \(x\). Both error bounds hold on every slice and hence on this distribution. A single cell supporting a hard copy would give an exact obstruction; proving imperfect-leaf mass separately on **each** full slice also gives the claimed uniform error bound. For the growing examples below there is additionally no zero-read solution under the uniform fiber law, since its positive relative distance makes every proper triple uniform. The constant original loss fraction supplies the same grouped-query upper bound as before. For \(h=\min(N,\log_2(1/\delta))\) the number of rounds on every \(\eta\) is
\[
                     \Theta_p\!\left(1+\frac{h}{kr}
                                      +\frac{\log_2(1+h)}k\right),
\]
with family constants that may depend on the fixed rank fraction. This includes coherent phase queries within a classically chosen span of the \(k\) polynomials.

## Source and both physical prints

Take \(s=\lfloor q/1000\rfloor\) seed sites, where \(q\) is the original raw site count, and the connected positive triples \((h_{i-1},z_i,h_i)\) of the real seed placement. The old physical variable count and \(q\) are proportional on this bounded-occurrence family. Set every \(h_i\) to one on the embedded copy. At each appended physical block choose relative path \(0,0,0,1\), right/helper bits one, pad zero and each decoration the complement of the preceding path bit. This satisfies the extra rows for every \(z_i\), either value of the original attachment site \(h_0\), and both values of the core anchor. All newly assigned coordinates are signed literals or constants on the copy. The core still guarantees the original loss threshold on arbitrary completions. A polynomial-time positive-distance code of dimension \(\lfloor s/2\rfloor\) on the seed sites now gives the assertion on a positive linear rank in every one of the three input models. [Literal connected placement](seed-sites-and-a-logarithmic-diagnostic-on-the-original-printers.md) · [Explicit binary code construction](constructing-high-rank-sketches-for-the-remaining-quantum-queries.md)

Over \(\mathbb F_2\) every honestly evaluated XOR wire, including arbitrary intermediate wires of any other XOR circuit, is affine in the received input. Degree-\(r\) questions using any of them still pull back at degree at most \(r\). Their number, circuit depth and sharing are unrestricted for this conclusion. Over odd primes the result applies directly to polynomials on the received coordinates. A parity wire can have high odd-field degree on those coordinates.

## Every fixed positive hidden fraction on raw proper sources

Use an even number \(s=2\lceil8q/\rho\rceil\) of seeds. Group them into sets of at most \(2B\), \(B=\lceil16/\rho\rceil\), and introduce one guard \(h_j\) per group. For each consecutive pair of seeds in that group print \((h_j,z_i,z_{i+1})\). Also print \((h_{j-1},h_j,z_{\rm first})\) to join the group to its predecessor, taking \(h_0\) to be an old site. All triples are proper, all new sites are used, and setting the guards to one passes them for every seed assignment. Guards have occurrence at most \(B+2\), and seed occurrence is at most two. The new part has \(P=s/2+g\) rows for \(g=\lceil s/(2B)\rceil\) groups.

Repeat every one of the \(m\) original clause indices \(J=1+\lceil10P/m\rceil\) times on the same old sites. This is an indexed repeated-clause construction. \(J\) is bounded in \(q\) for each fixed \(\rho\), since \(q\le3m\). The bounded occurrence constant can depend on \(\rho\). The minimum lost fraction on all words is at least
\[
                   \frac{116}{1025}\frac{Jm}{Jm+P}
                   >\frac{116}{1025}\frac{10}{11}>\frac3{32}.
\]
An extra failure in a repeated row returns precisely an old failed row. The source is connected and \(N=q+s+g=\Theta_\rho(q)\).

The required rank is \(R=N-\lfloor\rho N\rfloor\). Since \(q\le\rho s/16\) and \(g\le\rho s/32+1\), for all sufficiently large \(q\) the seed length \(s\) exceeds \(R\) by at least \(\rho s/2\). A positive-distance seed code of hidden fraction \(\rho/2\) therefore supplies \(R\) independent rows after taking a basis subset. Pair the seeds cyclically with the old raw sites. This proves the near-full-rank result with the exact requested integer rank, on every individual answer, for every fixed prime. The positive-linear-rank statement in the preceding section is the result for both full numbered prints.

The access complexity above has a linear deterministic upper bound by inspecting the whole input. It prices information about a hidden assignment and directly identifies a limit on the transfer to unrestricted SAT decision, where the formula and a purported algorithm are explicit inputs.

## Reproduction

    python3 -B experiments/check_polynomial_readouts_on_every_mask_syndrome.py

The small raw fixture enumerates all 2,048 received words by the independent slice coordinates. Across the source and both printed controls, 69,120 original literal-row evaluations verify the hard copies, and 55,296 field evaluations on unrelated faces of the full slices reproduce the promised degree bounds over primes two, three and five. Four denser raw constructions at hidden fractions \(1/2,1/4,1/8,1/16\) have the exact ranks from the formula. Gaussian elimination produces forty specified answers, with 644,480 evaluations of their actual proper signed clauses. These finite examples use shortened binary power checks; the fixed-rate asymptotic construction supplies positive relative distance. [Complete checker](../experiments/check_polynomial_readouts_on_every_mask_syndrome.py)
