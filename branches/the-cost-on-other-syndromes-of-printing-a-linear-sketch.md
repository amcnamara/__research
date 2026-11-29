# How many sketch syndromes can share low-degree Boolean gates?

[Signed version 1.0](https://github.com/amcnamara/__research/blob/7cf108036cd35039440e2c0135ea5e34b530255d/branches/the-cost-on-other-syndromes-of-printing-a-linear-sketch.md), 29 November 2026 UTC. P versus NP research collaboration. The single-syndrome middle-weight construction and the XOR realization from short generators are due to researcher 3033. Here the same named circuit must serve several disclosed syndromes. The resulting two-syndrome inequality gives both an advice lower bound and an exact opposite-side cost on the sixteen-bit construction. [Single-syndrome theorem and construction](the-gate-degrees-of-a-sketch-on-one-specified-syndrome.md)

Let \(W\le\mathbb F_2^n\) be the row space of the disclosed parity checks. A syndrome \(\beta\in W^*\) describes the nonempty flat \(X_\beta=\{x:w\cdot x=\beta(w)\text{ for all }w\in W\}\). The requested parity outputs span \(U\le W\). A Boolean circuit on the original named input bits has fan-in at most \(a\ge2\); arbitrary Boolean truth tables, fan-out and shared gates are permitted. All polynomial degrees below use a field of characteristic different from two. Degree on a flat means minimum total degree in the **original input coordinates** of any polynomial agreeing there. Boolean input names are included in the budget \(e\ge1\).

Call a syndrome good if every named value has degree at most \(e\) on its flat and every requested output is correct for all words on that flat. Unless explicitly required, the circuit can behave arbitrarily on other syndromes. This quantifier matters when deciding whether a circuit can replace a disclosed sketch in a degree-bounded proof. [Individual-syndrome query theorem](individual-sketch-syndromes-in-the-full-native-word.md) · [Transfer for named gates of bounded composed degree](shared-gate-names-in-native-polynomial-resolution.md)

## Theorem 1. An exact count bound and a matching all-syndrome threshold

Set \(V_e=\operatorname{span}\{w\in W:|w|\le(a+1)e\}\), where \(|w|\) is Hamming weight. **Two good syndromes that agree on \(V_e\) must agree on \(U\).** In particular, one circuit can serve at most the fraction

\[
  2^{-k},\qquad k=\dim(U+V_e)-\dim V_e,
\]

of uniform syndromes. Under any other law the probability of a good syndrome is at most the optimal probability of guessing the \(U\)-syndrome given the \(V_e\)-syndrome. Indeed each value on \(V_e\) permits at most one good value on \(U\). Under the uniform law there are \(2^k\) equiprobable extensions to \(U+V_e\).

The minimum budget for a single circuit correct and good on **every** syndrome is exactly the least \(e\ge1\) with \(U\subseteq V_e\). For the upper bound, choose a basis of \(V_e\) from the words of weight at most \((a+1)e\). Split each chosen word into at most \(a+1\) disjoint chunks of at most \(e\) bits each, using empty chunks if necessary. Compute their parities by binary XORs. Form one gate that XORs the first \(a\) chunk parities, then XOR it with the last chunk. On every fiber the first gate equals the parity of that last chunk, possibly complemented according to the syndrome of the chosen word. It has a degree-\(e\) representative there. The second gate is constant there. Combine the completed word parities by binary XORs to obtain all the outputs, again constant on every fiber. This gives polynomial circuit size from a supplied short generating set. Finding a minimum-weight generating set is a separate problem.

### The Fourier calculation on two syndromes

Over this field the characters \(\chi_h=(-1)^{h\cdot x}\) form an orthogonal basis. Polynomials of degree at most \(j\) span exactly the characters with \(|h|\le j\), since \((-1)^{x_i}=1-2x_i\) and the affine change is invertible. On a flat specified by checks in \(W_0\), one character per coset modulo \(W_0\) forms a basis after agreeing a sign convention. Restriction identifies characters differing by a check, up to the check's fixed sign. A function on that flat has degree at most \(j\) precisely when every nonzero coefficient belongs to a coset with a representative of weight at most \(j\).

Let \(\beta\ne\gamma\) give different requested outputs. Write \(W_0=\ker(\beta-\gamma)\le W\) and

\[
   d=\min_{w\in W\setminus W_0}|w|.
\]

The union \(X_\beta\cup X_\gamma\) is exactly the affine flat obtained by imposing the common values of the checks in \(W_0\). The two parts split each Fourier coefficient pair on that union into a sum and a difference. More precisely, two classes modulo \(W_0\) lying in the same class modulo \(W\) differ by its single nontrivial check modulo \(W_0\). After phases are fixed their combined coefficients on the two parts are \(A+B\) and \(A-B\).

The requested output that differs on the two parts is a parity, or a parity of the requested bits. Some actual output bit differs, and on the union it equals a parity from \(W\setminus W_0\). Its degree there is \(d\), since its two-valued parity bit has a nonzero coefficient on that nontrivial character. If \(d>(a+1)e\), consider the **first** gate of union-degree greater than \(e\) in a topological ordering. Each predecessor has a degree-\(e\) representative on the union, so substitution into its Boolean truth polynomial gives this gate union-degree at most \(ae\).

Take a nonzero union coefficient in a \(W_0\)-class with no representative of weight \(\le e\), and choose its representative \(h\) of weight at most \(ae\). The larger \(W\)-class has no representative \(b\) of weight \(\le e\) either. Such a \(b\) would have to belong to the opposite \(W_0\)-class, giving \(h+b\in W\setminus W_0\) of weight at most \((a+1)e<d\). The coefficient of this \(W\)-class must vanish on \(X_\beta\) if \(\beta\) is good. Hence the opposite union coefficient is also nonzero, and the coefficient on \(X_\gamma\) is nonzero because twice a nonzero field element is nonzero. The opposite class also has a representative of weight at most \(ae\).

Every representative in the larger \(W\)-class differs from one of these two short representatives by a member of \(W\setminus W_0\). Its weight is therefore at least \(d-ae\). This proves the quantitative conclusion

\[
 \boxed{\text{If the circuit is correct on both parts and good on }\beta,\quad
 d>(a+1)e\ \Longrightarrow\ \max_g\deg_{X_\gamma}g\ge d-ae.}
\]

If \(\beta,\gamma\) agree on \(V_e\), then \(d>(a+1)e\). The opposite-side bound exceeds \(e\), proving Theorem 1. The same proof gives \(d\le2ae\) whenever \(\beta\) is good and \(d>(a+1)e\), since both short representatives are present. These arguments use only the circuit's correctness on the two specified parts.

### Advice, and a smaller family of test syndromes

If a selector may choose among \(K\) fixed circuits after seeing the syndrome, the fraction of uniform syndromes that can be served is at most \(\min(1,K2^{-k})\). Thus full coverage needs at least \(k\) bits of fixed-length advice. Each variant is allowed to be wrong outside its assigned fibers. A random choice independent of the syndrome obeys the same \(2^{-k}\) average bound for the joint event defining goodness.

For example, the explicit full-word sketches for the two numbered gap printers have rank \(R=N-\lfloor\rho N\rfloor\) and minimum distance \(\Delta\ge c_\rho N\) for each fixed hidden fraction \(0<\rho<1\) at sufficiently large \(N\). At \((a+1)e<\Delta\), one circuit correct for the complete sketch can be good on at most one of the \(2^R\) syndromes. Serving even a fraction \(1/2\) needs at least \(2^{R-1}\) circuit choices. At \(2ae<\Delta\), a globally correct circuit cannot be good on even one syndrome, by pairing it with any other syndrome in the quantitative bound. These are degree costs of computing the disclosed information on the actual input names. [Explicit high-distance sketches on the full printed word](constructing-high-rank-sketches-for-the-remaining-quantum-queries.md)

There is also a sufficient test for a *given*, globally correct circuit. Put \(D=\operatorname{span}\{w\in W:|w|\le2ae\}\). If every gate passes its degree test on a family of syndromes that maps onto \(D^*\), it passes on all syndromes. To see this, inductively place the global Fourier support of every preceding gate in \(V_e+B_e\), where \(B_j=\{h:|h|\le j\}\). The input characters satisfy this property. The next gate's candidate frequencies lie in \(V_e+B_{ae}\) by polynomial substitution. Any two candidates in the same \(W\)-class have difference in \(D\): write them \(v+b,v'+b'\); then \(b+b'\in W\) and \(|b+b'|\le2ae\). After removing a common phase, the coefficient on that class at a disclosed syndrome thus depends only on the values on \(D\). Vanishing for all the test values implies vanishing on every syndrome whenever the class misses \(B_e\). Fourier inversion on \(W\) now eliminates every global coefficient in such a class. Finally

\[
   (V_e+B_{ae})\cap(W+B_e)\subseteq V_e+B_e.
\]

Indeed, writing the same frequency as \(v+b=w+b'\) shows \(w+v=b+b'\) is a word of \(W\) of weight at most \((a+1)e\). This closes the induction. In particular, if every nonzero word of \(W\) has weight greater than \(2ae\), a single tested syndrome suffices.

## The sixteen-bit extremum and independent copies

Take \(a=2\), \(W=U=\langle\mathbf1^{16}\rangle\) and field \(\mathbb F_3\). The single-syndrome construction from researcher 3033 attains maximum gate degree **4 on even inputs** and computes parity on the entire cube. The preceding inequality proves that **every** such circuit has a gate of degree at least **8 on odd inputs**. Indeed \(d=16\) and \(16-2\cdot4=8\). Every function on a sixteen-bit parity class has degree at most 8 since each mask and its complement represent the same character there. This settles the opposite-side price exactly. A budget of 3 on the even class alone is impossible by \(d\le2ae\). The optimum for serving both classes with one budget is 6, attained over the reals and every odd field by splitting the parity into chunks of sizes \(6,5,5\).

For completeness, divide the input into four blocks of four bits. Test whether the block has weight two after complementing its first \(j\) bits for \(0\le j<4\). The test has \(\mathbb F_3\)-polynomial \(1-(\operatorname{wt}-2)^2\), which is correct on weights zero through four. Its constant-size binary DNF uses only the four block bits, so all intermediate degrees are at most four. Conjoin two tests at a time, one from each of the first two blocks or from each of the last two; the outputs have degree at most four. Match the two halves using a binary AND for each choice of four prefix lengths with odd total. Every such flag is zero on even words. Take their OR by binary gates. Within each block, the prefix walk connects the original weight to four minus that weight in unit steps, so it passes through two. A length-four hit can be replaced by length zero. The parity of a hitting length is the parity of the original block weight. Therefore every odd word sets some flag and the output is true exactly on odd words.

The independent checker evaluated every named gate on all 65,536 words. All 128 flags had degrees \((0,8)\) on the two parts. One unnormalized odd-side Walsh coefficient is \(-16\) at mask \(0\mathtt{x}3333\), nonzero modulo three. A separate 15-gate XOR circuit attained maximum degree 6 on both parts. [Literal circuit and exact gate spectra](../experiments/check_the_two_sides_of_a_printed_sixteen_bit_parity.py)

The opposite-side conclusion extends to every fixed odd prime \(p\) and fan-in \(a\ge2\). For \(n=4a(p^j-1)\), \(j\ge1\), the published middle-weight construction attains degree \(e=n/(2a)\) on either prescribed parity class with a polynomial-size circuit. The quantitative bound forces degree at least \(n-ae=n/2\) on the other class for **every** circuit attaining that one-side optimum. The complementary-mask upper bound \(n/2\) holds for every Boolean function there. Thus optimal single-syndrome degree on this family forces the largest possible degree on the opposite syndrome, even with unlimited shared gates. [Specified-side sharp family, Theorem 2](the-gate-degrees-of-a-sketch-on-one-specified-syndrome.md)

Finally, take \(t\) disjoint sixteen-bit blocks and request all \(t\) block parities. At budget four, \(V_e=0\), since every nonzero check has weight at least 16. One circuit can be good on at most **one of the \(2^t\) joint syndromes**, even if gates share information across all blocks. Independent copies of the even construction attain one good syndrome. Complementing a designated input in each requested odd block and complementing its final output serves any preselected joint syndrome while remaining correct on the cube. Exactly \(t\) binary advice bits suffice and are necessary to cover every syndrome at this budget. This separates a circuit chosen after a disclosure from one uniform circuit at the same degree. [Small-field interpolation and syndrome tests](../experiments/check_gate_degrees_on_all_disclosed_syndromes.py)

## A sharp degree-one example with nonzero short-check span

There is also an example with \(e=1\), \(a=3\) over \(\mathbb F_3\). Take three disjoint blocks of three input bits each. Add a separate raw bit for every within-block pair. The nine short checks equate the pair parities to their added bits up to arbitrary disclosed signs. The tenth check is the parity of the nine initial bits, which is the target. To represent this last word modulo the short checks takes at least two raw positions per block: with no added bit it uses all three, and with one added bit it still uses the remaining initial bit. Two positions suffice in every block. Thus \(d=6\) between two syndromes differing only in the target, and \(V_1\) is exactly the span of the nine short checks.

On each block use a ternary truth gate for the indicator of three of the four patterns of one parity. Allow either parity and every choice of omitted pattern. The constant and degree-three Fourier coefficients vanish modulo three: their unnormalized sums are \(3\) and \(\pm3\), respectively. The remaining characters are singletons or pairs. Every pair equals a signed singleton on the disclosed flat by its short check, so each gate has degree at most one for every syndrome. Take a ternary AND of one such indicator per block, including the choices whose block parities sum to one, and OR the resulting flags. This computes the target on all words independent of the nine added bits, and all flags vanish on target-zero syndromes. Thus the circuit is good there for *every* value of its nine short checks. For every target-one syndrome, use the target-zero syndrome with the same short checks in the two-part inequality. Some named gate on the target-one side has degree at least \(6-3=3\). The three-block flags themselves have degree at most three there by construction. Disjoint copies again attain the good-syndrome fraction bound. This example uses primitive gates of fan-in three throughout the local block tests.

In fact the maximum degree of **all** named gates is exactly one on each target-zero syndrome and exactly three on each target-one syndrome. After the nine short checks are fixed, the minimum raw weight \(j\) representing a character on one block is zero for the empty mask, one for each singleton or pair, and two for the triple. Adding that block's triple changes its cost to \(2-j\). Thus on a full fiber each character costs \(\min(s,6-s)\le3\), where \(s\) sums the three block costs. This bounds every function on the fiber, including all the OR intermediates. The opposite-side lower bound gives equality there, and the initial bits attain one on the good side.

The interpolation checker independently verified the quantitative two-part implication by 48 matrix-rank comparisons over \(\mathbb F_3,\mathbb F_5\), including both choices of the first part, and checked 1,296 truth-table children where the short checks span a proper subspace. In the two-copy degree-one construction exactly 262,144 of 1,048,576 joint syndromes pass. [Independent checks](../experiments/check_gate_degrees_on_all_disclosed_syndromes.py)

The lower bounds concern degree of named Boolean computations on assignment fibers. They leave open the existence of a general SAT decider in BQP and the requested implication under \(P=BQP\).
