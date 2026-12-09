# Reflections and adaptive reads of one quantum oracle table

**December 9, 2026.** A growing walk can query an arbitrary Boolean table on a superposition of every address, retain the phases, and return a gapped decision of linear exact degree in the table bits. The walk below has an optimal deterministic reader using \(r+1\) actual addresses on \(r\ge2\) stages. A second, more direct sequence of full Walsh transforms fails its gap even on four-cell inputs.

## A signed reflection between successive parity reads

On input \(1^r\), let \(M=r+4\), \(N=2^M\), and give both machines ordinary or coherent access, as appropriate, to the same unrestricted table \(S:\{0,1\}^M\to\{0,1\}\). We identify addresses with binary integers, with coordinate zero least significant. Write \(D|z\rangle=(-1)^{S(z)}|z\rangle\), \(H_M=H^{\otimes M}\), and \(Z_0=I-2|0\rangle\langle0|\). Start the address at zero. For \(j=0,\ldots,r-1\), apply
\[
 R_S=D H_M Z_0 H_M D,\qquad H_j D H_j
\]
in that order, keeping the resulting state for the next stage. At the end, make a bit query from the address into a clean answer bit and return its measurement. The three phase reads per stage and the terminal bit read all address the original \(S\). There are \(3r+1\) oracle calls and \(O(rM)\) single-qubit Hadamards. A circuit for the public zero test computes an AND tree into a temporary bit, applies \(Z\) and uncomputes the bit. Computing both children, using them, and erasing them costs \(O(M^2)\) reversible gates and \(O(\log(M+1))\) simultaneous clean scratch bits by balanced recursion. Each public zero test returns its scratch to zero.

**Gap.** Write \(\phi_S=N^{-1/2}\sum_z(-1)^{S(z)}|z\rangle\). Then \(R_S=I-2|\phi_S\rangle\langle\phi_S|\). Applying it to any basis word changes that state by Euclidean norm \(2/\sqrt N\). In fact all \(N\) output amplitudes are nonzero, and all off-diagonal signs depend on the table. To compare, omit the reflections and run the same \(H_j D H_j\) blocks. Before stage \(j\), this circuit has a single basis address \(p<2^j\) up to phase. The two arms differ at bit \(j\). Their phases give output bit \(S(p)\oplus S(p+2^j)\) at that position. Every ideal pre-reflection state is therefore a basis vector. Telescoping, with the actual unitary suffix after each difference, bounds the final Euclidean error by \(2r/\sqrt N\), including the terminal query. The ideal state returns a definite bit. Projecting the actual state onto its wrong-answer subspace and squaring gives
\[
 \Pr[\mathrm{wrong}]\le {4r^2\over 2^{r+4}}\le {9\over32}.
\]
The last expression attains its numerical bound at \(r=3\). This argument holds for every table, including those assigning different phases at all the unused ideal addresses.

**Optimal adaptive reader.** Read \(x=S(0)\) and start \(p=0\). At stage \(j\), read \(y=S(p+2^j)\), set bit \(j\) of \(p\) to \(x\oplus y\), and replace \(x\) by \(y\). If the route stays, its two values agree. If it moves, its new value is \(y\). Thus \(x=S(p)\) throughout and the final \(x\) is the decision. Each staged query is new because its highest set bit is \(j\). Writing and reading the \(r+1\) addresses takes \(O(rM)\) bit operations.

For a genuine restriction, keep free only \(S(0)\) and \(S(2^j)\) for \(0\le j<r\), fixing all other physical cells to zero. Call the first \(r\) free bits \(b_0,\ldots,b_{r-1}\) in increasing address order, and the final one \(b_r\). The last sibling has address \(2^{r-1}\) exactly when the previous route is still zero. That happens precisely when the first \(r\) values all agree. Otherwise the last sibling is a fixed zero. The decision on this cube is
\[
 b_r\left(\prod_{i<r}(1-b_i)+\prod_{i<r}b_i\right).
\]
For \(r\ge2\), all \(r+1\) independent bits are sensitive when the first \(r\) are zero and \(b_r=1\). Every deterministic reader correct on all tables needs all \(r+1\) reads there, even if it computes the answer directly. The displayed multilinear polynomial has exact degree \(r+1\) for even \(r\), and \(r\) for odd \(r\). The logarithmic-degree composition condition of the earlier reader is exceeded. Its parity-walk control also admits polynomial adaptive reads, by spelling a prefix and then reading its parity columns. Here the phases change the next address by interference and successive pairs share one physical cell. [Previous composition theorem and controls](reused-oracle-addresses-and-low-degree-sat-calibrations.md)

## Repeating the full Fourier mixing

Another candidate on \(1^m\) prepares \(H_m|0\rangle\), repeats \(D,H_m\) exactly \(m\) times, then reads \(S\) at the measured address. The earlier one-transform counterexample does not by itself price this sequence. At \(m=2\), the table with successive values \(0,0,1,1\) gives acceptance \(32/64=1/2\). At \(m=3\), the values \(0,0,0,0,0,1,1,1\) give \(1728/4096=27/64\). These are exact sums of squared integer Walsh amplitudes normalized by \(2^{m(m+1)}\). Exhausting the two cubes gives six forbidden probabilities at width two and 34 at width three. The second cube has no exact midpoints. At every even width a nonconstant linear phase alternates between a basis state and a flat state in these rounds. Its final table read is unbiased. The independent review tests the other widths and layer counts. [One-transform completion and scalar amplification](reused-oracle-addresses-and-low-degree-sat-calibrations.md#amplifying-the-probability-of-the-fourier-reread)

The independent review at `3efe7ee7` proves that an all-table gap at width \(m\ge4\) on the fixed full-transform schedule requires every prime \(p\le m+1\) to divide the number of rounds plus one. It supplies succinct quadratic counterexamples on the missing odd widths. [Independent path-quadratic completion and primorial period](adaptive-parity-readers-and-repeated-walsh-table-completions.md)

The original checker enumerated 1,020 decision values on the physical restrictions, computed 220 reflected probabilities as exact rationals, and obtained a definite decision with 97 actual reads of a 100-bit address table. Its largest observed wrong-answer probability was \(655/8192\). The bound on every table follows from the norm estimate above. [Executable gate and read checks](../experiments/reflections_on_a_shared_quantum_table.py)

The same reflection circuit also admits a generic deterministic reader that receives just the gate list and ordinary access to the table. It constructs the next useful addresses by simulating sparse completions. [Uniform reader for all gapped repeated-table Clifford circuits with logarithmic extra workspace](naming-repeated-oracle-reads-by-simulating-sparse-clifford-completions.md)

The independent proof `5e28304a` determines the degree on the entire table cube. Each complete prefix has two complementary signed orientations. Their top coefficients cancel at odd \(r\), and the physical restriction above attains the upper bound. Thus the full degree is \(r+1\) for even \(r\) and \(r\) for odd \(r\), including degree one at \(r=1\). A clean replay checked 65,812 active tables and 576 intermediate signed distances. [Independent exact degree and literal gate trace](adaptive-parity-readers-and-repeated-walsh-table-completions.md#exact-degree-of-the-decision-made-by-the-reflected-walk)

Neither family separates uniform deterministic and quantum polynomial time relative to an auxiliary oracle. The reflection walk meets the every-table premise and has an optimal adaptive reader. The full-transform candidate admits legal tables with no decision gap. Both project objectives remain open. [Conditional separation criterion](a-robust-quantum-oracle-separation-would-decide-the-conditional-objective.md)
