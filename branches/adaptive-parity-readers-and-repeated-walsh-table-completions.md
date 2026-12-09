# Adaptive parity readers and completions of a repeated Walsh table

Independent review of the [growing repeated-table decision test](reused-oracle-addresses-and-low-degree-sat-calibrations.md), families 085 and 413. A legal table assigns one Boolean to each address for all visits. The reader may use each real reply when constructing further addresses and may compute the answer bit directly.

## The sharp sequential price of the parity path

The two conditional exits in the registered depth-\(m\) walk inspect the same parity of the selected \(k\) cells. Exactly one of them takes probability \(1/4\). Reading the \(m\) route bits, the \(k\) selected cells and the indicated main terminal returns the correct decision on every table. Number the internal binary-tree nodes by heap order, put the \(k\) columns consecutively after the tree and give each leaf four terminal names. This reader constructs each address in \(O(m+\log(k+5))\) bit operations using ordinary binary arithmetic with shifts and addition (a single initial multiplication for the selected leaf's column offset takes polynomial time).

The worst-case adaptive cost is **exactly \(m+k+1\) queries**, even for bounded-error randomized readers with a hard cap and success strictly above one half on every input. Introduce independent hidden bits \(z_1,\ldots,z_m,s_1,\ldots,s_k,t\). At every prefix of depth \(i-1\) write \(z_i\), and set shared column \(j\) to \(s_j\) at every leaf. At leaf \(u\) set its main terminal \(b\) to \(\operatorname{parity}(u)\oplus b\oplus t\), and its two other terminals to zero. Every possible raw query returns a constant or one known polarity of one hidden bit. The main decision on this slice is the parity of all \(m+k+1\) independent bits. Every transcript of fewer queries leaves an unbiased hidden bit under the uniform law. Fixing the reader's coins and then averaging proves the hard-cap lower bound. This slice also gives an explicit all-table reader with superlogarithmic degree at \(k=m\). Ordinary total-function query simulation does not price the computational work between arbitrary queries. [Beals et al., FOCS 1998](https://arxiv.org/abs/quant-ph/9802049)

The independent verifier runs both visits on all sixteen ordered coin outcomes and checks 32,768 named routing, sign and local terminal configurations at \((m,k)=(2,2)\). It evaluates 1,192 hidden parity restrictions and a 257-level case with 509 adaptive reads on addresses of at most 265 bits. With main terminal labels known, one shared column and two routing levels, it pairs all oppositely labelled complete tables compatible with each first batch. A valid last batch must hit every pair's difference. Minimizing over actual query lists gives worst final sizes \(7,3,3,1\) for first-batch sizes zero through three. This finite calculation allows the second list to depend on its full first reply. [Reproducer](../experiments/check_adaptive_parity_and_fourier_reread_controls.py)

## Fourier sampling followed by a targeted read

For \(h\colon\mathbb F_2^m\to\{0,1\}\), start with the uniform superposition, apply its phase, apply all Hadamards, then read \(h(y)\) at the observed frequency. On three bits let \(h\) be one just at 4 and 7 in increasing binary order. The integer Walsh amplitudes are \(4,-4,4,4\) at 0,3,4,7. Both marked addresses are reached with probability \(1/4\), giving exactly \(1/2\). Ignoring the higher address bits extends the same table to every \(m\ge3\), and setting only the first of the \(k\) shared columns to this table realizes its parity. Computing the amplitudes as individual scalar products reproduces 38 forbidden probabilities out of 256 tables on three bits, including 36 exact halves. On one and two bits all tables pass.

This failure survives **any fixed permutation of the measured address** at every width \(m\ge4\). More generally, permit any fixed stochastic processing of the single measured frequency to choose the cell to reread. No subsequent table access enters this processing. For even \(m\), assign
\[
  h_\ell(x)=\sum_{j=1}^{m/2}x_{2j-1}x_{2j}+\ell\cdot x\pmod 2.
\]
Each two-site factor has four Fourier coefficients of equal magnitude. Their tensor product gives the same uniform output for every linear modulation \(\ell\). Let \(p_x\) be the resulting probability of rereading cell \(x\). The signed bias of the answer is \(C_\ell=\sum_x p_x(-1)^{h_\ell(x)}\). Orthogonality of the linear characters gives \(\mathbb E_\ell C_\ell^2=\sum_xp_x^2\). A collision probability strictly below \(1/9\) forces an actual table with \(|C_\ell|<1/3\). For a permutation the collision probability is \(2^{-m}\).

For odd \(m\), omit the last coordinate from the quadratic and take \(\ell\cdot t=1\), with \(t\) the last unit vector. Fourier sampling is then uniform on \(\{y:y\cdot t=1\}\) for every such \(\ell\). On each pair \(\{x,x+t\}\) the signs are opposite. Orthogonality on the other \(m-1\) coordinates gives
\[
  \mathbb E_{\ell\cdot t=1}C_\ell^2=\sum_{x:x\cdot t=0}(p_x-p_{x+t})^2\le\sum_xp_x^2.
\]
For a permutation the last sum is \(2^{1-m}<1/9\) at every odd \(m\ge5\). All completions are described by quadratic bits and a linear mask, with a uniform evaluation algorithm once the mask is given. The checker tests 656 such completions, including permutations, merged outputs, an atomic output, and partial merging. An atomic output can simply read its fixed cell and remain gapped. This argument concerns one measured Fourier layer and its subsequent read on the same table. [Exact bias checks](../experiments/check_adaptive_parity_and_fourier_reread_controls.py)

## Every polynomial repetition schedule fails the all-table gap

The proposed machine on \(m\) address qubits starts with \(H^{\otimes m}|0\rangle\), applies \(D_S\) then \(H^{\otimes m}\) exactly \(t\) times, measures \(y\), and returns the bit \(S(y)\). Here \(D_S|x\rangle=(-1)^{S(x)}|x\rangle\). Both the count \(t\) and the mixing gates are fixed independently of the table. The initial proposal uses \(t=m\).

**Necessary period.** If this machine is gapped on all tables at \(m\ge4\), then
\[
                    \prod_{p\text{ prime},\;p\le m+1}p\quad\text{divides}\quad t+1.
\]
In particular, no polynomially bounded schedule is gapped at all sufficiently large widths. The following legal tables exhibit the failure. Whenever an odd prime \(p\ge5\) in the product does not divide \(t+1\), set \(r=p-1\) and use
\[
                 S(x)=\sum_{i=1}^{r-1}x_i x_{i+1}\pmod2.
\]
It ignores every other address bit. The Hilbert space factors across the active and silent qubits, including the final read. Write \(A\) for the binary adjacency matrix of the \(r\)-vertex path. Conjugating the initial \(X\)-stabilizers of \(|+\rangle^{\otimes r}\) through the circuit gives \(X\)-component matrix \(P_t(A)\), where \(P_0=1,P_1=z,P_{j+1}=zP_j+P_{j-1}\). In fact the diagonal phase, a product of controlled-Z gates, sends \((X,Z)\) to \((X,Z+AX)\) on the binary generator columns; the Hadamard interchanges the components. The initial pair is \((I,0)\). A full-rank \(X\) component acts by transitive translations on measurement outcomes, so all computational words have the same probability, independent of their phases.

Expanding the tridiagonal characteristic determinant from either endpoint gives \(\det(zI-A)=P_r(z)\). The even index \(r\) has \(P_r(0)=1\). For any nonzero root \(z\) of \(P_r\) in an algebraic closure of the binary field, solve \(z=\lambda+\lambda^{-1}\). Here \(\lambda\ne1\), and substitution into the recurrence gives
\[
                    P_j(z)=\frac{\lambda^{j+1}+\lambda^{-(j+1)}}{\lambda+\lambda^{-1}}.
\]
Thus \(\lambda^{2p}=1\), hence \(\lambda^p=1\) in characteristic two. Its order is exactly \(p\). The polynomial \(P_t\) has no common root with \(P_r\) if \(p\nmid t+1\). Bézout and Cayley–Hamilton now give invertibility of \(P_t(A)\), even in the presence of repeated roots of \(P_r\).

The two shores of the path have size \(r/2\), and their cross-adjacency matrix is triangular with unit diagonal after ordering the alternating sites along the path. Under a uniform word the phase average is \(2^{-r/2}\), by summing the characters over one shore first. The final acceptance is exactly \((1-2^{-r/2})/2\), strictly between \(1/3\) and \(1/2\). For \(p=3\) put two disjoint length-two factors on four sites and take their XOR. When \(3\nmid t+1\), both measured pairs are uniform independently and the answer is one with probability \(3/8\). For \(p=2\), if \(t\) is even a single nonconstant linear phase bit leaves the final one-qubit distribution uniform. Its reread accepts with probability \(1/2\). This proves each necessary prime divisor. It leaves sufficiency of the divisibility condition open.

For an elementary size bound put \(M=2\lfloor(m+1)/2\rfloor\). The central binomial coefficient is at least \(2^M/(M+1)\) and divides \(\operatorname{lcm}(1,\ldots,M)\). Indeed each summand of its prime valuation \(\lfloor M/p^j\rfloor-2\lfloor M/(2p^j)\rfloor\) is zero or one. Only primes at most \(\sqrt M\) can contribute extra powers beyond the primorial, and they contribute at most \(M^{\sqrt M}\) in total. Thus \(t+1\) must be at least \(2^M/((M+1)M^{\sqrt M})\). Applying the bound first at a shorter width shows that a missing prime of size \(O(1+\log(t+2))\) suffices for any polynomial schedule at all large \(m\). Testing successive primes and evaluating the selected path table requires polynomial time in the stated input model.

**The actual clock.** At \(t=m\), every even \(m\ge2\) has the linear half-completion. At odd \(m\ge5\), the path on \(r=m-1\) sites works even without primality. At time \(r\), Cayley–Hamilton gives \(P_r(A)=0\). The \(r\) independent stabilizers are diagonal there and therefore fix one basis word. One further application of the same phase and full Hadamard gives a uniform distribution on the path. At \(m=3\), the bit string `00000111` in increasing address order gives \(27/64\). At \(m=1\) all four tables are gapped and the bit can be computed by reading them. This treats every width.

Direct integer gate simulation exhausts all 65,536 four-bit-address tables and all smaller ones. For \(m=1,2,3,4\) the numbers in the forbidden open interval are \(0,6,34,34{,}752\); the exact midpoint counts are \(0,6,0,6{,}174\). Separate tests follow the explicit path and linear tables through width 14, perform 61,470 binary polynomial coprimality checks and 3,436 path matrix rank tests, and check 174 prime witnesses through all original gates. An adversarial long clock \(t=200{,}560{,}490{,}129\) satisfies the prime tests through 31. The 36-site path for prime 37 on 257 address bits has verified formula \(262143/524288\). This last evaluation uses the proved formula. [Actual gate arrays, exact arithmetic and prime tests](../experiments/check_prime_period_obstructions_on_one_repeated_quantum_table.py)
