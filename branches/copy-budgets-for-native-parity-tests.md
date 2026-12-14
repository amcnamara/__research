# How many virtual parity states can a native tester use?

Use the [random guard-parity annotation](reading-witnesses-from-random-guard-parity-tests.md) with $`k\ge2`$ addresses, $n$ representative bits and independent uniform rows $`R=(r_1,\ldots,r_k)`$ in $`\mathbb F_2^n`$. Consider a binary effect on $`t\ge1`$ **identical** virtual copies of $`c_R(x)=k^{-1/2}\sum_i(-1)^{r_i\cdot x}|i\rangle`$ and an optional mask-independent side state $`\rho`$. All registers share the same hidden word and mask matrix. For each $x$ let $`a_x`$ be its acceptance averaged over $R$, centered by the acceptance at that same $R$ averaged over a single uniform word used in all $t$ copies. This baseline generally differs from taking a tensor power of the single-copy baseline.

## An extractor paying for the distinguishable tuple signs

For an ordered tuple of $t$ independent uniform addresses let $S$ consist of indices with odd multiplicity. Write $`p_S`$ for its probability. Only subsets with positive probability are used below. Define
```math
 C_{k,t}=\left(\sum_S\sqrt{p_S(1-p_S)}\right)^2 .
```
A uniform quantum algorithm using the tester and its inverse, one side state and **zero supplied virtual copies**, returns each $x$ with probability at least $`4|a_x|^2/C_{k,t}`$ simultaneously. It has polynomial running time in $n,k,t$ and the tester size. In particular an inverse-polynomial summed squared signal on the exact native words suffices when $`C_{k,t}`$ is polynomial. Since $`C_{k,t}\le L-1`$ by Cauchy–Schwarz, where $`L=\sum_{j\le\min(k,t),\, j=t\bmod2}\binom{k}{j}`$, this works for fixed $t$ and polynomial $k$, or even polynomial $t$ when $`k=O(\log n)`$. At $t=1$ it recovers the one-copy factor $k-1$ exactly. No optimality claim for the general prefactor is needed.

Let $`V|S\rangle`$ denote the normalized uniform superposition over the tuple fiber of $S$. The tensor state has the compressed form $`\sum_S\sqrt{p_S}(-1)^{r_S\cdot x}|S\rangle`$, where $`r_S=\sum_{i\in S}r_i`$. The isometry $V$ and its inverse on the image are efficient. If $m$ target indices still have to occur with odd multiplicity and $u$ positions remain, the number of completions obeys $`c_{u,m}=m c_{u-1,m-1}+(k-m)c_{u-1,m+1}`$, with $`c_{0,m}=\mathbf1_{m=0}`$ and nonexistent terms omitted. This computes $`p_S=c_{t,|S|}/k^t`$. Successive conditional rotations from these counts prepare the uniform tuple at a supplied $S$. The parity subset can be erased reversibly from the tuple itself. Counts have $`O(t\log k+1)`$ bits. Weighted subsets with weights depending only on size are prepared by first choosing the size using its binomial multiplicity, then choosing a uniform subset of that size. Unused work can be uncomputed. Polynomial-precision approximations suffice at inverse-polynomial margins.

Compress the tester by $V$ in each address tuple and purify $`\rho`$ by an idle reference $`|\psi\rangle`$. Write $`E_{ST}(R)`$ for a block of the compressed effect and set
```math
 u_{ST}(x)=\mathbb E_R\left[\mathbf1_{r_S\ne r_T}
   (-1)^{(r_S+r_T)\cdot x} E_{ST}(R)|\psi\rangle\right].
```
Then $`a_x=\sum_{S\ne T}\sqrt{p_Sp_T}\langle\psi|u_{ST}(x)\rangle`$. Equal effective masks cancel from the centered test even if $`S\ne T`$. In the extractor choose an entangled input $`\sum_T\sqrt{q_T}|T,T\rangle`$, with $`q_T`$ proportional to $`\sqrt{p_T(1-p_T)}`$. Apply the clean block $`I-2E_R`$ by a sign on acceptance and inverse computation, retaining the input and output subset labels and the clean workspace outcome. For every distinct $S,T$ take a pivot in $`S\triangle T`$. Replacing that mask row by $`r_S+r_T`$ is a bijection on all public bits. Discard zero XOR, Fourier transform the other rows with zero outcome, then Fourier measure the XOR. As in the single-copy calculation, the amplitude for $x,S,T$ is $`-2\sqrt{q_T}u_{ST}(x)`$. The reference and side registers need no postselection. Weighted Cauchy–Schwarz gives
```math
 |a_x|^2\le\left(\sum_T \frac{p_T(1-p_T)}{q_T}\right)
       \sum_{S\ne T}q_T\|u_{ST}(x)\|^2 .
```
The first factor is $`C_{k,t}`$. This proves the simultaneous probability lower bound. For any uniform tester and reproducibly preparable side state that pass the polynomial-budget criterion on every YES, native verification gives SAT in BQP. The external premise P=BQP then implies P=NP. The uniform source of the tester signal remains open.

## A many-copy positive test that can be built on every input today

For $k=4(n+4)$ take the fixed perfect matching of addresses $`(1,2),(3,4),\ldots`$. On each virtual copy measure the orthonormal symmetric and antisymmetric states of these pairs. The pair is uniform and its sign reports exactly the parity of $x$ at the XOR of its two masks. Use $t=3k/2$ copies. With probability at least $`1-2e^{-3}`$ at least half the pairs are observed. Indeed the expected missed count is at most $`(k/2)e^{-3}`$, and Markov gives the claim. Conditional on the observed pair names, the distinct XORs are independent fair rows, since the pairs are disjoint. At $n+4$ or more distinct rows their binary rank is $n$ with probability at least $`1-2^{-4}`$ by a union bound over nonzero kernel words. Thus with probability $`p\ge(1-2e^{-3})(1-2^{-4})`$ the tester learns $x$ by Gaussian elimination. Reject rank failure. On recovery run the original raw verifier and accept exactly its satisfying words. The individual read is the measurement from the Hidden Matching protocol. [Bar-Yossef, Jayram and Kerenidis](https://doi.org/10.1137/060651835)

For $W$ the exact satisfying representatives, the centered score is **exactly**
```math
                         a_x=p(\mathbf1_{x\in W}-|W|/2^n).
```
At fixed $R$ the observed pair names and rank-success probability are independent of $x$, proving the same-word centering identity before averaging $R$. On a nonempty proper native verifier, one forbidden ternary pattern already implies $`|W|/2^n\le7/8`$. Every YES therefore gives constant centered score on every witness with this efficiently constructible tester, without solving SAT. The tester requires virtual copies as inputs. A general efficient extraction theorem from this many-copy acceptance condition alone would unconditionally put SAT in BQP. This rules out using a positive test at that copy budget as evidence that physical preparation or witness extraction has improved.

## Capacity at fixed masks

Set $D=2^n$ and $`m_R(s)=\sum_{S:r_S=s}p_S`$. If a hidden word is uniform, the maximum probability of guessing it from the supplied $t$ copies at this $R$ is
```math
           P_{\rm opt}(R)=D^{-1}\left(\sum_s\sqrt{m_R(s)}\right)^2 .
```
The tensor amplitudes give one orthonormal fiber vector per occupied $s$ and coefficient $`\sqrt{m_R(s)}(-1)^{s\cdot x}`$. Average any guessing measurement over simultaneous translation of the word and its guess. The measurement is now generated by conjugating a seed effect by the sign characters. Completeness forces its diagonal on the occupied fibers to be $1/D$. Positivity bounds all off-diagonal magnitudes by $1/D$, giving the upper bound. The effect with all entries $1/D$ and its translates attain it. The formula is the geometrically uniform state measurement specialized to this binary walk. Implementing it efficiently would require additional information about the fibers of the **actual mask sum**, which differs from the efficient combinatorics of tuple parity subsets above. [Eldar and Forney](https://arxiv.org/abs/quant-ph/0005132) · [Related subset-sum measurements](https://arxiv.org/abs/quant-ph/0501044)

In particular $`P_{\rm opt}\le\min(1,L/D)`$, irrespective of preprocessing or computation. Conversely
```math
  \mathbb E_R \sum_s (m_R(s)-1/D)^2
                =(1-1/D)\sum_S p_S^2 .
```
Two distinct subsets collide under the random rows with probability $1/D$. A collision of two independent parity subsets means every index in the combined $2t$-tuple appears an even number of times. Union bound over pairings of the positions gives $`\sum_Sp_S^2\le(2t-1)!!/k^t\le(2t/k)^t`$. The expected total variation from uniform is consequently at most $`\tfrac12\sqrt{D(2t/k)^t}`$. Since the affinity with uniform is at least one minus this variation, the formula for $`P_{\rm opt}`$ gives average guessing success at least $`1-\sqrt{D(2t/k)^t}`$. For example at $k=n^3$ a sufficiently large constant times $`n/\log n`$ virtual copies carry enough information for high average guessing success. This capacity statement makes no efficiency claim for that measurement. The linear-copy matched-pair algorithm above is efficient.

The [finite controls](../experiments/copy_budgets_for_native_parity_tests.py) compare tensor-state, compressed-effect, mask-centering, and guessing calculations directly, including repeated masks and two different copy baselines.
