# The information price of a weak late answer at expected cost

[The earlier argument](the-quantum-adversary-cost-of-a-late-public-choice.md#one-late-question) charges quantum information about a file of $r$ independent inputs. At correlation $`\beta\downarrow0`$ it needed a cap of $`o(\beta A)`$ or an actual mean of $`o(\beta^2 A)`$, where $A$ is the query adversary bound. The extra factor of $`\beta`$ came from cutting off the computation before testing for information.

**Measured stops.** At actual mean $`\bar T=o(\beta A)`$, including arbitrarily weak correlation $`0\lt\beta\le1`$, a retained state $M$ must have

```math
I(X:M)\ge(1-o(1))rF(\beta),\qquad
F(z)=1-H_2((1+z)/2).
```

Here $X$ is the **full input**. The reader can use the state adaptively and query anywhere in $X$ after receiving one independent uniform question. In particular the information price per question for vanishing correlation is at least $`(1-o(1))\beta^2/(2\ln 2)`$ bits. The scale of the mean and the leading information bound are both sharp on the usual adversary law. On a second distribution with four possible sets of valid answers, even the two unrestricted types individually require mean $`\Omega(\beta A)`$ at $`I(X:M)=o(r\beta^2)`$.

The operative rule is that the decision to stop is recorded. Each actual oracle invocation costs one. Within the invocation the addresses and answer targets can be coherent, including a bypass target. If the algorithm retains coherence between calling and skipping and later recombines them, the whole invocation still counts. Charging only squared query amplitudes in that case would invalidate this conclusion.

## Inputs and comparisons

For a nonconstant partial sign function $f$ on bit strings take two laws $`\nu_+,\nu_-`$ supported on the respective signs. Use a real symmetric matrix $`\Gamma`$ supported across the two signs with

```math
\|\Gamma\|=1,\qquad
\langle\sqrt{\nu_+},\Gamma\sqrt{\nu_-}\rangle=1,\qquad
\max_a\|\Gamma\circ\Delta_a\|\le1/A ,
```

where $`\Delta_a(x,y)={\bf1}_{x_a\ne y_a}`$. Use $`A\ge1`$. Each coordinate has law $`(\nu_++\nu_-)/2`$. Write $`v=(\sqrt{\nu_+}+\sqrt{\nu_-})/\sqrt2`$ and $`P=\mathrm{diag}(f)`$. Equality of the unit-vector matrix element implies $`\Gamma v=v`$ and $`P\Gamma P=-\Gamma`$ follows from support. For an optimal ordinary adversary, apply a simultaneous diagonal sign change to make the top unit eigenvector nonnegative. Its two sign restrictions have the same norm by anticommutation. This gives such laws with $`A=\Theta(Q(f))`$ by the [adversary characterization](https://arxiv.org/pdf/1011.3020#page=2).

* [Ben-David and Ebtehaj, version three, Lemma 6.12](https://arxiv.org/pdf/2610.06835v3#page=53) supply exactly the optimization of $A$ above for **prescribed** opposite laws as their $`\mathrm{sfAdv}`$. Their Theorem 7.12 relates it to constant-error queries on many independent draws with a **common hidden answer**. Here different positions have independent answers. We grant that comparison and their distributional XOR theorem, Theorem 8.11. This proof uses the signed witness directly.
* [Ben-David and Blais, Theorems 5.2 and 5.5](https://cs.uwaterloo.ca/~eblais/assets/pdf/minimax.pdf#page=32) treat small bias on one hard distribution, with logarithmic losses and a randomized choice among quantum algorithms. An input-dependent stopping time after reading a retained encoding need not be a mixture with the costs fixed in advance. The [central-layer comparison](separating-central-weight-layers-by-independent-prism-attachments.md) charges the live probabilities for an unadvised reader. The step below keeps those charges in a comparison of **two different states** for every input.
* [Belovs and Yolcu, Definition 4.1 and the discussion on pages 12–13](https://arxiv.org/pdf/2301.02003v1#page=12) permit the more general sum of squared active amplitudes. Their representation of measured computation by retaining outcomes is enough here. A finite test below separates these charges.

The preparation has unlimited access to $X$. Its entire retained system, including accessible classical records and shared randomness, is in $M$. Write $`\omega_X`$ for its conditional state and $`\omega=\mathbb E\omega_X`$. The late reader gets the requested index and this one system. No more messages are supplied. For $b$ qubits of memory the information is at most $b$ bits. If the reader starts with independent prior entanglement and receives $b$ qubits, include its entangled share in $M$. Its marginal is independent of $X$, so the chain rule and the two conditional entropy bounds give at most $`2b`$ bits. A bound just on information about the answer list would miss the [separately readable pad](what-quantum-memory-saves-before-a-public-history-is-chosen.md#checks-and-limits).

## The capped experiment

First impose a cap $T$ on the number of calls. Denote the correlation by $g$ and the mean calls by $t$, both averaged over the uniform question, the file and all operations. Outputs may be signs or scores in $`[-1,1]`$. For $`S\gt0`$ put

```math
\begin{aligned}
a&=e^{S/2}-1,& x&=aT/A\le 1/10,& c&=x e^x,\\[0pt]
C&=2e^{2x}-1,& \tau&=\tanh(S/2),& b&=8e^S/A .
\end{aligned}
```

The finite estimate we will use is

```math
\frac{I(X:M)}r\ge
\frac{\lambda(g-bt)-\tau^{-1}\ln\cosh(C\lambda)}{\ln2}
\qquad(\lambda\ge0). \qquad (1)
```

The price multiplies the **actual mean**, while $T$ only enters the permissible constants. To prove it, include a formal input register. The reader for index $i$ is an isometry $V$ from this register and the memory to the register and terminal workspace. It leaves basis input values unchanged. Purify all nonquery operations and retain measurement records. Group stages by the number of actual queries completed. Each stage first processes without queries until either stopping or calling again. Across stopped histories pad by the identity while other histories continue. Use a finite processing cutoff first. For an almost surely terminating procedure on the actual distribution, cut off processing with score zero, then pass to the limit in (1). The bound with a finite query cap needs no termination assumption on the reference state.

Write $Z$ for the terminal score observable, a Hermitian contraction respecting all classical records. Define

```math
B_i=V^*(P_i\otimes Z)V,\qquad
N_i=\sum_{j=1}^T L_j^*L_j ,
```

where $`P_i`$ acts on coordinate $i$ and $`L_j`$ is the prefix just before call $j$, projected onto its still live histories. Both operators are diagonal in the file register with possibly noncommuting blocks on memory. Their actual expectations averaged over $i$ are $g$ and $t$. The maps, records and scores can depend on $i$.

### Control of both live vectors

Use the same similarity on every workspace, with the identity extension understood. Set

```math
D_i=(I-\Gamma_i)/2,\qquad D=\sum_i D_i,\qquad
Y_s=e^{sD/2}Y e^{-sD/2},\quad |s|\le S .
```

Each $`D_i`$ lies between zero and the identity. One call $Q$ is a direct sum over addresses, using the Fourier basis for an XOR target. A private block uses a single input bit of a single coordinate, possibly complemented. For its diagonal phase $Z_a$, the commutator with the relevant $`\Gamma_i`$ is $`2(\Gamma_i\circ\Delta_a)Z_a`$. The other coordinates commute. Nonquery maps are unchanged by the similarity. On each address block the similarity on a commutator uses only the one local $`D_i`$, multiplying norm by at most $`e^{|s|/2}`$. Consequently

```math
\|[D,Q]\|\le1/A,\qquad
\|Q_s-Q\|\le a/A,\qquad
\|[\Gamma_i,Q]_s\|\le 2e^{S/2}/A .
```

The middle bound integrates $`[D,Q]_s/2`$. The same estimates hold for the inverse query. In particular $`\|V_s\|\le e^x`$ and $`\|V_s-V\|\le e^x-1`$ by telescoping.

Let $L$ stack the maps $`L_j`$. For each vector $`\psi`$, telescope with ordinary prefixes and transformed suffixes. The error at a query is zero on already stopped branches. Hence

```math
\begin{aligned}
\|(L_{j,s}-L_j)\psi\|&\le (a/A)e^x\sum_{d\lt j}\|L_d\psi\|,\\[0pt]
\|(L_s-L)\psi\|&\le c\|L\psi\| .
\end{aligned}
```

The second bound uses that the strictly lower triangular matrix of ones has norm at most $T$. Apply this for both signs of $s$. With expectations on any unit vector $`\psi`$,

```math
\mathrm{Re}\langle N_{i,s}\rangle
=\mathrm{Re}\langle L_{-s}\psi,L_s\psi\rangle
\ge(1-2c-c^2)\langle N_i\rangle
\ge\tfrac12\langle N_i\rangle . \qquad (2)
```

Here $`c\le1/8`$. Unrestricted similarity need not preserve the positivity of this real part.

### The signed response

Write $`R_i=(B_{i,s}+B_{i,-s})/2`$ for the Hermitian part. The terminal sign transforms to $`P_i e^{s\Gamma_i/2}`$ by anticommutation. Its Hermitian part has norm at most $`\cosh(s/2)`$. In $`B_{i,s}=V_{-s}^*(P_{i,s}\otimes Z)V_s`$, replacing the two transformed maps by $V$ changes norm by at most $`e^{|s|/2}(e^{2x}-1)`$. In particular

```math
\|R_i\|\le C\cosh(s/2),\qquad
|\langle\{\Gamma_i,R_i\}\rangle|
\le(8 e^S/A)\langle N_i\rangle . \qquad (3)
```

For the second estimate push the anticommutator backwards. It is zero at the terminal observable. It passes through nonquery maps and their adjoints. For a remaining response $Y$ immediately after a query the identity is

```math
\{\Gamma_i,Q^*YQ\}=
[\Gamma_i,Q^*]YQ+Q^*\{\Gamma_i,Y\}Q+Q^*Y[Q,\Gamma_i] .
```

The first and last terms are supported on the live subspace on **both sides**. The commutator is zero on the stopped subspace. Also $Y$ has no cross terms between the two subspaces, since the terminal score respects the permanent earlier stop flag and the future computation keeps that record. These projections commute with the similarity.

At stage $j$ the two outside terms after transformation have total norm at most $`4 e^S e^{2x}/A`$. Indeed the remaining response costs at most $`e^{S/2}e^{2(T-j)a/A}`$, one extra query costs at most $`e^{a/A}`$, and each commutator costs at most $`2e^{S/2}/A`$. The prefix factors sandwiching those terms are $`L_{j,-s}^*`$ and $`L_{j,s}`$. Cauchy–Schwarz over stages gives the claim using $`4e^{2x}(1+c)^2\lt8`$. Taking the Hermitian part is allowed because $`\Gamma_i`$ commutes with $D$.

At $`s=0`$ the same argument, without any condition on $T$, gives $`4\langle N_i\rangle/A`$. On $`w=v^{\otimes r}`$ tensored with any independent initial memory, $`\Gamma_i`$ has eigenvalue one. Thus with no initial information the absolute correlation costs at least $`|g|A/2`$ in expected calls, by taking a limit of caps. A correlated retained state does not satisfy this eigenvector argument.

### A decreasing similarity

Put $`H=\sum_i(B_i-bN_i)`$. For each unit vector let $`g_i=\langle\Gamma_i\rangle`$, $`d_i=(1-g_i)/2`$, and $`d=\langle D\rangle/r`$. Then

```math
\langle R_i\rangle=
\mathrm{Re}\langle(I-g_i\Gamma_i)\psi,R_i\psi\rangle+
\tfrac{g_i}{2}\langle\{\Gamma_i,R_i\}\rangle .
```

The first vector on the right has norm at most $`\sqrt{1-g_i^2}=2\sqrt{d_i(1-d_i)}`$, since $`\Gamma_i^2\le I`$. The price in (2) covers the second term by (3). Summing over $i$ and applying Cauchy–Schwarz gives

```math
\mathrm{Re}\langle H_s\rangle/r\le
2 C\cosh(s/2)\sqrt{d(1-d)}. \qquad (4)
```

For $`\lambda\gt0`$, write $`\ell=C\lambda`$. Along $`0\le u\le\lambda`$ take

```math
h=C(\lambda-u),\qquad z=\tanh(s(u)/2)=\frac{\tau\sinh h}{\sinh\ell},
\qquad a_*=-s'(u)=\frac{2C\tau\cosh h}{(1-z^2)\sinh\ell}.
```

Thus $`s(0)=S`$ and $`s(\lambda)=0`$. For any unit initial memory vector $`\xi`$ let

```math
\Psi(u)=e^{s(u)D/2} e^{uH/2}(w\otimes\xi).
```

Its initial norm is one because $`Dw=0`$. Apply (4) to the unit vector in its direction. With $`K=C\cosh(s/2)`$,

```math
\begin{aligned}
\frac1r\frac{d}{du}\ln\|\Psi(u)\|^2
&\le -a_*d+2K\sqrt{d(1-d)}\\[0pt]
&\le\frac{\sqrt{a_*^2+4K^2}-a_*}{2}\\[0pt]
&=\frac{C\sinh\ell}{\sqrt{\tau^2+\sinh^2\ell}+\tau\cosh h}
\le\frac{C\sinh\ell}{\tau(\cosh\ell+\cosh h)} .
\end{aligned}
```

The second inequality follows by maximizing on $`0\le d\le1`$, or squaring after moving $`a_*d`$ to the right. The equality rationalizes the numerator and substitutes $z$. The integral in $h$ uses

```math
\frac{d}{dh}\ln\frac{\cosh((\ell+h)/2)}{\cosh((\ell-h)/2)}
=\frac{\sinh\ell}{\cosh\ell+\cosh h}.
```

At the final endpoint the similarity disappears. Since $H$ is diagonal in the file and the squared coordinates of $w$ are exactly its probabilities, integrating and mixing the pure memory vectors according to $`\omega`$ gives

```math
\ln\mathbb E\,\mathrm{Tr}(\omega e^{\lambda H_X})
\le (r/\tau)\ln\cosh(C\lambda).
```

Use the [single spectral test](what-quantum-memory-saves-before-a-public-history-is-chosen.md#from-one-spectral-test-to-the-amount-of-memory) on $`\omega_X,\omega`$, measuring both in the spectral resolution of $`H_X`$. The classical relative entropy lower bound in nats is $`\lambda\,\mathrm{Tr}(\omega_X H_X)-\ln\mathrm{Tr}(\omega e^{\lambda H_X})`$. Average, use concavity of the logarithm and divide by $`r\ln2`$ to get (1). Neither the exponential nor the spectral measurement is requested of the physical reader. In particular the argument never runs different readers on independent copies of the advice.

## The actual stopping time

Let the original reader achieve mean success at least $`(1+\beta)/2`$ and have expected duration $`\bar T`$. Force a fair guess if it requests call $`T+1`$. The correlation lost is at most $`\bar T/(T+1)`$. Optimizing (1) by the binary entropy identity for $`\ln\cosh`$ gives

```math
\frac{I(X:M)}r\ge \frac1\tau F\left(
\frac{\tau}{C}\left(\beta-\frac{\bar T}{T+1}-\frac{8e^S\bar T}A\right)_+
\right). \qquad (5)
```

Set $`p=\bar T/(\beta A)\to0`$. For $`p\gt0`$ small choose $`e^S=p^{-1/3}`$ and $`T=\lfloor A\sqrt p\rfloor`$. Then $`x\le p^{1/3}`$, the truncation costs at most $`\beta\sqrt p`$, and the price is $`8\beta p^{2/3}`$. This includes a zero cap. When $`p=0`$ just take zero cap and let $S$ grow. Since $`F(z)/z^2`$ extends to a continuous strictly positive function on $`[0,1]`$, the asserted relative information bound follows uniformly.

**Sharp scales.** Under the balanced product law store the answer bits through independent binary symmetric channels with crossover $`(1-\beta)/2`$. The retained information is exactly $`rF(\beta)`$ bits with no late calls. The physical bit length of this example is $r$, assuming fresh hidden noise at preparation. For actual bit compression at fixed accuracy and growing $r$, use the [uniform covering argument](what-quantum-memory-saves-before-a-public-history-is-chosen.md#a-matching-uniform-upper-bound). At zero information and small $`\beta`$, run a constant-error solver on a fraction $`O(\beta)`$ of requests and guess fairly otherwise. This gives mean $`O(\beta A)`$ for an optimal ordinary adversary and hence matches the memory-free order. The latter upper bound uses the ordinary query characterization. There is no assertion that every pair of prescribed laws has an equally cheap one-draw solver.

## Both forced signs and all four durations

Use two independent arms conditional on their types. Each arm has the same one-arm bit function and laws as above. For the forced experiment choose $`(+,-)`$ and $`(-,+)`$ with equal probabilities, independently across histories, and ask for the positive arm. For the duration experiment give each history a uniform type among all four, including $`(+,+)`$ and $`(-,-)`$. There is no correctness condition on those last two types.

For any two distinct types $u,v$ with their prescribed laws, construct the cross block of the two-type adversary by tensoring one operator per arm. On a changed arm use the appropriate cross block of $`\Gamma`$ or its adjoint. On an unchanged arm use the identity on that sign class. The tensor maps the square-root vector of one law onto the other and has norm one. A bit mask affects just its own factor. Thus the same $A$ works on each pair. Formula (5) applies directly to the forced experiment.

For the four-type experiment fix $`S=1`$ and $`T=\lfloor A/256\rfloor`$, so $`x\le (e^{1/2}-1)/256`$. Let $`M_u`$ be the expected number of calls up to the cap conditional on the requested type being $u$, with the index uniform before conditioning. Let $`E_u`$ be the corresponding mean of **any** statistic in $`[0,1]`$ of this capped run. For an event of attempting the next call we may compute the next decision without executing that call. There is an absolute $K$ such that

```math
|E_u-E_v|\le K\sqrt{I(X:M)/r}+\frac{4e}A(M_u+M_v). \qquad (6)
```

Reveal the set $J$ of histories of type $u$ or $v$ and all inputs outside $J$ for the analysis only. Conditional on this information the inputs in $J$ have the independent two-type law. All other probes have fixed values. Use (1) multiplied through by the number of positions for each conditional experiment, with score twice the statistic minus one and a common choice of sign orientation. Take the same $`\lambda`$ throughout and zero contribution at empty $J$. The chain rule bounds the mean conditional information by $`I(X:M)`$. The mean summed correlation is $`(r/2)|E_u-E_v|`$, and the mean summed cost is $`(r/4)(M_u+M_v)`$, by summing over the actual positions. Hence

```math
\frac{I(X:M)}r\ge\frac1{2\tau}
F\left(\frac{\tau}C\left(|E_u-E_v|-\frac{4e}A(M_u+M_v)\right)_+\right).
```

Use $`F(z)\ge z^2/(2\ln2)`$ to obtain (6), for instance with $`K=2C\sqrt{\ln2/\tau}`$.

Suppose $`I(X:M)=o(r\beta^2)`$ and on some subsequence one type has actual mean $`o(\beta A)`$. Then every capped mean has this property. In fact for $`T\ge1`$ use the capped duration divided by $T$ as the statistic in (6). With $v$ the fast type, $`4eT/A\le1/2`$ gives

```math
M_u\le3M_v+2KT\sqrt{I(X:M)/r}.
```

The chance of timeout on any type is at most $`M_u/T=o(\beta)`$, since $`T\ge A/512`$ in this case. For $`T=0`$, $A$ is bounded and the fast type attempts even one call with probability $`o(\beta)`$. Apply (6) with the event of attempting one to obtain the same conclusion on every type.

If success on each forced sign is at least $`(1+\beta)/2`$, the probabilities of choosing the first arm on the two forced types must differ by at least $`\beta-o(\beta)`$ after capping. But (6) gives $`o(\beta)`$ for this difference. This contradiction proves the four separate lower bounds on expected duration. Equivalently one may require just the average success on the two equally weighted forced signs. Conditioning the reader's memory on the particular requested type for free would change the experiment.

### The public representation

Take the [tripartite shift on signed activations](the-quantum-adversary-cost-of-a-late-public-choice.md#return-to-numbered-activations) with $`r=2^h`$ histories, symbol length $`d=12\log_2 m`$ at a power of two $m$, and the original public matrix pair. A history fixes the first $h$ variables. Its next bit chooses the arm. A legal positive extension picks a satisfying triple and has its signed arithmetic lift. A negative arm has no such triple. Unrestricted preprocessing can read every activation and solve every history. Supply only its retained system after the uniform late request is chosen independently.

The name count is $`n=h+O(d+((m^3+rm)d)^{1/3})`$. A call to an absolute position in the $`8\binom n3`$ clause alphabet and either trial uses $`O(\log n)`$ address bits and a single coherent response. History and branch pins are known. The public matrices and quinary clause offsets are fixed. Each variable ternary position is one bit from one history or its complement, so it respects the direct sum in the proof. The preprocessing and late clocks have different charges. Neither the full matrix operations nor arbitrary functions of a batch of permissions are one free late probe.

By [Ambainis and Belovs, Theorem 8](https://arxiv.org/pdf/2301.09218v2#page=4) one arm has $`A=\Omega(m^{1/3})`$ under optimal ordinary adversary laws. Symbol access simulates bit access with constant overhead. For the [good public offsets](the-quantum-adversary-cost-of-a-late-public-choice.md#a-public-example-where-degree-misses-the-cost) the earlier bounded degree $`O(\log m)`$ still suffices at a fixed history. The four expected costs are individually $`\Omega(\beta m^{1/3})`$ at the stated small information budget. Selecting good offsets or sampling the optimal law uniformly in polynomial time is not required for the lower bound. The compiler given the offsets and a direct triple scan are polynomial. The result limits a late oracle reader. It neither rules out unrestricted polynomial time nor settles the conditional objective under $`P=\mathrm{BQP}`$.

## Abrupt and interfering controls

The [finite replay](../experiments/check_late_queries_with_an_abrupt_measured_stop.py) calls the [response and cost tests](../experiments/charging_active_queries_in_a_tilted_late_response.py) on the original $`343`$-name public controls. The $`64`$ opposite input pairs yielded $`128`$ signed lifts. Use the two first-arm digit-four slots from the first two lists, complementing the second reading. Call the bits $x,z$ and write $Y$ for the correct sign. The finite adversary has $`A=\sqrt{392}/9`$.

* On a measured active flag query $x$. At zero give a fair answer. Otherwise query $z$ too and output $`(-1)^{x\oplus z}`$. The active cost is $`1+x`$ with mean $`3/2`$. The mean of $`Yx(-1)^{x\oplus z}`$ is $`1/4`$. An independent flag of probability $`1/256`$ and a fair answer otherwise give mean $`3/512`$ and correlation $`1/1024`$. Dropping the price from (4) fails already at $`s=0,d=0`$ on the top vector.
* On the active sector at $`S=0.2,T=2`$, the smallest eigenvalue of the real part of the transformed cost relative to the actual cost was about $`0.99948`$. At $`s=8`$, outside the permitted range, it was about $`-0.60141`$. The code checks the signed anticommutator and the norm bounds separately. Two independent histories and one qubit, tested with the incompatible active projectors onto $`|0\rangle`$ and $`|+\rangle`$, give $`4096`$ files. Advising by the top vector of the sum of signed responses yielded correlation $`0.33839`$, mean $`0.90089`$ and information $`0.96592`$ bits. The spectral calculation was checked at three exponents. Twenty numerical quadratures and three bias regimes test the scalar estimates.
* Instead prepare amplitudes $`\sqrt{1-p},\sqrt p`$ and apply both phases to just the second component. Measure in the plus-minus basis. Since $`\mathbb E Y(-1)^{x\oplus z}=1/2`$, the correlation is $`\sqrt{p(1-p)}`$. For $`p=1/256`$ it is about $`0.06238`$. The squared query amplitudes total $`2p=1/128`$. Substituting this for expected calls in the memory-free estimate would be false. Two physical invocations occur. In this control the continuation couples the skipped and active components, so the two-sided live projection used in (3) is unavailable.

[Lean 4.19](../lean/WeakLateQueryClock.lean) checks the scalar envelope from (4), absorption in (6) and the lower coefficient in (2) at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The operator argument, entropy transfer and growing public application are mathematical proofs. The numerical examples are finite diagnostics.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_late_queries_with_an_abrupt_measured_stop.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/WeakLateQueryClock.lean
```
