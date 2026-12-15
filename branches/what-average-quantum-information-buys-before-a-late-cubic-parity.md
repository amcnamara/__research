# What average quantum information buys before a late cubic parity

[A fixed cap on physical traffic](when-a-public-question-forces-traffic-across-the-entire-line.md) allows a direct measurement of the signed reply operator and forces more advance information for silence. The simultaneous cut result uses public schedules.

A register can carry vanishingly little information about the flags on average even when the [collision test](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md) charges almost the entire word length. In that regime a late communication cost still follows. The proof chooses the protocol simulator on its true input, then changes the input **once** for a bounded score. The same approximation must serve every subset of scored positions.

## The retained information tradeoff

Use the [original schedule](information-received-after-a-late-cubic-parity-challenge.md#which-information-is-charged). Each ordered site holds a flag $`W_i`$. Initially the $m$ flags are independent fair bits with law $`\pi`$. The field element $`x=x_0+\sum_i v_iW_i`$ has public coefficients in $`\mathbb F_{2^b}`$ of binary rank $h$. Keep a word $w$ with probability $`f(w)`$, mean $`p\gt0`$. Write $`\mu=\pi f/p`$ for the retained law. On success the joint input, including the distributed quantum memory $E$, is

```math
 \rho_{WE}=\sum_w\mu(w)|w\rangle\langle w|\otimes\rho_w,
 \qquad \sigma=\rho_E,\qquad
 \chi=I(W:E)_\rho=D(\rho_{WE}\Vert\rho_W\otimes\sigma).
```

All systems are finite. Include all inherited input-dependent work in $E$. Independent shared entanglement is free. Local processing of the given flags can occur inside the protocol. The verifier broadcasts a fresh independent uniform binary linear functional $a$. The product of the sites' reply signs times $`(-1)^{a(x^3)}`$ has mean $`\beta\gt0`$ on the retained law, including all failures after that broadcast.

At each cut use the [receiver price](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#the-actual-conditional-input) $`C_j=\tfrac12\mathbb E_a\sum_i I(M_i:R\mid B_i)`$ in bits. Each message $`M_i`$ crossing the cut pays against the inaccessible purification $R$ of the **whole** retained density, with the receiving side's current registers $`B_i`$ as conditioning systems. Keep local environments. The schedule is fixed given the mask. Communication of private timing or routing data also uses the scheduled wires. Sum over all cuts crossed, including intermediate cuts on a long send.

Choose $h$ independent columns in site order. Index the cuts after columns $`1`$ through $`h-1`$ of this list by $j$. Put $`l_j=\min(j,h-j)`$, $`\theta=\beta^2/4`$, $`R_j=(l_j-1)/2-\log_2(1/p)`$. Write $`H_2`$ for binary entropy, and $`y_+=\max(0,y)`$. Then

```math
 \boxed{\displaystyle 2C_j\ge
 \big(\theta R_j-H_2(\theta)-\chi\big)_+.}
 \qquad (1)
```

Consequently $`\sum_{\rm cuts} C_j\ge(1/64-o(1))\beta^2 h^2`$ when $`\log_2(1/(p\beta))=o(h)`$ and $`\chi=o(\beta^2 h)`$. Indeed $`\sum_j l_j=\lfloor h^2/4\rfloor`$ and $`H_2(\theta)\le\theta\log_2(e/\theta)`$. The charge $`\chi`$ is a single joint quantity subtracted at each cut. No assertion is made that preparing the retained input costs that amount. With no traffic on rejection the late price per initial draw is $p$ times the conditional price. Independent restarts waste $`(1-p)/p`$ attempts on average.

The [classical-label argument](what-a-correlated-success-flag-costs-at-the-late-cubic-question.md) already works up to $`o(\beta h)`$ bits of classical advance information. It needs an actual decomposition into labels. The quantum bound here leaves an interval between those scales when $`\beta`$ vanishes. The superposed information cost in [Chailloux and Scarpa v3, Proposition 14](https://arxiv.org/pdf/1310.7787v3#page=15) uses two information quantities on different input-superposed states. Here the flags are classical and the Holevo information is about their joint memory in a single density.

## Simulate first and smooth once

Fix the width and a cut. Take any $`c\gt C_j`$, with an arbitrarily small fixed simulation tolerance. Use [Touchette v1, Definition 8, equation (3.21) and Theorem 2](https://arxiv.org/pdf/1404.3733v1#page=15) as in the [ordered-mask proof](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#from-a-physical-protocol-to-the-tensor-test). Simulate the two grouped reply bits for $n$ independent copies on the actual retained input. Use independent masks. Batch equal masks and choose a strict rate slack for each of the finitely many masks. With probability tending to one all batch sizes clear their simulation thresholds and their total bill is at most $`cn`$ qubits. Use fixed replies on the other schedules. This caps communication on every tuple and changes the mean sign by $`o(1)`$. The simulation compares marginals with reference, which suffices for the average sign.

Choose the purification carrying a reference copy of the classical flags and a purification of each conditional advice state. Read the reference flags for scoring. Their measurement commutes with the simulator. After the unused purifiers are traced out, the score is a bounded linear functional on the classical-quantum input $`\rho_{WE}^{\otimes n}`$, with the scoring copy of each flag retained. Such a copy can equally be made from the classical input at the beginning. It is never supplied to the parties. This step keeps the simulation rate calculated **before** measuring any reference.

For fixed $`0\lt\delta\lt1/4`$, [Tomamichel and Hayashi v3, Definition 2 and equation (35)](https://arxiv.org/pdf/1208.1478v3#page=19) give a subnormalized state within purified distance $`\delta`$ of this input, dominated by $`2^{n\chi+o(n)}(\rho_W\otimes\sigma)^{\otimes n}`$. The support condition holds on the positive flag blocks and the support of $`\sigma`$. Dephase the flags. This preserves domination and does not increase the distance. Normalize the result to $`\widetilde\rho_n`$. The trace was at least $`1-2\delta`$, so normalization affects the exponent by $`O(1)`$. The trace norm error is at most $`4\delta`$, including normalization. Hence

```math
 \widetilde\rho_n\preceq 2^{n\chi+o(n)}(\rho_W\otimes\sigma)^{\otimes n}.
 \qquad (2)
```

Use this **one** new input for all mask tuples. If the tolerance is $`\varepsilon`$, its mean signed score is at least $`\beta-4\delta-\varepsilon-o(1)`$. We charge no information cost computed on this auxiliary law. There is no assertion that its blocks can be subtracted from the corresponding original states with positive remainder.

## Pay for selection just on the scored copies

Let $J$ be any subset of $k$ scored coordinates. Treat the unscored classical flags as additional distributed memory, left and right parts on their original sides. Form the reference $`\Omega=\rho_W^{\otimes(n-k)}\otimes\sigma^{\otimes n}`$ on all this memory. It includes the **joint** retained flag law at each idle position. At active flag tuple $z$, divide the block of $`\widetilde\rho_n`$ by the original uniform probability $`\pi^{\otimes k}(z)`$ to obtain $`K_z`$. By (2),

```math
 \mathbb E_{\pi^{\otimes k}}\mathrm{Tr}K_z=1,\qquad
 0\preceq K_z\preceq d\Omega,\qquad
 d=2^{n\chi+o(n)}p^{-k}.
```

Here only the $k$ active factors use $`\mu\le\pi/p`$. Replacing every idle law by the product of its marginals could destroy support. Replacing every idle law by the original uniform law could cost another $`p^{-(n-k)}`$.

The [Lean matrix bound](../lean/HolevoAdviceBlocks.lean) gives

```math
 \Gamma_J=\mathbb E_{\pi^{\otimes k}}\mathrm{Tr}(K_z^2\Omega^{-1})\le d .
```

To see the step with no commutation assumption, restrict to the reference support. For $`A=K_z/d`$ and $`B=\Omega^{-1}A`$, expand

```math
 A-A B=(I-B)^* A(I-B)+B^*(\Omega-A)B\succeq0.
```

Take traces, rescale and sum using the average trace above. Lean 4.19 checks `HolevoAdviceBlocks.blocks` and `scaled` at trust zero with the three standard axioms.

Let $F$ be the density, relative to uniform signs, of the entire vector of correctness signs under the fixed simulator on $`\widetilde\rho_n`$. Use [the ordered question estimate, equation (2)](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#ordered-pairs-of-questions) at `169c8b13d`, with $`K_z`$ and $`\Omega`$ above. Idle questions may be fixed while applying the bound and averaged afterwards. The expectation keeps the independent uniform mask law, including the atypical tuples that receive fixed replies. Each schedule has its actual bounded message dimensions. Its independent prior ancillas can be supplied for all schedules in a common product state. Thus

```math
 |\widehat F(J)|^2\le 2^{2cn}\Gamma_J\,2^{-k(l_j-1)/2}
 \le 2^{2cn+n\chi+o(n)-kR_j}.
```

The same exponent error works for every subset. If (1) fails, take $`c\gt C_j`$ and $`0\lt t\lt\theta`$ such that $`tR_j-H_2(t)\gt2c+\chi`$. Convexity from zero gives $`sR_j-H_2(s)\ge tR_j-H_2(t)`$ for $`s\ge t`$. Hence

```math
 \sum_{|J|\gt tn}|\widehat F(J)|^2
 \le(n+1)2^{n(2c+\chi-tR_j+H_2(t))+o(n)}.
```

This tends to zero. The [low-degree density estimate](information-received-after-a-late-cubic-parity-challenge.md#a-cut-of-binary-rank) yields $`n\bar\beta^2\le4\lfloor nt\rfloor+2\ln 10`$ for the actual average sign $`\bar\beta`$ under the auxiliary law. Choose the fixed simulation tolerance plus $`4\delta`$ below $`\beta-2\sqrt t`$. For sufficiently large $n$ this is a contradiction. The order of limits is essential. Width, success law, bias and communication protocol are fixed as the copy count grows. This supplies no efficient uniform simulator as the width changes.

## A rare pure component

Take odd $`h=b=m`$, a field basis in site order and no offset. Require agreement on the $k$ outer pairs of flags, $`2k\lt h`$, for $`p=2^{-k}`$. There are $`D=2^{h-k}`$ equally likely retained words. Cubing is injective since $`3`$ is coprime to $`2^h-1`$. Supply the first site with

```math
 |\psi_w\rangle=\sqrt{1-r}\,|\mathrm{vac}\rangle+\sqrt r\,|x^3\rangle,
 \qquad 0\lt r\lt1,
```

using a vacuum orthogonal to all labels. Distinct states overlap by $`1-r`$. Their projectors do not commute. A classical mixture supplying exactly these pure states via fixed preparations indexed only by a label would need to distinguish the words, since a convex decomposition of a pure state has all nonzero summands on its ray.

The normalized Gram matrix has eigenvalue $`1-s`$ once and $`r/D`$ with multiplicity $`D-1`$, where $`s=r(1-1/D)`$. These are the nonzero eigenvalues of $`\sigma`$. Thus

```math
 \chi=H_2(s)+s\log_2(D-1),\qquad
 \Gamma=2^k\left(\sqrt{1-s}+(D-1)\sqrt{r/D}\right)^2 .
```

The second formula uses the [optimized collision charge](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#the-actual-conditional-input) relative to the original uniform law. Indeed the second matrix moment of the densities equals $`2^k\sigma`$. For $`k=O(\log h)`$ and $`r=h^{-3}`$, the collision logarithm is at least $`h-2+\log_2 r`$. The direct collision test gives zero at every cut. Yet $`\chi=O(h^{-2})`$, small enough for (1) at $`\beta=2h/(1+h^2)`$.

At $`h=4097`$, $`k=12`$, the collision logarithm exceeds $`4058`$ and $`\chi\lt6\cdot10^{-8}`$ bits. The [rational control](../experiments/one_quantum_advice_block_for_every_late_question.py) substitutes $`\chi\le(h-k+38)r`$ and $`H_2(\theta)\le26\theta`$, since $`3\lt2^{38}r`$ and $`3\lt2^{26}\theta`$. Summing (1) gives over $`0.05777`$ bits per success and over $`0.00001410`$ per initial attempt. The computation uses rational numbers after the displayed entropy bounds.

The same input permits the [coherent two-way return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs) at this bias. Leave the advice at the first site. Send a vacuum or the growing prefix with active probability $`u=1/(1+h^2)`$, phase the active branch by the answer, reverse, clear the message and measure the coin in the sign basis. This yields $`2\sqrt{u(1-u)}=\beta`$. Dephasing both branches gives zero bias. At any cut group the raw flags as $`U,V`$. In the pure-state entropy expression for each unhalved send charge, the right-side entropies are unchanged by the untouched left advice. On the left the conditional entropy of the advice given $U$ adds equally to the left entropy and its outward joint entropy with the message. On return this joint entropy is at most its outward value plus $`H_2(u)`$, by subadditivity on the two-dimensional branch register conditional on $U$. Thus the unhalved outward term is $`uH(U\mid V)`$ and the return costs at most that plus $`H_2(u)`$. The sum with the half factor is at most $`(h-1)(hu+H_2(u))/2`$, below $`0.502983`$ bits at this width. The physical schedule still sends quadratically many qubits.

## Which extractor results apply

[Quantum Measurement Adversary, Definition 5 and Theorem 2](https://arxiv.org/pdf/2106.02766v2#page=5) give a strong inner product guarantee after their specified local measurements with a success budget. The two conclusions protect a single side's view at a time. They could price a decoder that sees one such view once those hypotheses are met. The [phase-coded entangled control](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#what-the-extra-hypothesis-buys) illustrates why combining marginal guarantees needs an argument. Applying local Hadamards and measuring in the bit basis gives a uniform pad $T$ paired with $`T\oplus x^3`$, by Fourier orthogonality. Each of $`T,T\oplus x^3`$ alone is uniform even conditional on the word. Their two parity replies multiply to the target.

For the flag split $`U,V`$ on our pure example even the Markov condition of [Miller, Sandfuchs and Ferradini, Definition 3.3.1 and Corollary 4.5.3](https://arxiv.org/pdf/2503.05528v1#page=8) fails at every cut of the large control. The shared pairs give $`I(U:V)=\min(j,h-j,k)`$ and

```math
 I(U:V\mid E)=I(U:V)+I(U:E\mid V)-I(U:E)
 \ge\min(j,h-j,k)-\chi .
```

A different split **does** give an application of [their Theorem 4.4.1](https://arxiv.org/pdf/2503.05528v1#page=14). Take the fresh uniform mask and $`x^3`$ as the two sources, the identity as the one full-rank matrix and $E$ as the second source's quantum information. An observer of the mask and $E$ alone has absolute bias at most $`\sqrt{2G}`$, where $`G=(\mathrm{Tr}\sqrt{\sigma})^2/D`$. Indeed each $`\langle\psi_w|\sigma^{-1/2}|\psi_w\rangle`$ equals $`\mathrm{Tr}\sqrt\sigma`$ by symmetry and averaging. Hence $`(\mathrm{Tr}\sqrt\sigma)\sqrt\sigma/D`$ dominates every subnormalized state $`|\psi_w\rangle\langle\psi_w|/D`$. The conditional min-entropy is at least $`-\log_2 G`$. Apply that theorem with first entropy $h$, one output bit and rank deficiency zero. Double the trace distance for sign bias. This upper bound is $`O(h^{-3/2})`$ for the chosen $r$. It gives a real obstruction for advice-only reading. It excludes the parties' separate free flag-dependent replies and any late interaction, both present in (1).

## Replay

Run `python3 experiments/one_quantum_advice_block_for_every_late_question.py` with NumPy on the signed experiment tree. It includes the earlier collision tester. With three bits, the two outer flags equal, and $`r=1/4`$, the actual two-way readout has bias $`0.6`$ at summed price about $`0.144590913`$. The replay contracts all eight masks and both directions on both cuts with the advice and reference present.

In a separate three-copy check, project the advice onto configurations with at most one nonprincipal eigenmode of $`\sigma`$. The ten retained modes have total probability $`Z=0.90771484375`$ for each input tuple. The projected normalized vectors have squared overlap $Z$ with their original vectors. Every block has collision trace $`10/Z`$ against $`\sigma^{\otimes3}`$, since each single-word vector has total squared overlap $`1-s`$ with the principal direction and $s$ with its complement. All $`64`$ replacement blocks fail the test of subtracting one hundredth of the block from the corresponding original projection. The same replacement gives $`(10/Z)2^{|J|}`$ against each active subset's reference with the true idle flags. For $`512`$ mask triples the test uses a local interference observable on the first advice copy, depending on all left flags and masks. The other sign products also read idle bits. All eight coefficients share one nonnegative output law. The largest absolute change is about $`0.01619`$.

This is a communication bound on a specified input and receiver model. It supplies neither a method of preparing the inputs nor a complexity-class implication.
