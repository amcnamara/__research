# The shared state behind an accurate equality test

December 15, 2026. One-way part of `comparing-two-satisfying-inputs-over-a-bounded-quantum-channel`, families 947 and 885.

Use the [finite comparison](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#protocol-and-finite-score) on $N$ names with a single forward message of dimension $m\ge2$. Write $`D=m^2`$ and assume $N\ge D$. Entanglement can be mixed and of any finite dimension. Keep the earlier conventions for matched acceptance $s$, independent acceptance $b$ and success $p$. The optimal success is $`p_*`$. Define
```math
 d=Db,\qquad \delta=1-s,\qquad \Delta=d+1-2s,\qquad
 \mathcal L=D(1-s)+d-1=(D-2)\delta+\Delta
          =\frac{2D(N-1)}{N}(p_*-p).
```

**Claim.** There are local channels on the initial shared state, using **no communication**, whose output on two systems of dimension $m$ has squared overlap with a maximally entangled pair at least $1-28\mathcal L$. Use the expectation of the Bell projector for this overlap. At the optimum the output is exactly the Bell state, so local isometric extensions of these channels split it off as a tensor factor. This certifies a resource of the protocol. It gives neither a classification of all encoders nor an efficient synthesis of the channels. The scaling in $\mathcal L$ is necessary up to a constant.

[Koenig, Renner and Schaffner, Lemma 3 and Theorem 2](https://arxiv.org/pdf/0807.1338#page=9) give the channel description of singlet fraction used here. [Chitambar and Leditzky, Lemma 1 and Theorem 6](https://arxiv.org/pdf/2302.14798#page=7) compare communication and teleportation using dense coding. [Nayak and Yuen, v2, Theorem 1.1 and the discussion in Section 1.2](https://arxiv.org/pdf/2012.01672v2#page=5) motivate distinguishing the state from rigidity of encodings. The present test has a separate binary effect per name, possibly more names than squared dimension, and no requirement that the effects sum to the identity. We need to remove directions rarely used by the transmitted states but accepted by many effects. Searches included robust superdense coding, dense coding fidelity, self-testing of shared states and identification. No priority claim.

## Control the transmitted mean

Let $`\sigma_i`$ be the state on Alice's message $M$ and Bob's original share $B$ immediately after encoding the fixed name $i$. Push all Bob's operations into the effect $`0\le E_i\le I`$ for saying equal given his own name $i$. Write $`\rho_B`$ for his marginal, independent of the encoded name. Restrict to its support, use bars for uniform averages, and set
```math
 S=\bar\sigma,\qquad \tau=I_M/m\otimes\rho_B,\qquad
 \psi=\sum_j |j\rangle\otimes\sqrt{\tau}|j\rangle .
```
The last vector is a purification on a copy of the joint space and the joint space itself. Each $`\sigma_i\le m I_M\otimes\rho_B=D\tau`$. Indeed bound a quadratic form by $m$ times its block diagonal by Cauchy on the $m$ summands after applying $`\sqrt{\sigma_i}`$. Each diagonal block is bounded by the sum of the blocks, $`\rho_B`$.

Set
```math
 F_i=(\tau^{-1/2}\sigma_i\tau^{-1/2})^{\mathsf T},\quad
 F=\bar F\otimes I,\quad G=D I\otimes\bar E,\quad
 H=\mathbb E_i F_i\otimes E_i,
```
where $\bar F$ denotes the mean of the single-copy $`F_i`$. Then $0\le H\le F,G$ and the joint spectrum of $F,G$ with weights from $\psi$ gives random variables $f,g$. Write brackets for vector expectations. Contraction with the purification gives
```math
 \mathbb E f=1,\qquad \langle H\rangle=s,\qquad \mathbb E fg=d .
```
By the [order bound (6)](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#an-order-bound-and-a-sharper-scalar-test), $s\le\mathbb E\sqrt{fg}$, so $`\mathbb E(\sqrt{fg}-1)^2\le\Delta`$. We also need control of $f$ by itself.

Write
```math
 v=(F-I)(F+I)^{-1},\qquad T=I+v,\qquad
 a=\mathbb E\frac{(f-1)^2}{1+f},\qquad
 h=\mathrm{Re}\langle v\psi,(F-H)\psi\rangle .
```
Then $`T^2\le F`$ by $`4f\le(1+f)^2`$, and $2\langle vF\rangle=a$ since $\mathbb E f=1$. Cauchy for $F-H$ gives $`h^2\le\delta\langle vFv\rangle\le\delta a`$. Expand $THT$ and drop the nonnegative quadratic term for the lower bound. For the upper bound use $H\le G$ and commutation of $T$ and $G$. This yields
```math
 s+a-2h\le\langle THT\rangle\le d,\qquad
 \mathbb E(\sqrt f-1)^2\le a\le 2(d-s)+4\delta=2\Delta+2\delta .
 \qquad (1)
```
Here $2h\le a/2+2\delta$ suffices. This step uses that the matched acceptance is nearly the whole mass of $F$.

## Remove large eigenvalues of the average effect

On $M\otimes B$ let $P$ project onto the eigenvalues at most four of $D\bar E$. Define
```math
 E'_i=P E_i P,\qquad y=D\mathrm{Tr}(\tau\bar E')=\mathbb E g\,{\bf1}_{g\le4},
 \qquad p'=\mathrm{Tr}(S(I-P))=\mathbb E f\,{\bf1}_{g\gt4}.
```
For $`s'=\mathbb E_i\mathrm{Tr}(\sigma_i E'_i)`$,
```math
 1-s'\le p'+(\sqrt\delta+\sqrt{p'})^2\le2\delta+3p' .
```
Indeed split $`I-P E_i P`$ as $`I-P+P(I-E_i)P`$. Use the Hilbert–Schmidt triangle inequality on $`(I-E_i)^{1/2}P\sigma_i^{1/2}`$ with $P=I-(I-P)$, in the normalized direct sum over $i$.

For nonnegative $x,z$,
```math
 \begin{cases} z^2 & z\le2,\\[0pt]6x^2 & z\gt2\end{cases}
 \quad\le\quad
 (xz)^2+1-x^2+12(x-1)^2+3(xz-1)^2 .
 \qquad (2)
```
When $z\le2$ use
```math
 (1-x^2)(z^2-1)=(1+z)^2(x-1)^2-2(1+z)(x-1)(xz-1)
```
and bound the mixed term by $`(1+z)^2(x-1)^2/3+3(xz-1)^2`$. Otherwise $`7x^2-(xz)^2-1\le3(xz)^2/4-1\le3(xz-1)^2`$. Apply (2) to $x=\sqrt f,z=\sqrt g$, average and use (1) to get
```math
 y+6p'\le d+12a+3\Delta . \qquad (3)
```

## A channel using only Bob's original share

Fix $i$ and write $`E=E'_i`$. On $B$ put $`K=m\mathrm{Tr}_M E`$ and $`R=2(I+K)^{-1}`$. Suppress identity factors on $M$ and put $J=R E R$. Since $`m\mathrm{Tr}_M J=R K R\le I`$, the positive operator
```math
 J'=J+\frac{I_M}{m}\otimes\left(\frac{I_B}{m}-\mathrm{Tr}_M J\right)
```
has partial trace $`I_B/m`$. With $`\Phi_m`$ the normalized Bell projector this means $`J'=(\mathrm{id}\otimes\Lambda^*)(\Phi_m)`$ for a channel $\Lambda$ from $B$ to a fresh system of dimension $m$. Indeed the blocks of $mJ'$ are the images of the matrix units under a completely positive unital map by the Choi correspondence. Its adjoint is the desired channel.

The following identity needs no commutation between $E$ and $K$.
```math
 J-2E+K=(2I-R)(I-E)(2I-R)+(R-I)(2E+K)(R-I)\ \ge\ 0 .
```
It follows by expansion and $R(I+K)=2I$. Alice runs the actual encoder at this index and keeps $M$. Bob applies $\Lambda$ to $B$. Their overlap is at least $`2\mathrm{Tr}(\sigma_i E)-\mathrm{Tr}(\rho_B K)`$. Averaging this expression gives $2s'-y$. Take a fixed index doing at least that well. If present, shared public randomness can equally be stored in the initial state, or one can first fix a seed with at most average score deficit when it only selects local maps on a fixed state.

By (1) and (3) the loss is at most
```math
 4\delta+6p'+y-1\le26\delta+28\Delta\le28\mathcal L .
```
This proves the claim. For ordinary transmission of $D$ equiprobable names with decoding effects summing to $I$, we have $D\bar E=I$ and obtain overlap at least $2s-1$ directly.

## Size of the error and controls

Take $r=m-1$. A uniform entangled pair of local dimension $r$ can send $mr$ orthogonal states with a message of dimension $m$. Use the isometries on Alice's half
```math
 |j\rangle\longmapsto e^{2\pi\mathrm{i}kj/r}|j+t\bmod m\rangle,\qquad
 0\le j,k\lt r,\quad 0\le t\lt m .
```
Distinct shifts have disjoint matrix supports, and the phases at a fixed shift are orthogonal. Repeat each name equally often, taking $N$ a common multiple of $mr$ and $D$. Project onto the corresponding state. Then $s=1$, $b=1/(mr)$ and $\mathcal L=1/r$. Each product of local Kraus maps sends the initial vector to one of Schmidt rank at most $r$, whose squared Bell overlap after normalization is at most $r/m$ by Cauchy on its Schmidt coefficients. Embedding attains this bound. The least loss divided by $\mathcal L$ is $r/m$. Mixing with the perfect-resource code attaining $`p_*`$ on the same list, with a shared classical flag, preserves this ratio at arbitrarily small positive deficits. Linearity gives the upper bound on achievable overlap even when the extracting maps use the flag.

[The tests](../experiments/checking_the_last_name_and_the_shared_state.py) include these controls.

* In dimensions $3,4,6$ use every Bell label twice except one, adding that unused projector to every yes effect. The uncut estimate $2s-D\mathrm{Tr}(\tau\bar E)$ is zero although $\mathcal L=1/(D-1)$. Cutting gives overlap one. Giving that last label one actual occurrence in dimension six charges positive discarded mass $1/71$.
* For $m=2,3,5,7$ the particular channel above on the rectangular code attains $`G+(1-mG/r)/m^2`$ with $`G=(2r/(m+r))^2`$. This is strictly below $r/m$. An initial test assumed this channel optimized extraction. The corrected test checks its own value and the optimal embedding separately.
* Sixteen mixed priors with discarded encoder environments and varying effects exercise the inequalities, twelve with a nonempty removed eigenspace.

[ComparingTwoNames.extract](../lean/ComparingTwoNames.lean) verifies the vector inequality giving the channel bound. [PairedNameThreshold](../lean/PairedNameThreshold.lean) verifies the scalar clipping, concentration and final loss estimates. The operator construction and examples are written arguments supported by the [archive checks](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#checks).
