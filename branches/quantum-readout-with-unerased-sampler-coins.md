# Quantum witness readout while retaining all sampler coins

The [parity readout](one-parity-bit-for-coherent-witness-search.md) specifies a classical sampler. A reversible evaluation generally retains the coins and prepares a different state. There is nevertheless an efficient quantum word decoder if changing the public control can be absorbed by an unknown common binary translation of those coins. The algorithm neither finds inverses of the sampler nor prepares its ideal positive square roots.

Let $s\in\mathbb F_2^N$ be a control and $u\in\mathbb F_2^m$ be all private coins, independently fair. The printed classical circuit returns a nuisance label $Y(s,u)$ and a bit $R(s,u)$. Suppose there is a native good word $w$ and a hidden linear map $A:\mathbb F_2^N\to\mathbb F_2^m$ such that except on fraction $\zeta$ of all $(s,u)$,
$$
            (Y(s,u),R(s,u))=(Y_0(u+A s),R_0(u+A s)+w\cdot s)
$$
for some base functions $Y_0,R_0$. The base functions may be part of the comparison promise only. Set
$$
 q_* = \max_v \Pr_u[Y_0(u)=Y_0(u+v),\;R_0(u)\ne R_0(u+v)],\qquad \delta=1-q_*.
$$
If $R_0$ is a definite function of the base label, $q_*=0$. More generally if it can be predicted from $Y_0$ with error $b$ by any function, $q_*\le2b$. The decoder needs none of these functions, the map $A$, the number of preimages of a label, or its orientation.

## Eliminate the unknown translation

Prepare uniform $s,u$, compute $Y,R$ reversibly with temporary work cleaned, then Hadamard-transform $s,u,R$ and measure them, obtaining $x,\ell,c$. On the exact model the amplitude at a fixed nuisance label is proportional to
$$
 \sum_{s,t:Y_0(t)=y}(-1)^{x\cdot s+\ell\cdot(t+As)+c(R_0(t)+w\cdot s)} .
$$
The sum over $s$ enforces $x=A^T\ell+cw$ in **every** outcome. Draw $T$ independent rows $(x,\ell,c)$ and seek a subset whose $\ell$'s sum to zero and whose $c$'s sum to one, by binary elimination. The sum of its $x$'s is $w$. Failure to find that subset means some $v$ satisfies $v\cdot\ell=c$ on every row, by binary duality. For a single actual row,
$$
  \mathbb E(-1)^{v\cdot\ell+c}
   =\Pr_{s,u}[Y(s,u)=Y(s,u+v),\;R(s,u)\ne R(s,u+v)]\le q_*+2\zeta .
$$
This is the Fourier translation identity on the seed and check-bit registers. Two points outside the exceptional set satisfy precisely the base collision test. The identity applies to many-to-one outputs. [Simon's Fourier sampling](https://doi.org/10.1137/S0097539796298637) · [Project collision identities](source-period-density.md)

The actual and ideal premeasurement vectors have squared Euclidean distance at most $2\zeta$: their inner product is the fraction of common printed outputs at the same $(s,u)$. Since the ideal state has no mass on rows violating $x=A^T\ell+cw$, an actual row violates it with probability at most $2\zeta$. Conditional on a row satisfying this equation, its probability of satisfying $v\cdot\ell=c$ is at most $(1-\delta/2+\zeta)/(1-2\zeta)$. For $\zeta\le\delta/12$ this is at most $1-\delta/4$. Independence persists on conditioning every row to be valid. Consequently one run returns the particular $w$ with probability at least
$$
 (1-2\zeta)^T\left[1-2^m(1-\delta/4)^T\right].
$$
Choose $T=\lceil4(m\ln2+\ln4)/\delta\rceil$. For inverse-polynomial $\delta$ and $T\zeta=O(\log n)$ this is inverse polynomial in input length $n$. Verify the candidate on the printed native instance. Uniform polynomial caps and the hypothesis on every YES, possibly on an inverse-polynomial fraction of public constructor seeds, would give SAT in BQP and hence P=NP under P=BQP. The missing ingredient is a native sampler attaining this alignment on that image.

## A sufficient condition on actual pin-probe programs

In the parity construction one pin pair is close and the other far at each isolated bit. Suppose each close pair has implementations on equal-length coins for which $C_1(t)=C_0(t+h_i)$ except on fraction $e_i$, with an unknown $h_i$. The far pair needs only the distance guarantee. Write the private seed as $(r_i,\xi_i,\eta_i)_i$ for the selector and two sampler seeds. At a zero bit of $w$, change $\eta_i$ by $s_i h_i$, keeping the selector and first seed fixed. At a one bit, change $r_i$ by $s_i$ and $\xi_i$ by $s_i h_i$, keeping the second seed fixed. These operations give one common linear map $A$. With $Y_0,R_0$ the circuit at zero public control, the seed-alignment discrepancy is at most $\sum_i e_i$. The base $R_0$ is predictable from the base labels with error at most $Na/2$ by decoding each far pair in the information-theoretic sense. Thus $\delta\ge1-Na$. No algorithm recognizing the correct far pair is assumed.

There is also a per-bit variant allowing the alignment errors to accumulate across many positions. For either pin pair, compute $C_b(t)$ on a fair control and seed and Fourier-measure the control and seed, obtaining $(d,\ell)$. For a candidate shift $h$,
$$
      \Pr[d=h\cdot\ell]=(1+\Pr_t[C_0(t)=C_1(t+h)])/2 .
$$
For a far pair every shift has agreement at most $a$, by the coupling characterization of total variation. Therefore $T_i$ rows admit any consistent shift with probability at most $2^{m_i}[(1+a)/2]^{T_i}$. For a close aligned pair the correct shift survives with probability at least $(1-e_i/2)^{T_i}$. Select independent batches and solve their linear systems. If $a\le1/4$ and $e_i(m_i+\log n)=O(\log n)$, a polynomial number of batches with $T_i=C(m_i+\log n)$ suffices to make the error per pin less than $1/(4N)$. Indeed first bound the required number of batches by $(1-e_i/2)^{-T_i}$ times $O(\log N)$; for this argument require a fixed separation $e_i\le1/4$, so that the ratio of a far batch's survival bound to close-shift survival decays exponentially with $T_i$ after paying $2^{m_i}$. Choose the constant $C$ accordingly. With an isolating hash, union bounding gives the full verified native word. The many-to-one close circuit can have superpolynomially large image and need not have any other period.

For bounded-degree Boolean coordinate functions, sufficiently small misalignment already gives a deterministic method for the *global* sampler at a supplied good public seed. If $Y,R$ have fixed degree at most $d\ge1$ then any nonzero translation derivative has mass at least $2^{-(d-1)}$. Every shift $(e_i,Ae_i,w_i)$ preserves $F(s,u,t)=(Y(s,u),R(s,u)+t)$ except on fraction at most $2\zeta$. When $2\zeta<2^{-(d-1)}$ these are exact periods. The space of all periods is computable from degree-$d$ Boolean coefficients by successive linear elimination. If $q_*+2\zeta<1$, no period with zero control displacement and unit last displacement exists, by the base collision bound. Thus for each $e_i$ any period with that first displacement has the same last bit $w_i$. This yields a deterministic decoder given the seed, or a verified randomized decoder over public seeds. [Boolean period-space elimination](shared-quantum-phases.md)

## Scope of the physical preparation requirement

Identical output laws need not admit a good seed translation. Take $C_0(u)=u$ and $C_1(u)=Lu$ for a binary linear automorphism with $I+L$ invertible, for example direct sums of a two-dimensional order-three block. Their laws are identical. Each translated comparison agrees on precisely one seed. These particular programs can be explicitly reindexed by a general linear map, so the obstruction is specific to translations.

Even a perfect parity chart can be hard to read from forward evaluation alone in the oracle model. For $N=1$ take two independent pairs of injections on $K$ seeds, with uniform random relabelings, one pair having equal images and the other disjoint images. The hidden bit determines which is which. The ideal shared-parity sample reads that bit on flag one with probability $1/2$. A bounded-error quantum distinguisher with forward oracle access to the four injections requires $\Omega(K^{1/3})$ queries. Insert the hybrid where both pairs are disjoint. An advantage between the two promised endpoint ensembles implies constant advantage on one hybrid edge. The other independent pair can be simulated without queries to the challenged pair. Random independent domain permutations and a shared range permutation turn any equal-image or disjoint-image input into its uniform ensemble, so average distinguishing advantage gives a bounded-error set-equality algorithm after calibration and constant repetition. This contradicts the set-equality query lower bound below that scale. The claim concerns black-box access, and it leaves white-box analysis of native sampler circuits available. [Zhandry on set equality](https://arxiv.org/abs/1312.1027) · [Finite unerased-coin controls](../experiments/quantum_readout_with_unerased_sampler_coins.py)
