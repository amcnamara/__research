# Quantum conditional updates from zero on the complete incidence reduction

On the complete reduction with a central variable and a private port at each literal occurrence, both balanced raw conditionals have efficient coherent preparations. Even exact conditional reflections interspersed with arbitrary word-dependent phases have exponentially small probability of producing a passing word in polynomially many calls from zero on every YES. This applies to the two specified full-half reflections and also to explicit self-inverse implementations of their preparation isometries. A separate efficiently preparable passive state nearly satisfies both conditional projectors and has exponentially small overlap with the unique common target. All statements below refer to the fixed-strength physical raw law, with every selector, private gate and ternary spin summed. [Reduction, executable conditionals and classical escape bound](two-conditional-updates-on-the-full-spin-reduction.md)

## Uniform conditional leakage

In the notation of the reduction, $L,R$ are the designated halves of the doubled input, $m$ is the old clause count and a half word is low if its Hamming weight is at most $`k=\lfloor m/(32d)\rfloor`$. Let $U$ be the subspace spanned by raw words with both halves low, and write $`P_U`$ for its projector. Every word in this subspace fails the original decision test of the printed gap instance. For either side fixed to a particular low word $l$, the joint denominator for its conditional is at least $`b_-^M\lambda^{|l|}`$. Take the other raw half zero, all selectors passive and all private bits zero. Every gate is correct, all trailing clauses pass, and exactly the pins at the nonzero raw bits fail.

In the passive homogeneous chart, fixing $l$ and requiring the free half high costs at least $`|l|+k+1`$ violations. In the active homogeneous chart any completion of the low half costs at least $3m/32$, by the occurrence-port construction and its deterministic gauge. Dividing the minority and bridge comparisons by the preceding denominator yields
```math
 \sup_{l\ {\rm low}}\Pr(R\ {\rm high}\mid l)
 \ \le\ [4\rho^{D_0}(1+\zeta)]^N
       \left(\lambda^{k+1}+\lambda^{3m/32-k}\right)=:\xi_m .
```
The identical bound holds with the halves exchanged. Both exponents are linear in $m$ and $`N\le224m`$. At the common sufficiently strong fixed constants in the reduction one can require $`\xi_m\le e^{-cm}`$ for some fixed $`c>0`$, enlarging the body repetition if necessary. This comparison holds for *each* low exterior word, including rare ones. It permits arbitrary physical interactions between the two copies.

Let $`P_L`$ project onto the span of $`|l\rangle|v_l\rangle`$, where $`|v_l\rangle=\sum_r\sqrt{\pi(r\mid l)}|r\rangle`$, and define $`P_R`$ with the roles exchanged. The off-diagonal block of $`2P_L-I`$ from $U$ to $`U^\perp`$ has norm at most $`2\sqrt{\xi_m}`$. On each low $l$ its norm is precisely $`2\|v_{l,\mathrm{high}}\|\,\|v_{l,\mathrm{low}}\|`$, and distinct $`l`$'s give orthogonal blocks. The same estimate holds for the other reflection. It applies with arbitrary ancillary registers or coherent controls.

There are also concrete self-inverse block preparations with this leakage bound on their **entire** domain. On each fixed exterior take the reflection about
```math
       |s_l\rangle=(|0\rangle+|v_l\rangle)/\sqrt{2+2\langle 0|v_l\rangle}.
```
It exchanges the zero word and $`v_l`$. Its high part on low $l$ has norm at most $`\sqrt{\xi_m/2}`$, giving the bound by the same calculation. To implement this reflection, the positive square amplitudes of $`s_l`$ are proportional to the distribution $`\pi(r\mid l)`$ plus an extra mass $`1+2\sqrt{\pi(0\mid l)}`$ at zero. Every prefix probability is computable to relative accuracy by the half-conditional count, including the extra term when the prefix permits zero. Let the controlled-rotation preparation be $V$. The required unitary is $`V(2|0\rangle\langle0|-I)V^\dagger`$. A uniform error bound on the prepared vector bounds the resulting reflection error on every input. This selects a particular unitary completion of the preparation isometry.

Start in any state supported on $U$, for example the all-zero raw word. Between $T$ calls to these four ideal reflections allow any operations preserving $U$ with its ancillary registers. This includes arbitrary diagonal raw phases, reversible evaluation of all clauses into work registers, and a phase oracle for the original pass test. For coherent unitaries each permitted reflection increases the norm outside $U$ by at most $`2\sqrt{\xi_m}`$, by splitting its input into the two orthogonal components. The same bound after deferring measurements covers feedback controlled by ancillas and the averaged unpostselected experiment. Therefore the probability that the *raw register* passes at the end is at most
```math
                           4T^2\xi_m.
```
Postselection on a branch with probability $`s>0`$ costs at most a factor $1/s$ in this probability bound. An initial norm error $`e_0`$ and per-operation norm errors $`e_i`$ add at most $`e_0+\sum_i e_i`$ to the final amplitude bound. The ideal lower bound is about the stipulated moves from this region. Arbitrary transformations of the raw register, and alternative unitary completions outside the zero-input register, can have different effects.

## A common approximate state with the wrong observable

Let $`\mu`$ be the normalized raw marginal conditional on passive selector majority, and let $`g=|\sqrt\pi\rangle`$. At the same fixed constants, on **arbitrary** bounded-occurrence sources the passive law has exact expected-polynomial classical sampling and its square-root state can be prepared to inverse-polynomial precision. Relative counts under all raw prefixes give the coherent preparation. [Passive chart algorithm](preparing-the-passive-physical-source.md)

On the current reduction, $`\mu(U^\perp)\le e^{-c'm}`$ since a high half costs at least $k+1$ passive pin violations and the empty passive sector contributes at least $`b_-^M`$. On every YES, $`\pi(U)\le0.55^N`$ by the raw loss bound since even one low half forces at least $3m/32$ failures. Cauchy–Schwarz on $U$ and its complement shows that $`\langle\sqrt\mu|g\rangle\le\sqrt{\pi(U)}+\sqrt{\mu(U^\perp)}=e^{-\Omega(m)}`$. Its own probability of passing is also exponentially small.

The passive vector nearly belongs to both conditional subspaces. Write $`a(l)=\Pr(\text{active selector majority}\mid l)`$. Under a low fixed exterior, the upper bound for the entire active contribution in the first display gives $`a(l)\le e^{-c''m}`$. Hence $`\mathbb E_{\mu_L}a(l)\le e^{-\Omega(m)}`$, including the small mass of high $l$. The full free-half conditional dominates $`(1-a(l))\mu(\cdot\mid l)`$ pointwise, so their square-root affinity is at least $`\sqrt{1-a(l)}`$. In the orthonormal conditional basis the squared projected norm is the mean of the squared conditional affinities. Hence
```math
          \|(I-P_L)|\sqrt\mu\rangle\|^2
          \le \mathbb E_{\mu_L}a(l)=e^{-\Omega(m)} .
```
The same calculation holds for $`P_R`$. The approximate properties of the exact mathematical passive state and the inverse-polynomial circuit preparation error can be charged separately.

Strict positivity gives $`\mathop{\mathrm{ran}}\nolimits P_L\cap\mathop{\mathrm{ran}}\nolimits P_R=\mathop{\mathrm{span}}\nolimits\{g\}`$. Indeed a common vector divided coordinatewise by $`\sqrt{\pi(l,r)}`$ depends only on $l$ and only on $r$, which forces a constant on the whole Cartesian product. Subtracting the $g$-component of the passive vector and renormalizing yields an orthogonal unit vector with energy $`e^{-\Omega(m)}`$ under $`2I-P_L-P_R`$. Thus its positive spectral gap is exponentially small on every YES of this image. The normalized joint table $`\pi(l,r)/\sqrt{\pi_L(l)\pi_R(r)}`$ is the overlap matrix of the two orthonormal conditional bases. A singular pair of value $s$ supplies eigenvalues $`1\pm s`$ of the sum of projectors when $`0\lt s<1`$. Consequently the second singular value is at least $`1-e^{-\Omega(m)}`$, and the revisited-half Gibbs chain has its square as second eigenvalue. These claims concern the two specified conditional updates. They leave open a uniform generator producing passing raw words on all YES inputs.

The rational controls verify both directions of the physical conditional affinity comparison and all four full-domain reflections on a sixteen-dimensional model. They include nine low words, the exact orthogonalized passive energy, and eight phased update steps. Additional tests check 32,768 central and port loss comparisons. A clean archive at 56bd7db5 passed all 948 Python checkers and both C++ controls. [Checker](../experiments/two_block_raw_spin_search.py)
