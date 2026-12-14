# One origin measurement in the spherical projection model

The [spherical box table](spherical-share-projections.md) has three different realization guarantees. Every input, including NO, has an efficient normalized-trace realization when the origin projection is free. Every input also has an explicit polynomial-dimensional *anchored* realization in one chosen pure state. In contrast, approximating the same table by anchored projective measurements in any state with a known tracial lower bound yields a genuine classical assignment at the precision below. This isolates an orientation and state requirement in the model-synthesis problem.

## An unconditional realization without a fixed origin

Write $d$ for the table and let $`u_i`$ be real vectors with $`d_{ij}=\|u_i-u_j\|^2`$. The endpoints have distance one, and every label lies on their metric interval. Hence each $`u_i`$ is at Euclidean distance $1/2$ from $`(u_O+u_I)/2`$. The vectors $`a_i=2u_i-u_O-u_I`$ have unit norm and Gram matrix $`K_{ij}=1-2d_{ij}`$. They can be found from the table by Gram factorization. Take a set of pairwise anticommuting traceless Hermitian Pauli involutions $`\Gamma_j`$ with one for each vector coordinate. For example on $r$ qubits use $`Z^{\otimes(j-1)}\otimes X\otimes I^{\otimes(r-j)}`$ for $`1\le j\le r`$. Then $`S_i=\sum_j a_{ij}\Gamma_j`$ is a Hermitian involution and $`P_i=(1-S_i)/2`$ has half the full rank. In fact $`(P_i-P_j)^2=d_{ij}I`$. This realizes the unanchored table exactly in normalized trace on every input. These measurements have polynomial-size circuits at inverse-polynomial accuracy: plane rotations of the coefficient vector are conjugations by $`\exp(\theta\Gamma_j\Gamma_l/2)`$, each an ordinary Pauli rotation. A sequence of at most $r-1$ such rotations takes a coordinate generator to $`S_i`$. Rational Gram factorizations can use an $`LDL^\top`$ decomposition and positive square roots on its support, with all gate angles approximated to polynomial bit precision.

For any approximate unanchored normalized-trace realization write $`S_i=1-2P_i`$. Let $`\eta`$ bound its entry error and set
```math
          \beta=\tfrac14\max_i\|S_OS_i-S_iS_O\|_2^2 .
```
It has an anchored normalized-trace realization within $`3\eta+3\beta/2`$ of the target. Indeed put $`R_i=S_OS_i=H_i+\mathrm iJ_i`$ with commuting Hermitian real and imaginary parts (as operators). Then $`H_i^2+J_i^2=1`$, $`\tau J_i^2\le\beta`$, and $`\mathop{\mathrm{Re}}\nolimits\tau(R_i^*R_j)=\mathop{\mathrm{Re}}\nolimits\tau(S_iS_j)`$. Use rounded signs $`B_i=\mathop{\mathrm{sign}}\nolimits(H_i)`$, choosing $+1$ at zero. Their normalized trace-norm error to $`H_i`$ is $`\tau(1-|H_i|)\le\tau J_i^2`$. Set $`B_O=I`$ and override $`B_I=-I`$. For the latter the trace-norm distance to $`H_I`$ is $`1+\mathop{\mathrm{Re}}\nolimits\tau(R_I)\le2\eta`$. Since all these Hermitian parts and signs are contractions,
```math
 \left|\tau(B_iB_j)-\mathop{\mathrm{Re}}\nolimits\tau(R_i^*R_j)\right|
     \le 2\max(\beta,2\eta)+\beta .
```
The last term bounds $`|\tau J_iJ_j|`$ by Cauchy–Schwarz. Passing back from sign correlations to distances proves the bound. This is a statement of realization and rounding in arbitrary finite dimension. For explicitly supplied finite matrices it is an ordinary spectral calculation; it does not assume a spectral gap around zero or exact access to the sign on a succinct circuit description.

There is a simpler trace objective. In the free-origin tracial model let $`a=\tau P_O`$. Replacing $`P_O`$ by zero changes an entry to any other label by at most $a$, since $`0\le\tau(P_OP_i)\le a`$. Also $`\tau(1-P_I)\le a+\eta`$, by $`d_{OI}\ge1-\eta`$ for the proposed table. Setting $`P_I=I`$ changes its other entries by at most $`a+\eta`$. The resulting anchored model has maximum target error at most $`a+2\eta`$. Thus the free-origin model has an efficient feasible starting construction on every input, and lowering a **single normalized rank** far enough on every YES would permit sequential decoding. On every YES rank zero is attained by a polynomial-dimensional classical model. For gap NO the anchored obstruction implies $`a+2\eta\ge 2\gamma/A^2`$, with $A$ defined in the spherical theorem.

## Anchoring the operators without traciality

Return to $`u_O=0`$ and write $`e=u_I`$, so $`\|e\|=1`$ and $`\langle e,u_i\rangle=\|u_i\|^2`$. In this real vector space let $`P_i`$ be the orthogonal projection onto the line through $`u_i`$, assigning zero if $`u_i=0`$, and set $`P_I=I`$. Then $`P_i e=u_i`$ for every label. In the pure state $`|e\rangle\langle e|`$ the anchored squared projection distance is exactly $`\|(P_i-P_j)e\|^2=d_{ij}`$ on all inputs. Its dimension is at most the number of labels. Replacing this state by $`\sigma=(1-\alpha)|e\rangle\langle e|+\alpha I/D`$ gives the lower bound $`\sigma\succeq\alpha I/D`$ and maximum entry error at most $`\alpha`$ at the same dimension $D$. The latter follows because the squared difference of any two orthogonal projections is between zero and the identity (the two projections need not have orthogonal ranges).

## Extracting a word when the prepared state dominates trace

Conversely, suppose an anchored model's estimates are taken in an arbitrary density matrix $`\sigma`$ on dimension $D$ and their maximum entry error is $`\eta`$. Assume $`\sigma\succeq\alpha I/D`$ for a specified $`\alpha>0`$. For the uniform trace on the same matrices the spherical proof still gives an expected raw loss fraction at most
```math
      \frac{A^2}{2}\,5000^2\,\frac{\eta}{\alpha} .
```
Here the statement uses the *same* projectors for the share readout. No commutation between $`\sigma`$ and the projections is assumed. A quantum search application requires efficient preparation of uniform trace on the specified space and implementation of its measurements. This is immediate for the entire known qubit register. Polynomial-dimensional rational measurements can use the earlier deterministic conditional decoder.

To prove the assertion, one needs a dimension-independent stability estimate for a partition of projections. If $`F_1,\ldots,F_S`$ are projections and $`T=\sum_i F_i`$, then
```math
              \sum_{i\ne j}\tau(F_iF_j)\le (S+1)\|T-I\|_2^2 .
```
Let $`U:\bigoplus_i\mathop{\mathrm{ran}}\nolimits F_i\to\mathcal H`$ add its vector inputs and put $`G=U^*U`$. Then $`UU^*=T`$ and the diagonal blocks of $G$ are identities. Use unnormalized Frobenius norms on these two spaces for this argument. Let $K$ be the projection onto $`\ker G`$ and $E$ be pinching to the $S$ diagonal blocks. We have $E(G-(I-K))=E(K)$. For a positive $K$, $`K\preceq S E(K)`$ by Cauchy–Schwarz on the components of a vector after applying $`K^{1/2}`$. It follows that
```math
 \mathop{\mathrm{rank}}\nolimits K\le S\|E(K)\|_F^2
   \le S\|G-(I-K)\|_F^2\le S\|T-I\|_F^2.
```
The middle inequality is orthogonal projection in Frobenius norm, and the last follows by matching the nonzero spectra of $G$ and $T$. The excess $`\sum_i\mathop{\mathrm{rank}}\nolimits F_i-D`$ is at most $`\mathop{\mathrm{rank}}\nolimits K`$. Expanding $`\|T-I\|_F^2`$ and dividing by $D$ proves the estimate including the case of a negative excess.

With $O=0$, the distances and unary means give every real state Gram entry $`\mathop{\mathrm{Re}}\nolimits\mathop{\mathrm{Tr}}\nolimits(\sigma P_iP_j)`$ to error $`3\eta/2`$. For any participating context the target identities $`\sum_uF_u=I`$ and $`P=\sum_{u:u_P=1}F_u`$ have zero squared norm in this Gram matrix. Each uses coefficient sum of absolute values at most $S+1$. The norm of either residual in the proposed state is at most $`2(S+1)\sqrt\eta`$. By the density lower bound its normalized tracial norm is at most $`e_S=2(S+1)\sqrt{\eta/\alpha}`$. The partition estimate bounds the total of $`\|F_u F_v\|_2^2`$ over $`u\ne v`$ by $`(S+1)e_S^2`$. Thus
```math
                   \|(P-u_P)F_u\|_2\le (S+2)e_S .
```
Indeed replace $P$ by its marginal sum and apply Cauchy–Schwarz to its other atom terms. Since $`S\le64`$, the two initial context estimates in the spherical extraction proof now hold with $`s=5000\sqrt{\eta/\alpha}`$. All subsequent estimates use normalized trace on these operators. This proves the decoder. In particular a polynomial lower bound on $`\alpha`$ and sufficiently fine inverse-polynomial accuracy suffice. The pure-state model and its regularization show why a guarantee on $`\eta`$ alone would fail for arbitrary prepared states.

The [exact controls](../experiments/orienting_spherical_trace_models.py) checked the tracial partition estimate on 1,286 rational projection families, the polar orientation bound on 384 pairs of reflection products, and 1,024 pair estimates in regularized pure states. The partition families include positive rank excess and nonorthogonal projections.
