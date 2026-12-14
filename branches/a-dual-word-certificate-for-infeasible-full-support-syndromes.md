# A dual-word certificate for the NO side of certified full-support search

An unrestricted explicit matrix can encode an NP-hard full-support problem. Requiring every YES matrix to satisfy the fine two-fold multiplication guarantee changes the decision promise. The resulting promise has efficiently checkable certificates on **both** sides, over every fixed odd finite field. A SAT reduction with that guarantee would prove $`\mathrm{NP}=\mathrm{coNP}`$ even without the external premise $`\mathrm P=\mathrm{BQP}`$.

## An integer formula for every fiber

Let $B$ have $`r>0`$ independent rows over $`\mathbb F_q`$, $`q>2`$, and $m$ columns. Translate the forbidden letters to zero and call the translated target $b$. For a projective line $L$ in the dual coefficient space, choose a representative $u$, put $`w_L=|u^\top B|`$, and let $`a_L=q-1`$ if $`u\cdot b=0`$ and $`a_L=-1`$ otherwise. The number of full-support words with syndrome $b$ is
```math
 N_b=q^{-r}\left[(q-1)^m+
       \sum_L a_L(-1)^{w_L}(q-1)^{m-w_L}\right].
```
Indeed, invert the additive characters of the syndrome group. On each nonzero physical coordinate the sum of a nontrivial character over the allowed field letters equals $-1$, while a trivial character contributes $q-1$. In a prime-power field use a nontrivial additive character obtained by composing the field trace with a prime-field character. Summing that character on the $q-1$ nonzero multiples of $u$ gives exactly $`a_L`$. The translated target enters through the field pairing $`u\cdot b`$, including in extension fields.

**The certificate.** If $`N_b=0`$, some nonzero $u$ has $`a_L(-1)^{w_L}<0`$ and
```math
 (q-1)^{w_L}\le T(r,b),\qquad
 T(r,b)=
 \begin{cases}q^r-1,& b=0,\\2q^{r-1}-1,&b\ne0.\end{cases}
```
After dividing the identity by $(q-1)^m$, the absolute sum of the negative terms must be at least one. If $b=0$ the sum of the available absolute coefficients is $q^r-1$ and only odd weights can contribute negatively. For $`b\ne0`$ there are $`(q^{r-1}-1)/(q-1)`$ perpendicular lines and $`q^{r-1}`$ others. Their absolute coefficients sum to $`2q^{r-1}-1`$. This proves the claim, including equality. A single column attains the homogeneous threshold in rank one. The certificate is one row multiplier. Check the pairing, weight and integer power inequality directly. Inconsistent dependent equations have an ordinary linear inconsistency certificate.

## Consequence for reductions

Ragavan and Shutty's Theorem 7.4 bounds failure by $`Q+\epsilon`$, where $Q$ is the exact shortened-square sum given in the companion note. Each line contributes at least $`2q^r(q-1)/(q-1)^{w_L}`$ to $Q$. If $`Q<1`$ there can be no certificate above, for any translated target. This argument applies to every explicit matrix satisfying that numerical hypothesis, including those far from regular. It does not require an algorithm to evaluate $Q$. A full allowed word certifies YES. [Ragavan–Shutty, v3, Theorem 7.4](https://arxiv.org/pdf/2610.00502v3) · [Definitions and the regular constructor](regular-column-directions-in-the-quantum-full-support-kernel-test.md)

Suppose a deterministic polynomial reduction maps satisfying formulas to full-support instances with $`Q<1`$ and unsatisfiable ones to infeasible instances. The certificate for the latter is complete and cannot occur on the former. Hence $`\mathrm{UNSAT}\in\mathrm{NP}`$ and $`\mathrm{NP}=\mathrm{coNP}`$. The same inference works with a polynomial number of adaptive, promise-respecting **decision** calls whose whole computation decides SAT. Guess the transcript for an unsatisfiable input, supply the respective certificate for every answer and verify the computation. By induction on the verified transcript the first disputed answer would have to be certified on the wrong side of a promised query. A many-one version with polynomially many alternative matrices also permits concatenating the NO certificates if every matrix is infeasible on NO and some matrix meets the bound on YES. If only some inverse-polynomial lower bound on success is certified, the quantum decision implication uses amplification and verification of the complete word. The certificate conclusion only needs $`Q<1`$. The constant-success distance test meets both requirements.

The short-vector certificate can occur on feasible inputs outside the YES promise. For example, in a ternary rank-one instance with a single column, the sign test distinguishes the missing zero target from every attainable target. In larger systems, even the target-specific sign and length conditions can hold together on a feasible fiber. Conversely, three copies of each direction $(1,0),(0,1),(1,1)$ have all nonzero dual weights at least six over $`\mathbb F_3`$. They clear the linewise floor $`(q-1)^{w_L}>2(q-1)q^r`$ but their full quantum sum exceeds one. These controls delimit the certificate as a promise verifier. A reduction using actual behavior of a quantum algorithm beyond its numerical theorem, or allowing accepted outputs to have a different soundness test on NO, needs its own analysis.

The checker compares integer Fourier counts to direct convolution of the original allowed letters on 3,816 shifted syndromes, using 32,736 signed line contributions. It finds a certificate on each of 247 infeasible targets, including 54 over $`\mathbb F_9`$. It also finds 420 feasible targets with a formally acceptable short witness outside the promise. This result supplies a further requirement for the proposed SAT transfer. The existence of a qualifying reduction and the unrelativized conditional objective remain open. [Exact reproduction](../experiments/check_fourier_certificates_for_infeasible_syndromes.py)
