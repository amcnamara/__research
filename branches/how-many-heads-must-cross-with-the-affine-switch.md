# How many heads must be refreshed with the affine switch?

On the original ordered quartet evidence, an exogenously chosen joint block must include slightly more than three quarters of the old heads before a single exact homogeneous switch update can pass with appreciable probability from the fair initializer. Below the critical fraction by a fixed amount, even polynomially many such blocks fail with exponentially high probability. This changes the update while retaining all original observations. A different one-shot rule selecting currently false heads has a threshold just above three eighths and requires knowledge of the current word. [One-site law and exact reference sampler](heat-bathing-the-decoded-word-after-summing-guard-helpers.md)

There are \(n=m/4\) heads, as many shared old bits, and one switch. In either isolated reference put \(\epsilon=r_b^4\le2^{-356}\), \(a=(1+\epsilon)/2,\ \theta=a^2\epsilon,\ u=(1+\theta)/2\). At a full old word with \(d\) errors in the heads the relative switch weights are \(\epsilon^{n/8},\theta^d\). Choose the switch, a block of \(h\) heads, and any selection of shared bits to resample jointly. If \(D\) errors lie outside that block, the switch-one odds after summing its interior are exactly
\[
                   L_h(D)=\epsilon^{-n/8}\theta^D u^h.                    \tag{1}
\]
Conditional on the new switch, the new interior head errors are independent with probability \(1/2\) at zero and \(\theta/(1+\theta)\) at one. All released shared variables are fair. This specifies the literal block heat bath.

## Fixed or exogenously chosen sets

For \(h/n\to\alpha\), the critical fraction is
\[
          \alpha_*=\frac{\frac18\log\epsilon-\frac12\log\theta}
                             {\log u-\frac12\log\theta},\qquad
                            3/4<\alpha_*<19/25.                            \tag{2}
\]
Indeed the initial outside count is \(\operatorname{Bin}(n-h,1/2)\). The log odds per head concentrate around
\(\ell(\alpha)=-\log(\epsilon)/8+(1-\alpha)\log(\theta)/2+\alpha\log u\).
Its slope is positive by strict arithmetic–geometric mean. At \(3/4\) its value is \(\log(a)/4+(3/4)\log u<0\). At \(19/25\), taking base-two logs gives a lower bound \(-.005\log_2\epsilon-.24-.76>0\). This proves (2).

If every switch block has at most \((\alpha_*-\delta)n\) heads for fixed \(\delta>0\), a switch-one draw has probability at most \(\exp[-c_\delta n]\) at a uniformly fair old word. Outside the exponentially small lower tail of \(D\), the log odds are at most a negative constant times \(n\); (1) bounds the acceptance there. This estimate is uniform over the allowed sizes. In the comparison process held at switch zero, each block refresh is fair, as are old-only heat baths of arbitrary sizes. Exogenously prescribed schedules therefore leave the uniform old law stationary. Couple through the first switch entrance. At every time the comparison's verified pass probability is \(p_n=\Pr[\operatorname{Bin}(n,1/2)<n/4]\). A union bound on entrances and passes proves the polynomial-horizon obstruction, also for a mixture of exogenous schedules.

For \(h/n\to\alpha>\alpha_*\), one block from the uniform initializer switches to one with probability \(1-e^{-\Omega(n)}\). When \(\alpha\ge3/4-o(1)\), the outside count exceeds \(n/5\) with exponentially small probability. The event of switching on and drawing at least \(n/20\) new errors has exponentially small probability by its binomial interior law. A verified pass thus occurs in this single update with probability \(1-e^{-\Omega(n)}\). At \(h=\alpha_* n+O(1)\), the switch probability tends to \(1/2\) and the joint probability of turning on and passing does also. For this boundary statement, center the binomial outside count at its mean. The log odds change by the fixed nonzero \(\log\theta\) per unit of displacement, while their mean is bounded. The central limit theorem puts asymptotically half the mass on either side of an \(n^{1/4}\) window around zero log odds. Outside that window the logistic probability tends to its corresponding endpoint uniformly.

## One state-informed choice from the fair word

For exactly \(h\) released heads, selecting as many current errors as possible gives \(D=(d-h)_+\), with \(d\sim\operatorname{Bin}(n,1/2)\). This is optimal for one conditional redraw among all sets of that size. Reducing \(D\) increases the switch probability and decreases the exterior error count, while the switched-on interior has no more errors in a shared-bit coupling. The critical fraction for this choice is
\[
          \alpha_{\rm sel}=\frac{\frac18\log\epsilon-\frac12\log\theta}
                                  {\log u-\log\theta},\qquad
                            3/8<\alpha_{\rm sel}<39/100 .
\]
For \(\alpha<1/2\) the typical log odds per head are \(-\log(\epsilon)/8+(1/2-\alpha)\log\theta+\alpha\log u\). This function is increasing and crosses zero as displayed. At \(3/8\) its value is \(\log(a)/4+(3/8)\log u<0\). At \(39/100\) it is at least \(-.015\log_2\epsilon-.22-.39>0\) in base two. At and above \(1/2\) the outside count is \(o(n)\) or zero with high probability and (1) favors turning on exponentially strongly.

Below \(\alpha_{\rm sel}\) by a constant, switching is exponentially rare. On a switch-zero draw success is also exponentially unlikely, since the typical final error fraction is \(1/2-\alpha/2>1/4\). Independent binomial concentration bounds both the initial count and the new interior. Above the critical fraction the outside count is typically at most \(n/8+o(n)\), and interior errors after switching are exponentially unlikely to fill the remaining margin. Thus one update passes with probability \(1-e^{-\Omega(n)}\). At \(h=\alpha_{\rm sel}n+O(1)\) the same centered-binomial argument gives turning on and passing with probability \(1/2+o(1)\).

This last result samples the ordinary conditional law on a set selected using the current state. It gives a one-step verifier probability. A stationary state-dependent kernel must account for its reverse selection probabilities. On the actual physical evidence, a separate bound covers every invariant schedule that edits at most \(7n/40\) heads on a crossing. [Physical flow bound](switch-crossings-under-the-physical-affine-evidence-law.md)

The checker enumerates 3,054 exact block-interior weights from the literal conditional. At the illustrative endpoint \(\epsilon=2^{-356}\), the two critical fractions are \(0.755617978\) and \(0.376750700\). On 1,024 heads the exogenous switch probabilities are approximately \(0.0006772\) at a rounded \(70\%\) and \(0.9991090\) at a rounded \(80\%\). [Block sampler and finite sums](../experiments/joint_head_and_switch_updates.py)

    python3 -B experiments/joint_head_and_switch_updates.py
