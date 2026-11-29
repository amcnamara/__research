# Bounding the unpinned row mean by two intact partitions

Let a finite list of words have nonnegative integer weights $w_x$ and natural losses $H_x$. Write $A=\sum w_x$, $S=\sum w_xH_x$ and $L=\sum w_x2^{H_x}$. For every pair of natural numbers $d,p$,

\[
                 L^d\le2^p A^d\quad\Longrightarrow\quad d S\le p A .
\]

For $A,d>0$ this bounds the actual normalized mean by $p/d$. Scaling all rational weights to integers changes neither condition. Zero weights and the empty list also satisfy the homogeneous implication.

For integer $h,x\ge0$ one has $(x+1)2^h\le 2^x+h2^h$. When $x<h$ this follows from $x+1\le h$. Otherwise apply $1+(x-h)\le 2^{x-h}$. Take $d$ independent replicas and apply the line at $h=p$ to their total loss. Their unnormalized exponential moment is $L^d$ and their mean total loss is $dS/A$. Summing the line and substituting the assumed inequality gives the conclusion. The integer proof clears the factor $A$ before cancellation and handles $A=0$ separately.

At homogeneous wrong/right weights $a,b$, multiplying by $2^{H_x}$ replaces $a$ by $2a$ and preserves the denominator $b$ across every word. Thus the moment uses two evaluations of the same finite loss polynomial on the same named bits. This reasoning requires no differentiability or choice of a thermal phase. Lean 4.19.0 revision `6caaee842e94` verifies `RobustLift.Dyadic.mean_of_ratio` at trust zero with axioms `[propext, Quot.sound]`. The independent integer test checked 7,257 valid rational secants, including 141 equalities. [Integer proof](../lean/DyadicThermalMean.lean) · [Reproduction](../experiments/check_lean_dyadic_thermal_mean.py)
