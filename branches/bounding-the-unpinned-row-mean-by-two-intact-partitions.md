# Bounding the unpinned row mean by two intact partitions

Let a finite list of words have nonnegative integer weights $`w_x`$ and natural losses $`H_x`$. Write $`A=\sum w_x`$, $`S=\sum w_xH_x`$ and $`L=\sum w_x2^{H_x}`$. For every pair of natural numbers $d,p$,

```math
                 L^d\le2^p A^d\quad\Longrightarrow\quad d S\le p A .
```

For $`A,d>0`$ this bounds the actual normalized mean by $p/d$. Scaling all rational weights to integers changes neither condition. Zero weights and the empty list also satisfy the homogeneous implication.

For integer $`h,x\ge0`$ one has $`(x+1)2^h\le 2^x+h2^h`$. When $`x\lt h`$ this follows from $`x+1\le h`$. Otherwise apply $`1+(x-h)\le 2^{x-h}`$. Take $d$ independent replicas and apply the line at $h=p$ to their total loss. Their unnormalized exponential moment is $L^d$ and their mean total loss is $dS/A$. Summing the line and substituting the assumed inequality gives the conclusion. The integer proof clears the factor $A$ before cancellation and handles $A=0$ separately.

At homogeneous wrong/right weights $a,b$, multiplying by $`2^{H_x}`$ replaces $a$ by $2a$ and preserves the denominator $b$ across every word. Thus the moment uses two evaluations of the same finite loss polynomial on the same named bits. This reasoning requires no differentiability or choice of a thermal phase. Lean 4.19.0 revision `6caaee842e94` verifies `RobustLift.Dyadic.mean_of_ratio` at trust zero with axioms `[propext, Quot.sound]`. The independent integer test checked 7,257 valid rational secants, including 141 equalities. [Integer proof](../lean/DyadicThermalMean.lean) · [Reproduction](../experiments/check_lean_dyadic_thermal_mean.py)

## The two native activities and the exact error allowance

Let $s$ be the number of parity rows and $`s_C`$ the number of clean rows. In the two numbered microscopic prints write $a,b$ for the wrong and right orbit weights at the registered temperature, so $z=a/b$. Let $J(a,b)$ be the sum of the Boolean gate products with their common reference fixed to zero, including all gate high-bit multiplicities. Suppose $`d>0`$ and
```math
               J(2a,b)^d\le 2^p J(a,b)^d .
```
For every nonempty original formula, every legal routing, and either printer, the actual unpinned probability that a uniformly chosen signed parity row fails satisfies
```math
               \Pr[\text{row fails}]\le\frac{p}{ds}
                         +\frac{s_C}{2^{125}s}.
```
The theorem uses the published MGG Poincaré inequality as an explicit premise for the full-to-intact comparison. All named physical sites, including both anchor values, are summed. The loss in this observable is the number of failed signed parity rows at the retained raw word. [Numbered mean theorem](../lean/RobustThermalSecant.lean) · [Intact gate sum](the-exact-intact-partition-of-the-numbered-robust-lift.md)

To obtain the error, put $`Q=2^{125}`$. Direct integer evaluation of each actual microscopic weight table gives $`2a(25Q)^2\le 17^2 b`$. We may therefore use $17/(25Q)$ as the upper square root at the doubled activity. For integers $`ju\le v`$ one has
```math
                 (v+u)^j(v-ju)\le v^{j+1}.
```
This follows by induction, multiplying by $v+u$ and using $`(v+u)(v-(j+1)u)\le v(v-ju)`$. Divide the $Q$ factors into 32 groups of $`2^{120}`$, take $v=25Q$, $u=17$, and apply the exact small certificate $`800^{32}<2\cdot783^{32}`$. It gives $`(1+17/(25Q))^Q\le2`$. Raising the doubled-activity partition comparison to the $`Q`$th power therefore costs at most $`2^{s_C}`$. The current-activity intact sum is at most the full sum. Its common kernel, reference factor and right-weight power cancel between the two intact pressures. The integer mean theorem then gives the displayed bound. [Rational envelope and both physical tables](../lean/FiniteRootOverhead.lean)

The same comparison has a sharp limit among reciprocal powers of two. Both printers satisfy $`b<2a(2^{126})^2`$. Every positive rational upper root $u/v$ of $2a/b$ therefore satisfies $`2^{126}u>v`$. The first two binomial terms already give $`(1+u/v)^{2^{126}}>2`$. Thus this envelope alone cannot supply an error allowance of $`2^{-126}`$ per clean row. A smaller price on the actual distribution could still follow from a sharper treatment of feasible syndromes. [Kernel-checked failure at the next precision](../lean/FiniteRootOverhead.lean)

The independent checker tested 5,984 geometric inequalities and every one of 96 named raw words across two small complete quartet lists at both native activities. It also constructed certificates on three robust inputs. The single all-negative clause, single all-positive clause and complete eight-corner formula have 10,976, 29,936 and 144,304 parity rows, with attained minima 8, 20 and 114. On each print the complete centered crossing histogram yields $`p=512H_{\min}+1`$ and $d=512$. Combining the new upper with the attained ground-loss lower gives intervals of width below $`2^{-22}`$ in all six cases. The largest width is $`1.780\cdot10^{-7}`$. These are finite certificates. The availability of sufficiently narrow gate-pressure bounds on unrestricted old inputs is a separate computational question. [Fixture computations](../experiments/check_lean_dyadic_thermal_mean.py)

Run `python3 -B experiments/check_lean_dyadic_thermal_mean.py --lean /path/to/lean` with Python 3.12 or later and pinned Lean 4.19.0. The checker rebuilds the numbered source and both native private sums at trust zero before auditing `raw_mean_of_clean_ratio` and `numbered_mean_of_gate_ratio`.
