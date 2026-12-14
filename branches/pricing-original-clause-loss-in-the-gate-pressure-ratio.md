# Pricing the original clause loss in the physical gate-pressure ratio

For every nonempty proper signed source with $m$ clauses, write $v$ for its minimum number of failed clauses and $G$ for the number of compiled Boolean gates. On both original microscopic printers the centered gate sums satisfy the finite integer certificate
```math
 J(2a,b)^{1491}\ \le\space
   2^{1491(4G+2v)+6m+8v}\,J(a,b)^{1491}. \qquad (1)
```
Here $a,b$ are the wrong and right weights of a signed parity orbit at the registered temperature. The centered sum is over all physically occurring wire values with the reference fixed to zero. The exact numbered identity determines it before any estimate in this note. [Intact partition](the-exact-intact-partition-of-the-numbered-robust-lift.md)

Consequently, conditional only on the stated MGG bound for the physical comparison, the unpinned probability $P$ that a uniform signed parity row fails obeys
```math
 \frac{4G+2v}{s}\le P\le \frac{4G+2v}{s}
       +\frac{2m+8v/3}{497s}+\frac{s_C}{2^{125}s}.
```
The lower endpoint is the exact raw optimum divided by the row count. The integer finite-mean theorem gives the upper endpoint directly from (1). Since $`s\ge4240G`$ and $`G\ge2m+3v`$, the midpoint error is at most $`1/(497\cdot8480)+2^{-126}<2^{-22}`$. To see the gate lower bound, the all-zero old word fails only all-positive clauses, so their count is at least $v$. This is a calibration given $v$. Computing an adequate original loss or another pressure certificate on unrestricted inputs remains open. [Optimum and row sizes](positive-wire-contraction-for-the-unpinned-robust-row-mean.md) · [Finite transfer on both complete prints](bounding-the-unpinned-row-mean-by-two-intact-partitions.md)

## A bound that uses a partial old assignment

A set of $h$ fixed original bits may have the property that every completion fails at most $u$ clauses. Let $`\ell`$ be any lower bound on the original optimum, with $`0\le\ell\le v\le u`$. For each clause let $`g_c=2+`$ its number of positive literals. Let $`M_\ell`$ be the product of the $`\ell`$ largest $`g_c`$, with empty product one. Set $`t=1+2^{-480}`$. A more informative finite bound is
```math
 \left(\frac{J(2a,b)}{2^{4G+2u}J(a,b)}\right)^{249}
 \le 2^h M_\ell\,2^{6(u-\ell)}\, t^{1495m}. \qquad (2)
```
When $`u=\ell=v`$, choose one true literal of each satisfied clause of a minimizing word. Fix the corresponding old bits to those values. Every completion still satisfies the chosen clauses, so one can take $`h\le m-v`$. More generally the proof charges $2^n/N$ in place of $2^h$ when $N$ of the $2^n$ old assignments have loss at most $u$.

Write $z=a/b$, $E(z)=1+6z^4+z^8$, $B(z)=4z^2(1+z^4)$ and $q=B(z)/E(z)$. Both literal native tables obey
```math
     2^{-504}\lt q<2^{-502},\qquad 5\cdot 4^{249}q<1 .
```
These rational inequalities can be checked by cross multiplication of the two finite tables. The false and true gate factors in the intact sum are $`8b^{16}z^4B(z)`$ and $`8b^{16}z^4E(z)`$, respectively. Let $U$ count failures of the Boolean gates. For each complete centered valuation, doubling $a$ multiplies its weight by at most $`2^{4G}4^U t^G`$. Indeed $`E(2z)/E(z)\le1+352z^4`$ and $`B(2z)/(4B(z))\le1+16z^4`$, each at most $t$.

Fix an old valuation $x$. The compiler uses one private wire for each positive literal and one carry per clause. They are distinct across clauses. For a clause $c$, write $`a_c\in\{0,1\}`$ for its ordinary loss and $`U_c`$ for its gate failures. Its private sum is $`A_c(x;q)=\sum q^{U_c}`$. The minimum of $`U_c`$ is $`a_c`$, attained by ordinary gate propagation. The first $`g_c-1`$ failure indicators determine the private wires. Thus the number of minimal private words is one if $`a_c=0`$ and at most $`g_c`$ if $`a_c=1`$. There are at most 16 private words in all. These facts apply to each clause conditional on the same shared old $x$. They give
```math
 q^{a_c}\le A_c(x;q)\le q^{a_c}g_c^{a_c}(1+32q),\qquad
 \frac{A_c(x;4q)}{A_c(x;q)}\le4^{a_c}(1+32768q).
```
For the second inequality the minimum terms cancel after subtracting $`4^{a_c}A_c(x;q)`$. Divide by $`4^{a_c}q^{a_c}`$ and bound each remaining term by $4^5q$. Both parenthetic factors are at most $t$. [Literal gate and clause program](../lean/RobustProgram.lean)

Write $`V(x)=\sum a_c`$, $`W_x=\prod_c A_c(x;q)`$, and let $`\mu`$ give mass proportional to $`W_x`$. The summed gate bound becomes
```math
              J(2a,b)/J(a,b)\le 2^{4G} t^{G+m}\,\mathbb E_\mu 4^{V}.
```
The $h$ fixed sites give $`\sum W_x\ge2^{n-h}q^u`$. For any $x$, the product of $`g_c`$ over its failed clauses is at most $`M_\ell 5^{V(x)-\ell}`$. Thus
```math
 W_x4^{249V(x)}
 \le t^m M_\ell(q4^{249})^\ell(5q4^{249})^{V(x)-\ell}
 \le t^m M_\ell(q4^{249})^\ell .
```
Summing over the $2^n$ old words and using $`q4^{249}>2^{-6}`$ shows
```math
         \mathbb E_\mu 4^{249(V-u)}
         \le2^h M_\ell\,2^{6(u-\ell)}t^m .
```
For any nonnegative rational observable $Y$, $`(\mathbb E Y)^{249}\le\mathbb E Y^{249}`$. Apply it to $`Y=4^{V-u}`$. This proves (2), since $`249(G+m)+m\le1495m`$. One obtains the finite power inequality by summing $`(j+1)a^j b\le j a^{j+1}+b^{j+1}`$ at the mean $a$ and at each outcome $b$. Clearing all denominators yields a theorem for arbitrary integer weights including zeros. The arbitrary-exponent power inequality is kernel-checked at trust zero under Lean 4.19.0, with axioms `[propext, Quot.sound]`. [Finite integer power mean](../lean/FiniteIntegerPowerMean.lean)

To deduce (1), put $`u=\ell=v`$, $`h\le m-v`$, and $`M_v\le5^v`$. Cube (2) and use $`5^3\le2^7`$. For $`D=J(2a,b)/(2^{4G+2v}J(a,b))`$ this gives $`D^{747}\le2^{3m+4v}t^{4485m}`$. Raise to 497. The finite geometric inequality $`(1+1/N)^j\le N/(N-j)`$ for $`j\lt N`$ gives $`t^{4485\cdot497}\le2`$ at $`N=2^{480}`$. The exponent comparison $`497(3m+4v)+m\le249(6m+8v)`$ finishes (1) by cancellation of the positive 249th power. This proves the pressure certificate using finite sums and integer power comparisons. [Geometric bound](../lean/FiniteRootOverhead.lean)

## A polynomial test from the printed signs

Equation (2) gives an input-side interval even when only $`\ell,u,h`$ are available. Take $`d=747\cdot2^{20}`$ and
```math
 p=d(4G+2u)+(3h+7\ell+18(u-\ell))2^{20}+m .
```
Indeed $`5^3\le2^7`$ and $`t^{4485\cdot2^{20}}\le2`$ by the same finite geometric bound. Applying the full-mean result to this $p,d$ gives the upper end. The lower end is $`(4G+2\ell)/s`$. The midpoint and its exact half-width are rational. A returned half-width below $`2^{-22}`$ certifies both original native activities.

The implementation groups clauses with the same scope into their actual signed loss tables. It reuses the reductions that collect constant and smaller-scope terms. Sum the table minima for the global lower bound. For each possible single-site pin, sum the maximum of each table on its compatible settings, including the constant term. This bounds the loss on every completion of that pin. The whole cube is also tried. Choose the smallest resulting upper endpoint. The work is deterministic polynomial on every proper source, whether the interval meets the tolerance or remains wider. The numbered entry point recovers the old clauses from the received signed parity rows. [Subcube estimator](../experiments/subcube_loss_bounds_for_the_robust_row_mean.py) · [Existing scope-table reduction](../experiments/planar_old_scopes_for_the_robust_row_mean.py)

For a connected matched-scope test, take any proper residual $F$ of $`r\ge1`$ clauses on at most $3r$ old names. Introduce three fresh names $`s_0,y,z`$. Use $64r$ groups of eight clauses each. Assign one group to $`(s_0,y,x)`$ for every residual name $x$ and put the other groups on $`(s_0,y,z)`$. Keep all $r$ residual clauses, giving $m=513r$. The first signing puts eight copies of the all-negative clause in each group. Pinning $`s_0=0`$ then gives $h=1$, $`\ell=0`$, $u=r$. Its exact optimum is the optimum of $F$. The second signing uses every sign corner once per group. Its optimum is $`64r+\mathop{\mathrm{opt}}\nolimits(F)`$, so it exceeds $3m/32$ for every residual. On this signing $h=0$, $`\ell=64r`$, $u=65r$. Taking any satisfiable residual gives a genuine YES and far NO pair on the same scopes. The estimator uses the received signs and the cost tables and never solves $F$. The first signing preserves the arbitrary residual's exact optimum. This family itself has an easy promise gap.

For the same two old loss endpoints, the previous interval has half-width at least $`(r+(m+4\ell/3)/497)/s`$. The new one has half-width at most
```math
 \frac{r+(h+7\ell/3+6r)/498+m/(1494\cdot2^{20})}{s}
       +\frac{s_C}{2^{126}s}.
```
For every $r$ this is below $`2^{-22}`$ on both signings. On the first use $`s\ge8480m`$. On the second $`G\ge 2m+768r`$, so $`s\ge4240G`$. For all sufficiently large $r$ the previous interval on the same old endpoints is wider than $`2^{-22}`$ on both.

Here are the row counts used for the latter comparison. If $`P_+`$ is the number of positive literal appearances, $`G=2m+P_+`$. Every private negation name and every private carry occurs in three signal slots and occupies four hubs. The resulting excess beyond the $6G$ occurrence count is $`m+P_+`$ hubs. Besides the reference and the three common names, each residual name occurs in one eight-clause attachment and in the residual. At most $54r$ slots use those names. A wire in $j$ slots uses $`\lceil\sqrt j\rceil^2\le2j`$ hubs. The four common names add only $`O(\sqrt m)`$ excess hubs in total. Thus $`s\le4240G+624(m+P_++54r)+O(\sqrt m)`$. On the first signing $`P_+\le3r`$, giving $`s<9400m`$ eventually. The second has $`P_+\le 768r+3r`$, giving $`s<16500m`$ eventually. These bounds allow arbitrary repeated signs and shared names in the residual.

On a 128-clause residual the first print has 600,026,800 signed parity rows and the second has 1,078,732,816. The old-bracket radii were $`4.341\cdot10^{-7}`$ and $`2.619\cdot10^{-7}`$. The implemented subcube search returned radii below $`2.159\cdot10^{-7}`$ and $`1.538\cdot10^{-7}`$ respectively. These large row counts come from the literal gate and wire multiplicities. Two smaller full parity lists separately test recovery through the numbered entry point. The exact finite controls include 192 clause tilts, 8,640 power means and 22 direct gate-pressure intervals on both native weights, including optima one and two. [Independent checks](../experiments/check_subcube_loss_bounds_for_the_robust_row_mean.py)

With Python 3.12 or later, NetworkX and Lean 4.19.0 revision `6caaee842e94`, run `python3 -B experiments/check_subcube_loss_bounds_for_the_robust_row_mean.py --lean /path/to/lean`. The Lean declarations verify the finite power mean, literal private profiles, genuine gate evaluations and the two native odds. Equations (1) and (2) above give the mathematical composition of those ingredients. [Literal Lean tables](../lean/RobustOldThermalTables.lean)

Lean now constructs the pinned old subcube by choosing a true site from every satisfied original clause. It verifies the number of pins, the loss of every completion and the exact number of distinct bit words when the remaining names are listed once. The register-level test enumerated 1,982 such completions. The aggregate finite-moment lemma combines the private-tilt and old-moment inequalities, and the 1491st-power lemma removes the numerical slack. The latter is connected to the full numbered mean and the strict midpoint tolerance. The proof above supplies the two hypotheses on the factored logical weights and assignments. [Scored subcubes](../lean/RobustOldSubcube.lean) · [Finite moment composition and registered precision](../lean/OldLossMomentTransfer.lean)
