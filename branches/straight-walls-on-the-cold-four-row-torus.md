# The importance cost of a straight winding repair

On the connected proper frustrated four-row torus, drawing the exact trivial sector and adding one uniformly chosen straight wall gives a positive proposal on every target word. Its reverse importance moment grows as $`2^{(384+O(2^{-256}))w}`$ at the printed cold activity. Here $w$ is the circumference and there are $96w$ original clauses. Even an adaptive repair permitted $`w+(2^{-256}/4)w`$ arbitrary edits has exponentially growing cost at this fixed activity. The four signed Pfaffians give an exact polynomial-time sampler on the same instances. [Native construction and Pfaffian sampler](cold-clause-histograms-in-the-periodic-winding-sector.md)

## Both periods and the literal clause law

Use the NO printer with $E=8w$ nearest-neighbor edges. The preferred difference is one on the vertical wrap and zero on the other axis edges. Extend it to the neutral diagonals by flatness. For a periodic raw spin difference $d$, the defect $z$ is $d$ XOR this preference. Its period along every vertical primal column is one, and along every horizontal primal row it is zero. The defect is flat and its diagonals are uniquely determined. Write $`D=|z|`$ on axis edges. The literal loss of each lift is $E+D$, independently of all $6E$ free pad bits. Each defect has exactly two spin lifts. At $`t=2^{-256}`$, summing the cold weights over these common lifts gives $`P(z)=t^D/Z_1`$. The trivial defect law has both periods zero and normalizer $`Z_0`$. Each sector contains $`2^{4w-1}`$ axis words.

Let $`R_i`$, $`0\le i<4`$, contain the $w$ vertical primal edges from row $i$ to its successor. It is a straight horizontal cycle of the square dual. Toggle the determined diagonals together with these edges when keeping the triangulated record. Let $`n_i=|z\cap R_i|`$, $`V=\sum_i n_i`$, $H=D-V$, and $`n_*=\max_i n_i`$. Each of the four row maps is a bijection onto the target sector. The exact proposal and reverse moment are
```math
 Q(z)=\frac{t^{D+w}}{4Z_0}\sum_i t^{-2n_i},\qquad
 C_w=\sum_z\frac{P(z)^2}{Q(z)}
 =\frac{4Z_0}{t^w Z_1^2}\sum_z\frac{t^D}{\sum_i t^{-2n_i}}. \qquad (1)
```
An exact spin and pad completion gives this same moment on complete old words, since the conditional atom weights cancel. Any other completion has moment at least as large by Cauchy–Schwarz.

For an elementary lower bound at even $w$, take column spin mask 0 on the first half and mask 1 on the second half, with the wrap preference at row 3. The resulting defect has $`H=2,\ n_0=n_3=w/2,\ n_1=n_2=0`$. Every target word has $`D\ge w`$, and the empty trivial word has weight one. Consequently $`P(z)\ge 2^{1-4w}t^2`$ while $`Q(z)\le t^{w+2}`$. This one atom gives
```math
 C_w\ge 2^{2-8w}t^{2-w}=2^{248w-510}
```
at the printed activity. The normalization includes every allowed curl.

## The rate from a sixteen-state strip

For a column $`x\in\{0,1\}^4`$ put $`\nu_s(x)_i=x_i\oplus x_{i+1\bmod 4}\oplus s\,{\bf1}_{i=3}`$, where $s=0,1$ indexes the vertical primal period. Set
```math
 T_s(v,h)_{xy}=v^{|\nu_s(x)|}h^{|x\oplus y|},\qquad
 Z_s(v,h)=\tfrac12\mathop{\mathrm{tr}}\nolimits T_s(v,h)^w .
```
The trace closes all horizontal spin rows. Fixing one global spin accounts for the factor $1/2$. In (1), $`Z_s=Z_s(t,t)`$. Write $`\lambda_s(v,h)`$ for the largest eigenvalue. For $`0\lt h<1,\ v>0`$, this transfer is similar to a positive definite symmetric matrix, since the horizontal factor is a fourth tensor power of the positive definite binary matrix with diagonal 1 and off-diagonal $h$. Thus $`\lambda_s^w/2\le Z_s(v,h)\le8\lambda_s^w`$.

For $`0\lt t\le1/64`$ define
```math
 \Lambda(t)=\frac{\lambda_0(t,t)\lambda_1(t^{3/2},t)}
                  {t\,\lambda_1(t,t)^2}.
```
With $`L=\lfloor w/4\rfloor\ge1`$, the finite bounds are
```math
 \frac{t^{29}}{256(2L+1)^9}\Lambda(t)^w
 \ \le\ C_w\ \le\ 1024\Lambda(t)^w. \qquad (2)
```
In particular $`\lim w^{-1}\log_2 C_w=\log_2\Lambda(t)`$. A maximal diagonal entry and the row sums give $`1\le\lambda_0(t,t)\le(1+t)^4`$ and $`v\le\lambda_1(v,t)\le v(1+t)^4`$ for $`v\le1`$. At $`t=2^{-256}`$ the limit lies between $`384-8\log_2(1+t)`$ and $`384+8\log_2(1+t)`$.

To prove (2), the sum in (1) is between $`S_w/4`$ and $`S_w`$, where
```math
 S_w=\sum_z t^{D+2n_*}
     =\sum_z t^{H+3V/2}\,t^{2(n_*-V/4)}
     \le Z_1(t^{3/2},t).
```
The lower bound uses four independent cyclic spin words of length $L$. Sort their modified thermal weights $`t^{H+3V/2}`$ into classes indexed by $`(n_0-n_3,n_1-n_3,n_2-n_3)`$. Let $`A_d`$ be each class mass with both global spin choices. There are at most $(2L+1)^3$ classes, and their total is $`\mathop{\mathrm{tr}}\nolimits T_1(t^{3/2},t)^L`$. Hence
```math
 \sum_d A_d^4\ge (2L+1)^{-9}
                 \big(\mathop{\mathrm{tr}}\nolimits T_1(t^{3/2},t)^L\big)^4.
```
Take four words in the same class. Rotate the rows of successive words by zero, one, two and three positions and concatenate them. One rotation sends the column $x$ to $`(x_1,x_2,x_3,1-x_0)`$. It preserves horizontal distances and cyclically shifts the four vertical defects. The original four count vectors differ by constant vectors, so the four rotated vectors sum to an exactly balanced one. Append $`a=w-4L\le3`$ zero columns. At most five new horizontal joins of size at most four replace the old joins. The $a$ extra vertical defects land in one row. They cost $`t^{3a/2}`$ under the modified law and $`t^{3a/2}`$ in the imbalance factor. The spin-word concatenation is injective with prescribed cuts. Dividing by two for the global spin gives
```math
 S_w\ge\tfrac12 t^{20+3a}(2L+1)^{-9}
                 \lambda_1(t^{3/2},t)^{4L}.
```
The modified eigenvalue is at most one throughout the displayed range. Substituting the trace bounds in (1) proves (2).

## Adaptive and longer repairs

Every edit of length at most $w$ from the trivial to the target sector is one of the four straight cycles. The difference of the two records needs an odd number of changed vertical edges in every column. With exactly $w$ changes, no horizontal edge changes. The plaquette equations then make the changed row constant around the strip. A source-dependent choice of row therefore has pointwise output density at most $4Q$. Optimizing the choice using the complete source and formula has the same exponential moment rate as (2). Selecting from $T$ such candidates costs at most a further factor $T$ in density when each input has the trivial law.

There is a larger edit obstruction with a different exponent. Let $`0\lt t\le1/64`$. An arbitrary algorithm can read $T$ trivial-sector inputs with these exact marginals, correlate them, and use full formula information. Require the reported defect to differ from one input on at most $(1+t/4)w$ axis edges. For $`A=\{D>(1+t/2)w\}`$,
```math
 P(A)\ge1-16e^{-tw/4},\qquad Q_{\rm edit}(A)\le8T e^{-tw/8}.
 \qquad (3)
```
This gives full moment at least $`\max(0,1-16e^{-tw/4})^2e^{tw/8}/(8T)`$. At every fixed $t$ in this range the bound is exponential for polynomial $T$.

For the first inequality, the eight column states with one twisted vertical defect have two Hamming-distance-one neighbors each among these eight. Their principal matrix gives $`\lambda_1(t,t)\ge t(1+2t)`$. Apply exponential Markov to $`4^{-D}`$, using the transfer at $t/4$ and the trace bounds. The probability of the low-loss event is at most
```math
 16\left[4^{t/2}(1+t/4)^4/(1+2t)\right]^w\le16e^{-tw/4}.
```
Here $`\log(1+2t)\ge2t-2t^2`$ and $`\log4/2<0.7`$, using natural logarithms. To bound the trivial input loss $`D_0`$, use $`s=2t\le1/32`$. Give the two uniform spin columns weight one and all others weight $2s^2$ in a positive test vector. A uniform row of $`T_0(s,s)`$ has weighted sum at most $`1+s^4+2s^2((1+s)^4-1)\le1+11s^3`$. A nonuniform row has at least two vertical defects and its weighted sum divided by $2s^2$ is at most $`(1+s)^4/2<1`$. The maximum of these ratios bounds $`\lambda_0(s,s)`$. Using $`Z_0(t,t)\ge1`$ gives
```math
 P_0(D_0\ge tw/4)\le 8[2^{-t/4}(1+88t^3)]^w\le8e^{-tw/8}.
```
If all input losses are below $tw/4$, the edit budget prevents $A$. The union bound proves (3). The concentration estimates become informative at widths of order $1/t$ and larger. The exact small-width moments above arise from rarer words.

The scale $tw$ suffices geometrically for total variation. Independently draw the target and one trivial input by exact transfer. Use the target if it lies within $(1+13t)w$ changes, and use any straight repair otherwise. At activity $2t$ the upper trace bound and the same twisted eigenvalue lower bound give
```math
 P(D\ge(1+12t)w)\le16[2^{-12t}(1+2t)^3]^w\le16e^{-2tw}.
```
The Hamming distance is at most $`D+D_0`$. The clipped coupling therefore has total variation error at most $`16e^{-2tw}+8e^{-tw/8}`$. It uses an independent exact target draw. The polynomial-moment edit threshold above the lower budget in (3) remains open.

## Exact controls

The integer transfer retains the last column, horizontal cost and four labeled vertical counts until closure. It then groups terms in (1) by sorted counts and sums exact rational weights. There are polynomially many count vectors at fixed strip height. At fixed rational activity the rational output has polynomial bit length, since there are polynomially many distinct denominators, each with polynomial bit length. Independent row-wise enumeration visits all $`2^{4w-1}`$ representatives. At $w=4$ a second check pushes every trivial input through its four maps atom by atom at $t=1/2$. At both widths four signed Pfaffian sector masses agree with the transfer at two rational activities. Literal clauses, the diagonal completions and both periods are checked separately.

| Circumference | Distinct defect words | Occupation classes | Exact rational enclosure at $`2^{-256}`$ |
| --- | ---: | ---: | --- |
| 4 | 32,768 | 134 | $`1.99999999\le C_4/2^{512}<2`$ |
| 6 | 8,388,608 | 638 | $`1.12499999\le C_6/2^{1027}<1.125`$ |

Run the checker with Python 3 and NetworkX. It also draws a complete printed four-row word with the exact Pfaffian sampler. The conclusions concern the native cold old-word measure on this specific NO family. [Exact moment evaluator](../experiments/straight_walls_on_the_cold_torus.py) · [Literal enumerations and winding controls](../experiments/check_straight_walls_on_the_cold_torus.py)

    python3 -B experiments/check_straight_walls_on_the_cold_torus.py
