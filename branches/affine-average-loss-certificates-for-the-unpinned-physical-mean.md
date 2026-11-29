# Pricing the physical row mean by average loss on original words

Let $\nu$ be any law on the $n$ used original bits of a proper signed formula with $m>0$ clauses. Write $\mu=\mathbb E_\nu V$ for its expected original loss, $h=n-H_2(\nu)$ for its entropy deficit in bits, and $\ell$ for any certified lower bound on the minimum loss. On each of the two registered robust printers,
\[
 \left(\frac{J(2a,b)}{2^{4G+2\mu}J(a,b)}\right)^{249}
 \le 2^h M_\ell\,2^{6(\mu-\ell)}(1+2^{-480})^{1495m}.                 \tag{1}
\]
Here $G$ counts Boolean gates, and $M_\ell$ is the product of the $\ell$ largest clause gate counts. In particular, a uniform distribution on a nonempty affine space uses its binary codimension as $h$. It can leave some original words of much higher loss in its support. [Centered gate sums and clause bounds](pricing-original-clause-loss-in-the-gate-pressure-ratio.md)

The sole change to the normalization proof is a lower bound on the weight at the original activity. Its factored old-word weight $W_x$ is at least $q^{V(x)}$ for the native wrong-to-right Boolean gate odds $q$. By concavity of the logarithm on the positive support of $\nu$,
\[
 \log_2\sum_x W_x\ \ge\
 \sum_{\nu(x)>0}\nu(x)\log_2\frac{q^{V(x)}}{\nu(x)}
 =H_2(\nu)+\mu\log_2q .
\]
The old weighted $249$th moment numerator still has the same upper bound $2^n(1+2^{-480})^m M_\ell(q4^{249})^\ell$. Dividing by the new normalization and by $4^{249\mu}$ gives (1), since $q4^{249}>2^{-6}$. All private-gate tilts and clean-syndrome comparisons retain their published hypotheses.

For the uniform affine law one can use only rational arithmetic. A signed ternary false corner has affine probability zero or $2^{-j}$ with $0\le j\le3$, so $8\mu$ is integral. For $0<q\le1/2$ and integers $x,j\ge0$, one has $q^x/q^j\ge 1+j-x$. For $x\le j$ use $2^{j-x}\ge1+j-x$, and for $x>j$ the right side is nonpositive. Apply this inequality to the total loss of eight independent uniform affine words with $j=8\mu$. The mean of that total is $j$. Independence gives $(\mathbb E q^V)^8\ge q^{8\mu}$, exactly the required denominator bound after taking an eighth power.

Let $s$ be the number of physical parity rows and $s_C=s-16G$. With the established MGG Poincaré hypothesis of the numbered physical comparison, the actual failure probability lies in an interval with lower endpoint $(4G+2\ell)/s$ and radius
\[
 sR=\frac{252}{249}(\mu-\ell)+\frac{h}{498}
       +\frac{7\ell}{1494}+\frac{m}{1494\,2^{20}}+\frac{s_C}{2^{126}}.     \tag{2}
\]
This follows by cubing (1), using $5^3\le2^7$ and $(1+2^{-480})^{4485\cdot2^{20}}\le2$, and applying the integer physical transfer. Multiply the usual exponent denominator $747\cdot2^{20}$ by eight for an affine law. General real parameters follow by upper rational approximation and continuity of the inequality. Formula (2) prices the supplied reference and the lower certificate. [Finite physical transfer](bounding-the-unpinned-row-mean-by-two-intact-partitions.md)

## A polynomial certificate and an original word

Binary elimination evaluates any prescribed consistent affine restriction on original site names. The constructor expands eight times the original signed loss in parity characters of the free bits. The constant coefficient gives $8\mu$. Assign the parameter bits in order. Each character enters the conditional mean when its last free bit receives a value. Choose the sign with the smaller sum of the newly determined terms. Scoring all clauses on the returned original word gives an integer at most $\lfloor\mu\rfloor$. All counts, weights and radii have polynomial bit length.

The automatic procedure finds the most frequent original site, tries both pin values, and retains a maximal consistent subsystem of nearby ternary packet equations. A packet is nearby if it contains the chosen site or two of its sites co-occur in a clause with that site. A scope carrying both parity signs is skipped. The calculation charges every original row, including copies and skipped equations. It also tries the unrestricted original cube. The lower bound $\ell$ is the constant found by grouping signed scope tables and collecting their lower-arity terms. This is a polynomial test on all inputs. The complete numbered entry point first recovers the old signed rows. [Estimator and constructor](../experiments/affine_average_loss_for_the_robust_row_mean.py) · [Earlier native affine rounding](native-loss-after-extracting-ternary-xor-packets.md)

## A separation from every coordinate cube at the same lower bound

Take $k$ disjoint triples $(a_i,b_i,c_i)$. On each print four ordinary clauses enforcing even parity, and a connector $(\neg z,\neg a_i,\neg b_i)$ with a new common bit $z$. On four other sites $t_0,\ldots,t_3$ use $d$ copies of each quartet for $z\oplus t_i\oplus t_{i+1}=s_i$, with cyclic subscripts and $\bigoplus_i s_i=1$. At least one equation fails for every word. At fixed $z$ any three determine the fourth discrepancy. Add $B$ complete eight-corner groups on $(z,e,f)$ using fresh $e,f$ when $B>0$. Each such group always costs one. Include any proper residual formula $F$ of $r$ clauses on otherwise fresh names, adding one connector $(\neg z,\neg t_0,\neg x)$ for each used residual site $x$. The printed incidence is connected.

The most frequent site is $z$ in the regimes below. Its incident pairs select exactly the $k$ disjoint quartets and the four cycle equations after the constant packet is skipped. Residual packet scopes share at most one of their sites with any $z$ row. At $z=0$ all connectors are true. The affine rank is $k+4$. The cycle costs exactly $d$ on every affine word and every residual bit remains independent and fair. Thus $\mu=B+d+r/8$ for every signing and topology of $F$, and $B\le\ell\le B+r/8$. The exact optimum of the whole formula is $B+d+\operatorname{opt}(F)$, attained by combining a residual minimizer with the same sector. This preserves arbitrary residual optimization.

Any coordinate cube with $h'$ fixed sites leaves at least $(k-\lfloor h'/3\rfloor)_+$ of the disjoint triples with a fair parity. For its true average, as well as for its maximum loss,
\[
  \mu'-\ell+\frac{h'}{498}\ \ge\ d-r/8+\frac{3k}{498}.
\]
Each unfixed triple contributes at least one half in mean and only three pins can remove it. There are at least $B$ five-gate clauses, so even using the actual $M_\ell$ charges at least $B\log_2(5)/498$ in the radius times $s$. The weaker rational charge $23B/(10\cdot498)$ suffices since $5^{10}>2^{23}$. Thus this comparison allows arbitrary numbers and locations of coordinate pins, exact average or worst-case scoring, and the unrounded $M_\ell$.

Take $r=k/256$ along common multiples. Use $(B,d)=(0,k/64)$ or $(3k,k/10)$. In the second family every word fails more than $3m/32$ clauses, since $m\le5k+16d+8B+4r$. The row counts satisfy
\[
 s_0\le s\le s_0+159680r+O(\sqrt k),\qquad
 s_0=79072k+262400d+131200B .
\]
In the literal lift, $s=4240G+624\sum_j(\lceil\sqrt{u_j}\rceil^2-u_j)$ where $u_j$ are positive wire occurrence counts. For each disjoint triple and connector, there are 16 gates, 11 private wires of excess one, and three original wires with excesses $2,2,3$. Each four-edge cycle copy contributes 56 gates and 40 private excesses. Each complete group contributes 28 gates and 20 private excesses. The reference, center, cycle and constant-packet original wires together have only $O(\sqrt k)$ excess. Each of the at most $4r$ additional clauses has at most five gates, and the hub count per remaining wire is at most twice its occurrences. This costs at most $39920$ additional rows per clause. These constants are uniform over all residual topologies and literal orders.

Dividing by $k$, the affine values $sR/k$ are respectively below $0.01832$ and $0.11777$ for all large $k$. The allowable values $2^{-22}s/k$ lie between $0.01982$ and $0.01999$, or between $0.11894$ and $0.11911$. The lower bounds for all coordinate cubes exceed $0.02115$ and $0.11938$, respectively. Hence the affine certificate clears the registered tolerance and every coordinate certificate above misses it. If $F$ consists of disjoint positive clauses, the exact worst loss on the very same affine chart is $B+d+r$. Substitution of that maximum in (2) also misses the tolerance in both regimes. A stronger old-loss lower bound can change the comparison. For example, with the exact optimum supplied, the published minimizing-coordinate argument always calibrates the physical midpoint.

At $k=1280$ with disjoint residual clauses the computed intermediate and far cases have $107{,}007{,}856$ and $639{,}600{,}592$ parity rows, counted from the literal wire occurrences. Both returned old words were rescored, with 20 and 3,968 failures. The affine radii are $2.19160\cdot10^{-7}$ and $2.35687\cdot10^{-7}$ or less. Even dropping the excess-loss term, every coordinate-cube radius is at least $2.58960\cdot10^{-7}$ and $2.39908\cdot10^{-7}$ respectively on these inputs. Two small full numbered parity lists exercise the reconstruction itself. [Reproducer and exact finite controls](../experiments/check_affine_average_loss_for_the_robust_row_mean.py)

The finite normalization holds for arbitrary finite rational probability weights and arbitrary positive denominators of the mean. Lean clears the native odds $a/b$ at a common integer loss cap, proves the supporting line, multiplies the cold weights of independent replicas, and sums the first moment exactly. The trust-zero build of `RobustLift.Dyadic.cold_mean_normalization` uses only `propext` and `Quot.sound` on Lean 4.19.0 revision `6caaee842e94`. Run `python3 -B experiments/check_affine_average_loss_for_the_robust_row_mean.py --lean /path/to/lean` with Python 3.12 or later and NetworkX. The checker compares 1,500 rational replica moments and 32 full centered gate ratios, including 16 with a fractional original mean. [Finite rational normalization](../lean/DyadicThermalMean.lean)
