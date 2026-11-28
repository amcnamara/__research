# Weighing two nearest orientations on the physical path

Let \(W(x)>0\) be the complete physical mass after fixing the \(q\) unpinned opposition-cycle orientations on a 24-copy path. Arbitrary parent observations can already be included. Suppose we know two complementary words \(h,\bar h\), and positive rationals \(r_i\le1\) such that whenever \(x\) is assigned to its nearer pole \(p\),
\[
                  W(x)\ \le\ W(p)\prod_{i:x_i\ne p_i}r_i^2.               \tag{1}
\]
Use Hamming distance and assign a tie to \(h\). The two poles can have different weights. The hypothesis permits interactions among defects that make a two-error state more likely than one of its one-error predecessors.

There is an exact full sampler of expected cost polynomial in the input size and \(D=\prod_i(1+r_i^2)\), and a deterministic relative count of cost polynomial in the input size, inverse tolerance and \(D_{1/2}=\prod_i(1+r_i)\). They need the original printed physical law, the two words, and the bounds in (1). They also work after arbitrary additional consistent cycle pins, with an explicit measurable cost for the restrictions. In particular the deterministic count supplies enclosures of both masses entering the physical first-bit odds. [Single-reference physical ratio coin and root-product tail](counting-and-sampling-from-a-certified-cycle-orientation.md) · [Exact native same-body stage choice](../experiments/affine_physical_xor_path.py)

## The disjoint charts

Let \(I\) be the set of newly fixed cycles. For each pole \(p\), overwrite those bits to get \(a_p\). This is a permitted word of minimal distance to \(p\). If its assigned pole is different, the entire chart is empty, since increasing the distance from \(p\) decreases the distance to its complement. Discard empty charts. Put
\[
  s_p=\prod_{i\in I:(a_p)_i\ne p_i} r_i^2,\quad
  D_F=\prod_{i\notin I}(1+r_i^2),\quad
  D_{F,1/2}=\prod_{i\notin I}(1+r_i),\quad
  k_p=\frac{s_p W(p)}{W(a_p)} .
\]
By (1) \(k_p\ge1\). With no pins both \(k_p\) are one. The scalar \(W(p)\) refers to the physical fixed-word stage and may be evaluated even when the new pins exclude \(p\).

Select a nonempty chart by an actual canonical fixed-word race with weights \(s_pD_FW(p)\). On the free bits independently flip \(i\) away from \(a_p\) with probability \(r_i^2/(1+r_i^2)\). Write \(A\) for this free error set and \(R_A=\prod_{i\in A}r_i\). Restart the entire proposal if the resulting word \(x\) is assigned to the other pole. Otherwise accept with probability
\[
                   \frac{W(x)}{4s_p R_A^2 W(p)}.                          \tag{2}
\]
The probability is at most \(1/4\) on its own domain by (1). At \(x=p\) it is \(1/4\). Otherwise compare the two fixed-word stages with weights \(W(x)\) and \(4s_pR_A^2W(p)\), then use the bounded odds factory. This prices both selector majorities and all parent and work variables. Canonical chart weights are never assumed equal. [Exact physical odds construction](counting-and-sampling-from-a-certified-cycle-orientation.md#exact-sampling-of-rare-orientations)

The accepted unnormalized mass of every permitted word is \(W(x)/4\) in the common proposal units, since precisely one chart retains it. The success probability is at least
\[
 \frac{\sum_p W(a_p)}{4D_F\sum_p s_p W(p)}
                 \ \ge\ \frac{1}{4D_F\max_p k_p}.
\]
The \(a_p\) for distinct nonempty charts are distinct. Complete the accepted word by the exact fixed-parity full sampler. This gives the full target even at rare phase weights and forced unfavorable bits.

## Relative counts under pins

Use \(\eta=\epsilon/4\). With constant-relative-width physical intervals on \(W(p)\) and \(W(a_p)\), obtain an upper bound \(\widehat k_p\) on \(k_p\) within \((5/4)^2\). Take one exactly when \(p=a_p\). Enumerate free-error subsets with
\[
                         R_A\ge\eta/(D_{F,1/2}\widehat k_p)
\]
by discarding a prefix of decisions as soon as its root product is too small. Retain words assigned to \(p\) and sum their fixed-word lower and upper endpoints at relative tolerance \(\eta\). At most \(D_{F,1/2}^2\widehat k_p/\eta\) error sets qualify. The omitted in-domain weight is at most
\[
  W(p)s_p \sum_{R_A<\eta/(D_{F,1/2}\widehat k_p)} R_A^2
              \ \le\ \eta W(a_p).
\]
This applies (1) only to words inside its domain, and upper bounds their nonnegative envelope tail by the sum over all omitted subsets. The feasible \(a_p\) was retained. Summing all endpoints over both charts to \(l,u\) gives the valid interval \([l,(1+\eta)u]\) of ratio at most \((1+\eta)^2\le1+\epsilon\). Its bit complexity is polynomial in the input, \(1/\epsilon,D_{F,1/2}\), and the maximum \(k_p\).

For a fixed number of parity pins a simpler sufficient cost bound uses the maximum single-bit log-weight difference \(U\) on the whole input. Then \(k_p\le e^{U|I|}\) by flipping those bits from \(p\) to \(a_p\). In particular \(U=O(\log K)\) at input length \(K\) permits polynomial cost for either value of one named bit irrespective of the ratio \(W(h)/W(\bar h)\). Computing the two restricted sums gives deterministic relative odds, including a rare outcome. Without expense guarantees the formulas and the deterministic interval still hold for every consistent pin set. [Implementation](../experiments/two_nearest_physical_cycle_centers.py)

The checker tests every pin pattern on a five-bit target whose pole weights differ by \(2^{60}\). It verifies 1,024 accepted atom identities, 729 deterministic intervals, and 75 sampled labels, including a target violating individual monotonicity toward a pole. On an actual two-cycle physical fixture it compares pinned totals with literal matrices and checks the named Boolean, parent, selector and color values of full draws. [Reproducer](../experiments/check_two_nearest_physical_cycle_centers.py)

    python3 -Bu experiments/check_two_nearest_physical_cycle_centers.py
