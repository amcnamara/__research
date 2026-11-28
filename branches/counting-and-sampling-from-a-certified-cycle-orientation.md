# Counting and sampling from a certified cycle orientation

Suppose two opposition matchings on the physical path leave \(q\) free binary cycle choices and their known preferred orientation is \(h\). Write \(W(x)\) for the complete physical mass at orientation \(x\), summed over every allowed parent, selector, gate and color. Suppose that for each cycle \(i\) a positive rational \(r_i\le1\) certifies the all-exterior odds
\[
     W(x\oplus e_i)\ \le\ r_i^2 W(x) \quad\text{whenever }x_i=h_i .       \tag{1}
\]
The following algorithm gives an exact microscopic draw in expected time polynomial in the input size and \(\prod_i(1+r_i^2)\). It also gives a **deterministic relative approximation** to the full partition in time polynomial in the input size, \(1/\epsilon\), and \(\prod_i(1+r_i)\). The cost has no elimination-width factor. The needed ratio coin and deterministic counts at individual parity words both operate on the original physical path. The certificate (1) is a hypothesis on the printed instance. A direct enumeration of exterior words to obtain that certificate would have exponential cost. [Exact fixed-parity stage](observing-the-parity-of-the-physical-xor-outputs.md) · [Earlier geometric correction with logarithmically many implication chains](physical-bias-with-no-unrestricted-middle-pairs.md)

## Exact sampling of rare orientations

Individual parity observations fix the corresponding cycle bits using the alternating offset of each named site. Overwrite the pinned bits in \(h\), keeping only the unfixed bits in what follows. The bound (1) still holds at this new reference because it held at every exterior. Assume consistent observations, so all remaining orientations have positive physical mass. Denote the changed reference by \(h\) again. For a set \(A\) of free bits changed from \(h\), put \(R_A=\prod_{i\in A}r_i\). Successive single flips give
\[
                         W(h\oplus A)\le W(h)R_A^2.                       \tag{2}
\]
Write \(D=\prod_{i}(1+r_i^2)\). Propose the independent set of errors \(A\) by including \(i\) with probability \(r_i^2/(1+r_i^2)\). Its law is \(R_A^2/D\), even for the rarest word. Accept an empty set with probability \(1/4\). For a nonempty set compare the two complete fixed-word physical stages with respective weights \(W(h\oplus A)\) and \(4R_A^2 W(h)\). Their canonical selector-and-gas race gives a coin of probability
\[
              p_A=\frac{W(h\oplus A)}{W(h\oplus A)+4R_A^2W(h)}
                         \le1/5 .
\]
The bounded odds factory converts this into an acceptance coin \(p_A/(1-p_A)\), exactly \(W(h\oplus A)/(4R_A^2W(h))\). The rational multipliers have polynomial representation length given the input roots. The native race has polynomial expected cost independent of the ratio of its two prefactors, and the factory has constant expected input-coin cost at this slack. [Same-body physical stage race](../experiments/affine_physical_xor_path.py) · [Odds factory and physical ratio transfer](../experiments/exact_padded_old_transfer.py)

Every word's proposed and accepted mass is \(W(h\oplus A)/(4D W(h))\). The acceptance probability is at least \(1/(4D)\) because the target includes the reference. Repeating until acceptance and calling the fixed-parity full sampler at that word gives the unconditioned target with all specified observations. The full relative second moment equals one. Without the correction, independent proposed orientations followed by their exact physical completion already have maximum target-to-proposal ratio at most \(D\) by (2).

## A deterministic count at every precision

Let \(D_{1/2}=\sum_A R_A=\prod_i(1+r_i)\) and \(\eta=\epsilon/4\), for \(0<\epsilon\le1\). Enumerate the sets with \(R_A\ge\eta/D_{1/2}\) by visiting include and exclude branches of the ordered bit list. Drop a prefix when its current product falls below the threshold; every further inclusion only decreases it. At most \(D_{1/2}^2/\eta\) complete sets meet the threshold. Each visited prefix that survives has a surviving completion with no more errors, so the work is \(O(q(1+D_{1/2}^2/\eta))\) rational prefix operations.

The omitted total is at most
\[
       W(h)\sum_{R_A<\eta/D_{1/2}}R_A^2
                          \le \eta W(h)\frac{\sum_A R_A}{D_{1/2}}
                          = \eta W(h).
\]
Use the existing deterministic fixed-word algorithm to enclose each retained physical mass with ratio at most \(1+\eta\). At very high accuracy the original stage can use full enumeration once \(1/\eta\) exceeds an exponential in the number of selectors; the original path has only linearly many variables per selector at fixed strengths. Sum the endpoints to \(l,u\). The reference was retained, so \([l,(1+\eta)u]\) encloses the entire partition with ratio at most \((1+\eta)^2\le1+\epsilon\). This works for arbitrarily small \(\epsilon\), including when a rare pinned parity forces the reference onto the unfavorable rail. Repeating on either pinned bin also gives relative estimates for the two physical masses underlying any one-bit odds. If \(D_{1/2}\) is polynomial in the path size this is a deterministic FPTAS. The exact sampler only needs the weaker condition that \(D\) be polynomial. [Deterministic fixed-word intervals](../experiments/affine_physical_xor_path.py)

The checker calculates all accepted masses on coupled binary cubes and compares the retained and discarded sets with enumeration at three accuracies and several pins. On a 128-bit cube with small error odds the retained sets have 1, 129 and 8,257 words at the three requested precisions. Two matching geometries on a four-site path supply actual rational exterior bounds from independent literal matrices. Four pinned and unpinned physical cases check eight partition enclosures and eight complete microscopic draws. [Rare-word algorithm](../experiments/physical_cycles_with_dominant_rails.py) · [Literal counts, accepted masses and full draws](../experiments/check_physical_cycles_with_dominant_rails.py)

    python3 -Bu experiments/check_physical_cycles_with_dominant_rails.py
