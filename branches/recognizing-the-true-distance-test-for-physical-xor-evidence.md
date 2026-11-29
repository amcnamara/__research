# Recognizing the true-distance test for physical XOR evidence

Fix a rational \(0<\eta<1\). For a full-row-rank binary observation matrix \(A\) with \(R\) rows, let
\[
 d(A)=\min_{u\ne0}|uA|,\qquad G(A)=(2^R-1)\eta^{d(A)}.
\]
Deciding \(G(A)\le1\) from the matrix is coNP-complete. This holds on homogeneous evidence with connected row–column incidence, even under the polynomially checkable promise that **every** reduced pivot bank has \(d_j\) copies with \(\eta^{d_j}\le1/[4(R+1)^2]\). On the corresponding 24-copy physical paths, the exact bank sampler accepts at least \(225/256\) of its base draws on both sides of the decision, and the constrained partition and atom scores admit a deterministic FPTAS. Here \(\eta\) is any fixed rational upper bound from the actual original strength, common to the prints being compared. The matrix can name arbitrary path-edge parities. [Physical conditional means and supplied-distance theorem](conditioning-the-physical-xor-path-on-coupled-parities.md#using-a-lower-bound-on-the-dual-distance) · [Automatic packing](packing-column-bases-on-the-physical-xor-path.md)

## Calibrating the rank and distance together

A failing matrix has a polynomial witness \(u\ne0\) with \((2^R-1)\eta^{|uA|}>1\). Checking the integer inequality uses polynomial bit arithmetic. For hardness, start with the coNP-complete decision whether a binary linear code has minimum distance at least an input integer \(d_0\). Eliminate dependent generator rows and delete identically zero columns. The remaining nontrivial instances have \(n\) columns, \(1\le r_0\le n\) independent rows and \(2\le d_0\le n\). [Vardy, STOC 1997](https://doi.org/10.1145/258533.258559)

Choose an even repetition \(s\), put \(m=s(d_0-1/2)\), and take the first integer \(R\) for which \((2^R-1)\eta^m>1\). Exact rational arithmetic gives \(R\) as the bit length of \(1+\lfloor\eta^{-m}\rfloor\). Starting at \(s=2(n+1)\), double until
\[
          3\eta^{s/2}\le 2^{-n},
    \qquad 4(R+1)^2\eta^s\le1 .
\]
For fixed \(\eta\), \(R=O_\eta(sn)\), so both tests hold with \(s=O_\eta(n)\). The first also implies \(R>r_0\). By minimality of \(R\) and the ratio of neighboring values \(2^R-1\),
\[
               1<(2^R-1)\eta^m\le3.
\]

Repeat every source column \(s\) times. Adjoin \(R-r_0\) private rows on mutually disjoint new blocks of \(sn\) columns each. A word using an old combination \(u\) and a private combination \(v\) has weight
\[
               s\,|uA_{\rm old}|+sn\,|v|.
\]
The new distance is exactly \(s\,d(A_{\rm old})\). Choose one private row and add it to every *other* row to make the printed matrix. This invertible row change makes every row incident to the same private column. Every column occurs, hence the row–column incidence graph is connected. The number \(K=(1+R-r_0)sn\) of involved coordinates is \(O_\eta(n^4)\). The matrix and the all-zero right side have polynomial printing cost. A path with \(K\) separate parity blocks realizes the evidence at any original fixed strength and any private order.

If the original distance is at least \(d_0\), the multiplier is at most \(3\eta^{s/2}\le2^{-n}\). If it is at most \(d_0-1\), the multiplier is greater than \(\eta^{-s/2}>2^n\). This proves the reduction, including a gap of magnitude \(2^{\Omega_\eta(K^{1/4})}\) in each direction. Deciding the checkable bank promise and connectedness is polynomial, so membership still holds when these are included in the language.

## The conditional sampler on the hard recognition inputs

Each nonzero column vector occurs at least \(s\) times. This multiplicity is preserved under every invertible row operation. Independent-row echelon reduction therefore gives at least \(s\) copies of every pivot unit vector. Write \(x=\eta^s\). From \(4(R+1)^2x\le1\) we get \(Rx\le1/16\). The printed-pivot sampler has acceptance at least
\[
 \prod_{j=1}^R\frac{1-\eta^{d_j}}{1+\eta^{d_j}}
 \ \ge\frac{(1-x)^R}{(1+x)^R}
 \ \ge(1-Rx)^2\ \ge 225/256 .
\]
The middle bound uses Bernoulli's inequality and the geometric sum upper bound on \((1+x)^R\). The observable banks also meet the all-accuracy counting condition with exponent two. All these estimates hold for every right side. Certifying the lower bound supplied to the original theorem, deciding whether its best possible distance meets its threshold, and sampling the actual conditioned law are three different tasks. This reduction classifies the second and supplies an efficient algorithm for the third on its entire image.

## Checks

Two connected rank-31 observations on the same 2,400 path-edge positions, with \(\eta=1/2\) and twenty repeated copies per old column, have exact multipliers \((2^{31}-1)/2^{40}\) and \((2^{31}-1)/2^{20}\). The original two-row codes were \((0011,1100)\) and \((0001,1110)\). The checker reads the reduced pivot banks on the produced matrices. On rank-19 controls it directly weighted all 1,048,574 nonzero dual combinations across two observations. Another 144 calibrations at four rational strengths gave 66 positive and 78 negative threshold decisions. [Reproducer and explicit binary reduction](../experiments/check_recognizing_the_xor_distance_threshold.py)

    python3 -B experiments/check_recognizing_the_xor_distance_threshold.py
