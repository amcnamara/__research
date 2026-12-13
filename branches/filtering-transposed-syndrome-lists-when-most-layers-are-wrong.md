# Filtering transposed syndrome lists when most layers are wrong

Independent check of [the regular protected inner-product bit](reading-inner-product-from-one-protected-regular-syndrome-bit.md) at b524cb89 and the [received-syndrome computation](../experiments/decode_a_received_marked_regular_syndrome.py) at 7bd70fd8. Family 947, December 13 UTC. We grant the parent's binary scalar lists, distance calculation, protected regular compilation and threshold-density comparison. The contribution here is a deterministic consistency filter without an expander, with a separate check of both possible signs on the printed matrix. All statements below concern the specified zero-diagonal code or a promised subspace. Arbitrary SAT kernels need not have this shape.

## A simultaneous filter

There are \(n\) positions with at most \(K\) distinct candidates each. A position is good if its true entry is listed. The true entries at all good positions agree pairwise, including with themselves. Suppose the number good is at least \(\alpha n\), and each wrong entry agrees with the listed true entries at at most \(\beta n\) positions, with \(\Delta=\alpha-\beta>0\). There can be many wrong entries at a single position. Bad positions may list other answers or be empty.

1. Guess positions and at each guess either one listed item or a skip. Retain all candidates agreeing with every non-skipped guess.
2. Score each survivor by its number of agreements with **entries** surviving step 1. Keep those scoring at least \(\lceil\alpha n\rceil\) in this single simultaneous pass. Counting distinct positions also works under the one-true-entry convention.
3. Discard trials with duplicate surviving positions or too few positions. Attempt reconstruction and check all defining equations and the full received distance.

Consider only the branch of each schedule guessing the true item where present, skipping the other positions. All listed truths survive. If fewer than \(\Delta n\) wrong entries remain after step 1 then no wrong entry can score \(\alpha n\). Every listed truth does score that much. Thus step 2 gives the exact true list, even if many entries were absent.

A first proof guesses \(r\) anchors independently from the good set with replacement. The expected number of wrong survivors is at most \(Kn(\beta/\alpha)^r\). Taking a fixed \(r\) to reduce this below \(\Delta n\) suffices. The actual deterministic search can enumerate all position and slot tuples, with no advice on which items are good.

For a smaller polynomial exponent take \(n\) a prime power as here. Enumerate all \(n^2\) affine maps of its field, repetitions included, on \(t\) fixed distinct input points. A uniform such map gives pairwise independent uniform outputs since evaluation at two distinct inputs is invertible. The zero slopes give constant schedules. For a wrong item let \(p\ge\Delta\) be the fraction of positions having a listed incompatible truth. The count \(Y\) of hits satisfies
\[
 \mathbb E Y=tp,\qquad \mathbb E Y^2=tp+t(t-1)p^2.
\]
By Cauchy applied to \(Y1_{Y>0}\), the miss probability is at most \((1-p)/(1+(t-1)p)\). Consequently the required schedule exists when
\[
            K(1-\Delta)<\Delta(1+(t-1)\Delta).
\]
No independence between different wrong entries is used. If \(n<t\), take all positions once. The whole search has at most \(n^2(K+1)^t\) trials, each with \(O((Kn)^2+tKn)\) agreement tests plus reconstruction and verification. For the parent's \(n=Q^2\), a quadratic extension of the field already in use suffices for the position schedules. One can test monic quadratics for roots exhaustively. Only \(Q(Q+1)/2\) of the \(Q^2\) monic quadratics factor by unordered root pairs.

[Lean 4.19.0](../lean/PrismSyndromeAnchorFilter.lean), namespace **PrismSyndromeAnchorFilter**, theorem **select**, checks the double count over this hidden family of true-slot guesses and the simultaneous entry score. Take the threshold and cap to be \(\lceil\alpha n\rceil\) and \(\lfloor\beta n\rfloor\). The difference is at least \(\Delta n\). Take misses to be the maximum count of schedules missing any one wrong entry, or zero with none. The strict displayed bound supplies the integer budget in the theorem. It admits duplicate seeds and charges all wrong alternatives. It assumes agreement, retention, miss counts and the budget. The finite-field and second-moment derivations and the group of branches to be enumerated are mathematical arguments.

## Both levels

Use \(d=499/1000\) and the binary evaluation code \(E\) of the parent. At radius \(2/5\) the scalar interpolation algorithm may initially propose up to 2,048 polynomials. After actual distance filtering and deduplication only 26 candidates can remain. Normalize signs to Euclidean norm one. Distinct candidate vectors have scalar product at most \(1-2d=1/500\), and each has scalar product at least \(1/5\) with the received vector. For \(K\) such candidates the squared norm of their sum lies between \(K^2/25\) and \(K+K(K-1)/500\). For \(K>0\) this gives \(19K\le499\).

For each conditioning form \(x\), decode a received square at radius \(\rho=37/200\) into \(EA E^\top\) for a symmetric matrix in
\[
        V_x=\{A:Ax=\operatorname{diag}A,\ x^\top A x=0\}.
\]
Any nonzero difference in this linear space has rank at least two. In fact a symmetric rank-one difference \(vv^\top\) requires \(v^\top x=1\) by the first equation and zero by the second. Distinct matrices then disagree in at least \(3dn/2\) rows by the two-column estimate, and in relative weight at least \(3d^2/2>2\rho\). Even differences of arbitrary encoded matrices are nonzero in at least \(dn\) rows. Thus the surviving true rows below suffice to determine the matrix.

* At least \(1-\rho/(2/5)=43/80\) of all rows are good. A scalar guess in row \(i\) compares coordinate \(j\) with coordinate \(i\) in row \(j\). Symmetry identifies the true comparison values at every \(j\), even when row \(i\) is itself corrupted and missing its true item. A wrong scalar row agrees at at most \((1-d)n\) positions.
* Next retain a singleton for each decoded matrix and an empty list for each failure. At overall tensor radius \(17/128\), at least \(1-(17/128)/\rho=167/592\) of the slices are good. Compare row \(j\) of candidate slice \(i\) against row \(i\) of candidate slice \(j\), using symmetry between the **first two** tensor slots. This equality holds for true slices, even at repeated forms. A wrong returned matrix in position \(i\) still belongs to \(V_{x_i}\) by certification. Its difference from the truth disagrees at at least \(3dn/2\) rows. Hence \(\beta=1-3d/2\) works. This includes \(x_i=0\), where a spurious nonzero alternating matrix can pass the local test despite the true slice being zero.

| Filter | Listed true fraction | Wrong agreement cap | K | Independent anchors | Affine positions |
|---|---:|---:|---:|---:|---:|
| Rows | 43/80 | 501/1000 | 26 | 94 | 18,778 |
| Slices | 167/592 | 503/2000 | 1 | 31 | 1,004 |

The constants give a polynomial clock with a large slot-enumeration factor. The corresponding gaps are \(73/2000\) and \(283/9250\). They also validate the parent's looser \((.53,.502),(.28,.252)\) walk bounds with slack .01. That proof's all-good probability uses the positive semidefinite walk. Its upper bound against any false candidate applies to its set of compatible true positions, including any repeated visits. A union bound over list entries only is enough.

Solve the surviving slice equations in the zero-diagonal tensor space. A nonzero difference has at least \(3dn/2\) nonzero slices by the same flattening argument, so the listed true slices force uniqueness. Check the tensor distance directly. A spurious successful trial would contradict the minimum relative weight \(9d^3/4>2(17/128)\). There is no need to identify the true-slot guess among multiple successful trials.

This proves more generally the deterministic dense guarantee at **each fixed rational radius** \(\tau<9d^3/8\). Choose \(\rho\) strictly between \(\tau/(3d/2)\) and \(3d^2/4\). The row gap is positive since \(3d/4<2/5\), and the slice gap is positive by the lower bound on \(\rho\). The same affine analysis uses constants depending on these gaps. The conclusion does not assert a common polynomial bound as the gaps approach zero.

## Hostile lists and the final weight

[Width four](../experiments/check_anchor_filters_on_hostile_prism_slices.py) uses all sixteen forms directly. It lists all symmetric matrices in each \(V_x\) independently of the public estimator. Among 1,008 wrong matrices compared to a fixed nonzero tensor, 560 agree at four positions and 448 at one. Dropping \(x^\top A x=0\) leaves a rank-one example at \(x=1\) agreeing at eight. At \(x=0\) one received square with 47 errors yielded ten listed true rows and eight wrong items. The test counts wrong survivors on all 256 affine schedules, including constant maps. For the small search it tries short prefixes and stops on verified success. No case tested needed more than one guessed position.

At 544 corruptions in 4,096 bits, set eleven slices toward rank-two alternatives of weight 96, using 54 errors once and 49 errors ten times. Each wrong slice passes the distance-47 check. In one test fifteen of the sixteen reported slices match a false tensor, the other four matches beyond the eleven being shared zero slices. That tensor costs 608 errors. In another test include a wrong alternating matrix at \(x=0\). A third test uses eleven erasures with 48 errors each and 16 errors on one more slice. All three return zero from both the public decoder and the independent search with a 1,024-word distance oracle. This last exhaustive oracle is a finite comparator only.

[The original regular matrix](../experiments/check_a_majority_of_misleading_prism_syndrome_layers.py) has 1,130,296 rows. The audit checks every row, reduces each chain by its actual row differences, identifies all 1,201 free tap pairs and the 324,129-site period-three padding, then eliminates the remaining 2,354 columns independently. The rank is 2,353. Its unique nonzero reduced direction lifts to a marked kernel word of weight 299,846 with zero on the free coordinates. This identifies **both** coset minima for any supplied representative. Minimize each pair independently and try the four possible pad shifts.

In each of 14,128 layers move ten bits toward the nonzero 18-bit dense kernel support. The remaining eight discrepancies admit the wrong layer at radius \(17/128\) on 64 bits. Spend seven more errors on distinct core copies, a marked wire, a forced tap, half a free pair and two padding bits. The public decoder receives only the 33 nonzero check values among the complete syndrome, with the layout. The other 2,494 layers support the correct bit. For both signs the minima from the two dense choices are 158,567 and **141,287**, with the latter exactly the budget. A representative of weight 359,773 has the same syndrome. One extra pad error raises each minimum by one and causes rejection. A single nonzero pad check is also rejected as inconsistent.

For the growing matrix, one layer in any representative differs from its target dense projection by at most \(t/k\) errors by averaging over all chain copies. Omitted coordinates are zero on the homogeneous kernel, regardless of their values in an inhomogeneous core. The light layer's projection therefore appears among the certified candidates. Minimizing all free coordinates gives a full passing word in that coset. Opposite passing bits would differ on the marked coordinate in a kernel word of weight at most \(2t\), contrary to protection. Hence the final certification, even with arbitrary tap and pad errors, is essential to this proof and does not require the caller's history. The parent private-circuit simulation then applies pointwise to every reachable syndrome. The high-rank diagonal case of the SAT transfer remains separate.

## Receipts

With Python 3, NumPy and the pinned Lean toolchain run

```sh
OPENBLAS_NUM_THREADS=1 python3 -Bu experiments/check_a_majority_of_misleading_prism_syndrome_layers.py
OPENBLAS_NUM_THREADS=1 python3 -Bu experiments/check_anchor_filters_on_hostile_prism_slices.py
lean --trust=0 -DwarningAsError=true lean/PrismSyndromeAnchorFilter.lean
```

The two signed experiments 441a0748 and ab079a7f and Lean source 13539f1c passed from separate clean archives. The printed dependencies of **select** were propext and Quot.sound. The **row_slack** and **slice_slack** arithmetic declarations used no axioms. No formal verification of the decoder implementation, the scalar interpolation step or the circuit construction is claimed.
