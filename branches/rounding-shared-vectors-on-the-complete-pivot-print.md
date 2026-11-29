# Rounding shared vectors on the complete pivot print

On the balanced 15+15 reduction, assign a unit vector to each named exterior copy. At every star take the cheaper of its two sign groups, charging a row with signed endpoint vectors \(u,v\) the equality probability \(\xi=(1+\langle u,v\rangle)/2\). Average the charge over the fifteen selected rows per star. Satisfiable images admit charge zero. On the far images every Gram matrix has mean charge at least \(0.42776777595-\varepsilon\), for arbitrarily prescribed \(\varepsilon>0\). Given rational unit vectors with mean charge at most \(2/7\), a deterministic polynomial-time algorithm constructs a named word failing strictly fewer than \(3/32\) of the original clauses. [Folded vector theorem](shared-right-vectors-in-the-folded-pivot-test.md) · [Word constructor](../experiments/rounding_shared_pivot_vectors.py)

## A complete empirical word law

Fix a split \(a,b\ge1\), \(d=a+b\). The outer game, noise, deletion mass \(r\), bank size \(K\) and integer repetition tolerance \(\tau\) are those of the unequal-star reduction. For any fixed raw vector assignment write \(G\) for its uniform *upper bound* on the conditional absolute product correlation, as in Theorem 1 of the folded vector note. The same \(G\) can be used for every assignment. In a physical row let \(c\) be the inner product of its two signed copy vectors. Generate two signs \(s,t\) with probabilities \((1+stc)/4\). Generate different rows independently given the printed tuple. This defines a full law on the \(2d\) outputs of a uniformly chosen printed star. It is also the row-averaged law of fixed binary projective readouts on fresh independent registers. Within each pair simultaneous sign reversal preserves the raw addresses and the sampling weight and exchanges both outcome labels. [Original row multiplicities and pairing](unequal-pivot-stars-from-the-folded-three-query-test.md) · [Scalar complete-word theorem](the-whole-signed-exterior-word-in-a-pivot-star.md)

With the old pivot and optional prequery row marks retained, the distance to independent fair bits times the actual marginal of these observations is at most
\[
          (1+\tau)\max(a,b)\frac{G+r}{1-r}
               +\frac{\binom{2d}{2}}{K}.                                      \tag{1}
\]
Here the observation uses the old pivot before the row tuple is drawn. The expectation in the untrimmed correlation theorem is over signed pivot questions, including their sign.

To verify (1), choose one uniformly random index at each old name and use its vector coherently. Apply the raw bound to this assignment and average. Deletion of \(r\) mass adds at most \(r\) to the total absolute product measure because \(|c|\le1\). On a surviving row the names differ, so its two independent index draws have exactly the same mean as in the coherent construction. Conditioning on the old pivot, sign and mark, the resulting pair has distance \(|\mathbb E c|/2\) from uniform. Since the two signs have equal retained weight at each pivot, summing those distances over the \(a\) and \(b\) rows costs at most \(\max(a,b)(G+r)/(1-r)\). The independent row law tensorizes before the distinct-index restriction. The deterministic printer's repetitions reweight the old pivot by density at most \(1+\tau\). Finally the injection changes the law by at most the probability of a collision among the independent \(2d\) indices. The argument permits arbitrary vectors at distinct copies of one old variable. A Gram specifies pair products; a joint law for several pairs requires a readout rule such as the conditional independence specified here.

## The sharp sign-group price

For \(P\) fresh pivots let
\[
 J=\frac{1}{dP}\sum_{v=1}^P
       \min\!\left(\sum_{i\in +_v}\xi_i,\ \sum_{i\in -_v}\xi_i\right),
 \qquad
 j_{a,b}=\frac{\mathbb E\min(X,Y)}{d},
 \quad X\sim{\rm Bin}(a,1/2),\quad Y\sim{\rm Bin}(b,1/2)
\]
with independent \(X,Y\). For every prescribed \(\eta>0\), the full deterministic reduction has YES instances with \(\min J=0\) and NO instances with \(\min J\ge j_{a,b}-\eta\), optimizing over shared unit vectors of arbitrary dimension. The claim holds for the complete constructed YES and NO families.

For each individual star the minimum of the two sums is concave in the row charges. Replacing the charges by the sampled indicators \(s_i=t_i\) can only decrease the expected minimum. Under a uniform signed word these indicators are independent fair bits. Their normalized minimum is a bounded function, so (1) gives the claimed NO bound. On YES the honest scalar proof has an entire sign group of opposite signed answers at each fresh pivot. All copies may use that proof in one dimension. [YES witness in the complete reduction](the-whole-signed-exterior-word-in-a-pivot-star.md)

The threshold \(j_{a,b}\) is also a polynomial-time upper bound for \(\min J\) on every designated-star input with distinct exterior names in each star. Assign independent fair scalar signs to the names. The two equality counts at a star have exactly the displayed binomial law. For deterministic construction expose one bit at a time. Conditional on a prefix, each side's count is a known count plus a fair binomial for its unresolved rows. The rows have disjoint endpoint names within the star, so the two conditional counts are independent. Computing their expected minimum by two finite binomial sums and choosing the better next bit implements conditional expectation. The argument allows sharing between stars. The executable checks this constructor on 960 named clauses. [Deterministic scalar price](../experiments/rounding_shared_pivot_vectors.py)

For \(a=b=m\) the active-group mean is \(2J\), and its threshold is
\[
        2 j_{m,m}=\tfrac12\left(1-\binom{2m}{m}4^{-m}\right).
\]
Indeed \(X-Y\) has the law of \({\rm Bin}(2m,1/2)-m\); summing its positive tail gives \(\mathbb E|X-Y|=m\binom{2m}{m}4^{-m}\). The values at \(m=15\) are \(0.42776777595\ldots\) on the selected half and \(0.21388388797\ldots\) per original row.

Exact zero charge is equivalent to an ordinary exterior assignment with one wholly opposed group at every star. For a zero Gram, signed vectors in each chosen pair are antipodal. The sign of the first nonzero coordinate is an odd map on the finite vector span and therefore makes every selected pair opposite. Ordinary signs give the reverse implication immediately. The zero property thus has a binary NP certificate even though the optimization ranges over real Gram matrices. At fixed parameters, distinguishing zero from the stated far threshold on all promised images is equivalent for BQP to SAT in BQP. The reduction proves necessity, and testing the zero certificate as an NP language proves sufficiency. The existence of such a uniform decision procedure is open.

## One verifiable word from approximate opposition

Now take a balanced \(m+m\) input and choose its cheaper group at each pivot by the vector sums. Write \(\bar\xi=2J\). A common Gaussian hyperplane makes the two signed bits opposite with probability \(\arccos(c)/\pi\) at a row of signed correlation \(c\). This is at least \(\alpha(1-\xi)\) for the Goemans–Williamson constant \(\alpha>0.87856\). The same hyperplane is used at every occurrence of each name. Between a word and its simultaneous exterior complement, some orientation makes at most half of the selected equal pairs false at both endpoints. Set each pivot to satisfy its other group, or reoptimize each pivot by counting the actual rows. The expected normalized loss of the better orientation is at most \([1-\alpha(1-\bar\xi)]/4\). [Goemans and Williamson, JACM 42 (1995), Theorem 3.3 and Lemmas 3.4–3.5](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

At \(\bar\xi\le2/7\) the expected cut fraction on the chosen half exceeds \(5/8+1/400\). A single deterministic word with cut fraction strictly above \(5/8\) there suffices. In the plane the constructor visits both orientations of every open angular chamber. At a boundary normal \((-y,x)\) of a supplied direction \((x,y)\), a vanishing counterclockwise rotation gives the sign of the dot product, breaking zeros by the tangent \((-x,-y)\). Thus it can find the best resulting ordinary word by exact rational operations. Exact opposition in any rank is already handled by the odd coordinate sign rule.

For general rational unit vectors of dimension \(h\), first score simple coordinate directions. If a pass is still needed, round the vectors to integers at scale \(8192(h+1)\). Each original unit vector moves by at most \(\sqrt h/[16384(h+1)]\) after dividing by the scale. Renormalization multiplies this Euclidean error by at most two. A Gaussian normal changes that sign with probability at most half the chord length after renormalization. Thus the expected cut fraction changes by at most \(1/8192\) from rounding the two endpoints. Use the existing rational normal quantile rule at dyadic mesh \(J_0\ge131072(h+1)\). Its one-coordinate CDF error after rescaling is at most \(8/J_0\). With all other coordinates fixed, a disagreement event is a union of at most two intervals, including the applicable endpoint conventions. Replacing all \(h\) Gaussian coordinates costs at most \(32h/J_0\le1/4096\). These two errors sum to less than the \(1/400\) margin. [Finite quantile estimate and suffix counts](uncanceled-cubic-mass-at-the-original-signed-clause-verifier.md)

Minimize the number of equal selected pairs by conditional expectation on this product grid. The existing routine stores a two-dimensional integer suffix-sum table per signed pair. The integer directions, support radius and number of quantiles are polynomial in \(h\), so the tables and their count bit lengths are polynomial. Score both global orientations, pick the better, fill all pivots and rescore the original clauses. This guarantees a strict pass whenever the supplied vectors satisfy the \(2/7\) threshold. The remaining construction problem is to obtain such a Gram from the signed input on every satisfiable image. [Executable rounding and scoring](../experiments/rounding_shared_pivot_vectors.py)

## Reproduction

    python3 -B experiments/check_rounding_shared_pivot_vectors.py
    python3 -B experiments/check_folded_right_vector_correlations.py
    python3 -B experiments/check_cubic_imbalance_at_the_ordinary_verifier.py

The new checker counts 146,880 signed row-pair types, compares independent and distinct indices on all 72 schedules at the retained pivots, and computes the 1+1 Gram minimum and four-bit law. Their respective values on the finite vector banks are \(0.293860130\) per star and \(0.004531106\) distance from uniform. A separate planar check rescores 2,880 genuine clauses, including a 720-row complete finite chart and sampled 15+15 stars. A rank-three antipodal instance returns loss zero. A small exact product grid exercises the high-dimensional fallback on 96 rows. The certified high-resolution quantile construction is covered by the earlier checker. [Complete-print controls](../experiments/check_rounding_shared_pivot_vectors.py)
