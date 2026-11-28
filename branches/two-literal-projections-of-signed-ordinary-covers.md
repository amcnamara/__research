# Choosing two literals per clause on signed ordinary covers

A random ordering of the variables gives a satisfiable binary projection exponentially more often than independent literal deletions on the connected ordinary YES covers. Both probabilities still decay exponentially in the number \(k\) of sheets. Giving the high-occurrence variables relative priority rate \(\lambda\) changes the success probability to \(\exp[-\Theta(k/\lambda)]\), uniformly for \(\lambda\ge1\) and even \(k\ge4\). The occurrence counts are visible on the signed input. Always deleting the unique highest-occurrence variable gives a verified perfect word on every renamed YES cover.

The source has \(s=8192k\) clauses and \(130k\) variables. In sheet \(r\) a row uses \(A_{i,\alpha,r}, B_{j,\beta,r+(1\oplus\beta\oplus\gamma)}, C_{\gamma,r}\), with \(i,j\) five-bit vectors and \(\alpha,\beta,\gamma\) bits. The indicators for negated literals are \(\beta,\gamma,\alpha\oplus i\cdot j\). The complete signed NO cover has optimum at least \(831k>3s/32\). Any satisfying word of a selected binary formula satisfies all original clauses, so a strongly connected component computation followed by direct verification is a one-sided witness test. The procedure accepts both clause and site relabelings. [Original covers, signs, connectivity and gap](ordinary-signed-covers-with-identical-junction-messages.md) · [Implemented projection and verifier](../experiments/two_literal_priorities_on_ordinary_covers.py)

## Independently dropping one literal per row

Every variable occurs equally often with either sign. Consequently every word has exactly \(3s/2\) true literal occurrences. If \(N_j\) counts rows with \(j\) true literals, then \(2N_0+N_1-N_3=s/2\). For a perfect word this gives \(N_1\ge s/2\). Independent uniform deletion preserves that word with probability \((2/3)^{N_1}\). The planted alternating word has \(N_1=s/2\), since the first two literal truths are opposite and the third literal is balanced. A union bound over all \(2^{130k}\) words gives
\[
 (2/3)^{4096k}\ \le\ \Pr(\mathrm{binary\ SAT})\
 \le\ 2^{130k}(2/3)^{4096k}<2^{-2266k}.
\]

Even an informed change of the deleted position in \(s/10\) rows has success below \(2^{-128k}\). A repaired solution must be a perfect original word whose initial projection violated at most \(s/10\) binary clauses. Its violation count dominates \(X\sim\operatorname{Bin}(4096k,1/3)\). Markov applied to \(2^{-X}\) bounds the lower tail by \(2^{4096k/5}(5/6)^{4096k}\). Multiplying by the number of words gives the stated bound.

## One uniform ordering of all variables

Delete the lowest-ranked variable in each clause. If all \(2k\) variables of type \(C\) come first, the planted word works. This event has probability \(1/\binom{130k}{2k}\ge[(1/65)^2(64/65)^{128}]^k>2^{-15k}\). Thus sharing one ordering improves the success probability by a factor exceeding \(2^{2251k}\) over independent deletion.

For the upper bound generate ranks by independent continuous uniforms. Partition the names into \(2k\) disjoint sets indexed by \((r,\gamma)\). Each contains \(C_{\gamma,r}\), all 32 ordinary \(A\) names with highest bit of \(i\) equal to \(\gamma\) in sheet \(r\), and the 32 names \(B_{j,\beta,r+(1\oplus\beta\oplus\gamma)}\) whose \(j\) has highest bit \(\gamma\). Each \(B\) belongs to exactly one set, even at the cyclic wrap.

In each of the two lists of sixteen \(B\)'s indexed by \(\beta\), take the two smallest ranks. Let \(T\) be the largest of these four selected ranks, and let \(d,e\) be the XOR differences of the two selected labels in the respective lists. They are independent uniform nonzero four-bit vectors, independent of the order statistics. Select the \(A\) names with \(i\cdot d=i\cdot e=1\). Their number is \(m=8\) when \(d\ne e\) and \(m=16\) when \(d=e\), including the two \(\alpha\) values. If \(C\) and at least one such \(A\) outrank \(T\), all four relevant rows drop \(B\). Their projections contain all four sign patterns on that same \(A,C\) pair. No assignment satisfies these four binary clauses.

The probability of this event in one set is exactly
\[
 p=\frac{81440832160314339359}{96845140757687397075}
   =0.8409387556\ldots .
\]
Indeed \(T\) is the later second order statistic of two independent lists of sixteen. Its CDF at \(1-y\) is \((1-16y^{15}+15y^{16})^2\). Hence, for \(a>0\),
\[
 E_a=\mathbb E[(1-T)^a]=a\int_0^1 y^{a-1}(1-16y^{15}+15y^{16})^2\,dy .
\]
Conditional on \(m\), the desired probability is \(\mathbb E[(1-T)(1-T^m)] =\sum_{j=1}^{m}(-1)^{j+1}\binom mj E_{j+1}\). Average with weights \(14/15,1/15\) for \(m=8,16\). The checker obtains the same rational by conditioning on the rank of the later second arrival in a uniformly interleaved pair of lists.

The number of disjoint contradiction certificates has law \(\operatorname{Bin}(2k,p)\). Thus the uniform-order success probability is at most \((1-p)^{2k}<2^{-5.3k}\). An editor may inspect the input, ordering and projection. Reinserting a variable at a new priority, while preserving the order of untouched names, can affect at most one of these certificates. Changing a single row's deletion has the same bound. A budget of \(k\) such edits therefore has success at most \([4p(1-p)]^k<2^{-0.9k}\), by the binomial Chernoff bound at half the trials. A polynomial menu with the specified trial marginals obeys the union bound.

## How much bias supplies a certificate?

Every \(C\) name has occurrence 4096 and every other name has occurrence 128. Give maximum-degree names exponential clocks of rate \(\lambda\ge1\) and others rate one, deleting the earliest clock in each clause. Independent exponential clocks give a size-biased permutation. For rational \(\lambda\), drawing the next remaining name in proportion to its rate implements the exact order with polynomial bit cost. The two rate buckets can be shuffled once. The implementation also supports the deterministic unique-maximum-occurrence rule. In the latter case every clause keeps \(A,B\), and the planted assignment makes their truth values opposite. The binary solver recovers a perfect source word using only signed rows.

Let \(P_\lambda\) be the probability that the chosen binary formula is satisfiable. Conditional on all \(C\) clocks, the chance that all designated \(A,B\) pairs survive is \(\exp[-\sum_v\max_{C\sim v}E_C]\), where \(v\) ranges over ordinary names and \(E_C\) are clock times. Each ordinary name sees exactly two distinct \(C\)'s. The mean of their maximum is \(3/(2\lambda)\). Jensen therefore gives \(P_\lambda\ge\exp(-192k/\lambda)\).

For the converse fix three successive sheets \(r-1,r,r+1\). Use \(D_u=A_{0,0,u}\) on each and \(L=A_{1,0,r}\). The following original rows form a contradiction if \(L\) is the first of their sixteen names and all six \(C\)'s precede the nine other ordinary names.

1. For \(u=r-1,r\) and \(\beta=0,1\), take the rows from \(D_u\) with \(j=0,\gamma=\beta\) and from \(D_{u+1}\) with \(j=0,\gamma=1-\beta\), both at the given \(B\) tag \(\beta\). They keep \(A,B\). If both \(D\)'s equal \(\beta\), these two rows force opposite values of the same \(B_{0,\beta,u+1}\). Hence adjacent \(D\)'s differ and \(D_{r-1}=D_{r+1}\).
2. For each \(\beta\) take the two rows from \(L\) with \(\gamma=0\) and \(j=0,1\). They drop \(L\). Their \(B\) literals are positive and their \(C_{0,r}\) signs are opposite.
3. At \(\beta=0\) use \(D_{r+1}\), and at \(\beta=1\) use \(D_{r-1}\), with the same \(j,\beta\) and \(\gamma=1\). These rows keep \(A,B\) and see precisely the \(B\)'s in step 2. Choosing \(\beta\) equal to the common \(D\) value forces both those \(B\)'s to zero. The two opposite \(C\) literals are now required simultaneously.

The actual source contains fourteen distinct rows in this core. The stated order event has probability
\[
       u_\lambda=\frac{1}{10+6\lambda}
                      \prod_{i=1}^6\frac{i\lambda}{9+i\lambda}
                  \ \ge\ \frac{1}{80080\lambda}.
\]
The first factor chooses \(L\) before every other name. The product removes all six \(C\)'s before any remaining ordinary name. Disjoint runs of three sheets use disjoint clocks. In particular
\[
  e^{-192k/\lambda}\ \le\ P_\lambda
  \ \le\ (1-u_\lambda)^{\lfloor k/3\rfloor}.
\]
Consequently \(\lambda\) of order \(k/\log k\) suffices for inverse-polynomial success, and \(\lambda=o(k/\log k)\) has superpolynomial expected retries. Constant-order success requires \(\lambda=\Omega(k)\) and follows at that scale. Choosing the observable weight \(4n\) at \(n=130k\) gives a single-trial success probability greater than \(2/3\). These order-based decisions and the deterministic degree rule work under arbitrary variable renaming, consistent literal sign rotations and port reordering on the stated family.

A general characterization explains the dependence on the source. With a perfect word fixed, mark each clause having a unique true literal and call its variable the owner. Starting from all variables, remove any variable that owns no marked clause wholly inside the remaining set. The removal order preserves the word under lowest-priority deletion, since each marked owner has an earlier false neighbor in its row. If the process stops at a nonempty set, its earliest variable in any proposed order owns a marked clause entirely inside that set and loses its unique true literal there. This proves necessity as well as sufficiency and gives a linear-time test with occurrence lists. It requires the specified perfect word. On the alternating cover witness all the $C$ sites can be removed first.

## A full-law cost when failed certificates use a fair word

Consider a sampler making at most \(T\) trials with the uniform ordering. At success it can return any verified binary solution. If no trial succeeds, it returns an independent uniform source word. In either branch it may complete the original native bits arbitrarily. The exact native target on YES assigns probability greater than \(1-2^{-18s}\) to strict source passage \(V<3s/32\). [Five-row passage estimate](sat-loss-at-five-row-private-junctions.md)

For a fair source word, first condition on all \(C\)'s. Exactly half the rows now have a false \(C\), and their expected loss over fair \(A,B\) is \(s/8\). For \(i\ne0\) an \(A\) site can affect only 64 such rows by Walsh balance. The two \(i=0\) sites in a sheet have at most \(128^2\) for the sum of their squared sensitivities since their counts sum to 128. Each \(B\) can affect 64 rows since one \(\alpha\) works for each \(i,\gamma\). The sum of squared sensitivities is at most \(532480k\). The bounded differences inequality prices a decrease of \(s/32=256k\) at most \(\exp(-16k/65)\), uniformly in the pins. Cauchy–Schwarz on the event of source passage now gives
\[
 C_{\rm full}\ \ge\
 \frac{(1-2^{-18s})^2}{T(1-p)^{2k}+\exp(-16k/65)}.
\]
For independent row deletions use \(T2^{-2266k}\) in the denominator. These claims concern certified solutions and the specified fallback. Assignments extracted from an inconsistent implication graph can be scored separately on the original verifier.

The checker exhausts 81 independent choices and 720 priorities on four actual rows. Exactly one independent choice and 48 priorities produce an inconsistent binary projection there. It independently checks 14,400 pairs of Walsh label differences, the two order-statistic formulas, and 120 clock orders on the three-sheet core. On 98,304 original YES rows across three covers it verifies all 192 tested windows and finds 157 explicit contradictions. Eighteen whole-cover implication solves include the planted and far controls under a simultaneous site relabeling, sign rotation and row/port permutation. The recovered word satisfies all 720,896 named rows of the two microscopic prints at \(k=2\). [Exact probabilities, implication checks and microscopic witnesses](../experiments/check_two_literal_priorities_on_ordinary_covers.py)

    python3 -B experiments/check_two_literal_priorities_on_ordinary_covers.py
