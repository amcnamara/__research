# Adding the hard path matching in printed clause order

On the original six-copy physical XOR path keep the formula tables \(A\) hard and add the consecutive matching equalities in increasing path order. From an exact fresh draw conditioned on any prefix, the next equality holds with probability at least
\[
              2^{-24}(341/342)^{405a}.
\]
This constant works for every list of signed triples, including repeated variables, at each original fixed body strength \(a\) and every legal private-edge order. The same bound holds for imposing **all remaining pairs of the current clause at once**. A bad order has a different cost. Leaving the calibration-to-guard equality until last gives success below \(2^{-63m}\) on the connected NO corners. On their matched-scope YES partners this last step succeeds with probability above \(1-2^{-61}\) at \(m=32\), and its probability tends to zero exponentially as \(m\) grows at fixed strengths. [Six-copy path and rejection costs](two-rounds-of-observations-on-the-physical-xor-path.md) · [Connected corner fixtures and seam](a-finite-copy-penalty-erases-the-first-path-readout.md#connected-instances-and-the-penalty-scale)

## A bounded repair for every printed prefix

Each clause occupies 42 successive path edges. Each edge coordinate is the parity of its 24 outputs. Within one clause the seven labels have three equal variable-side copies each and three individual check-side copies each. The four odd local syndrome checks use disjoint check-side copies. The remaining signed occurrence checks connect consecutive singletons of the same logical variable in the printed ordering of clauses and literal positions. Each occurrence link has its own two check-side coordinates. The prescribed matching pairs each check-side coordinate with its adjacent variable-side copy.

Take a word satisfying \(A\), all matching pairs in earlier clause blocks, and any already imposed subset of pairs in the current block. Each earlier complete clause decodes to its three literal values. All earlier occurrences of a named variable agree after undoing signs because its occurrence chain runs forward in the list. For each name in the current clause use the value at its most recent earlier occurrence, assigning zero when the name first appears. Encode this assignment on all 42 positions of the current clause by the six-copy code. This satisfies all its matching pairs, its local odd checks, its internal occurrence links on repeated positions and its occurrence links coming from earlier clauses.

For each variable of the current clause, at most one signed occurrence link goes from the block to a future occurrence. Set just the future check-side endpoint of that link to its required value. This future coordinate participates in only that hard table, and its adjacent matching pair has yet to be imposed. Every completed earlier block, all other hard tables and all other future coordinates retain their values. Thus the repair maps the incoming event into the event completing the block. Its possible edit sites are fixed from the printed input and number at most \(42+3=45\).

At a fixed image there are at most \(2^{24}\) inputs. Outside these sites all are fixed. The original local block has seven variable-side values and 21 check-side bits with at least four disjoint independent odd checks, giving at most \(2^{7+21-4}\) choices. Its outgoing future endpoints are determined by those local bits. Let \(W(z)\) be the full unnormalized physical mass of a complete parity word. For distance \(d\), \(W(z)/W(z')\le R^d\) with \(R=(342/341)^{9a}\). Toggle one named output among the 24 on each differing edge and retain all other microscopic variables. The bijection changes at most \(9a\) private factors per edge, each by a ratio at most \(342/341\). Summing over preimages at each repaired word gives the stated lower bound on conditional success. The proof permits any within-block order. [Literal toggle comparison](acceptance-and-second-moment-of-microscopic-xor-flips.md#comparing-the-mean-ratio-with-its-maximum)

Given independent exact draws at each prefix, the stage probabilities can also be multiplied to a relative estimate of \(\Pr(M\mid A)\) in polynomial work at fixed strengths. For example, estimate each of \(s\) probabilities to relative precision \(\epsilon/(4s)\), with failure probability at most \(\delta/s\) per stage, then multiply. The lower bound makes the sample count polynomial in \(s,\epsilon^{-1},\log(1/\delta)\). Preparing those incoming draws is a separate computational requirement. Recursing by rejection can multiply the inverse stage probabilities.

Preparing fresh prefix draws can already solve SAT at an interior stage. On connected padded inputs with every formula table in place, the first physical parity decides the promise after exactly three quarters of the printed clause blocks have been matched. Conditioning on a supplied complete prefix still allows exact full physical completion in one disjoint round. [Proper-prefix theorem](the-first-physical-parity-at-a-proper-matching-prefix.md)

## The seam as the final equality

Write \(m=8g=32r\). In group \(i\) on \((x_i,x_{i+1},z_i)\), the NO list contains all eight signed corners. In the YES list replace the corner violated at the all-zero word by the corner obtained by negating its first literal. There are \(2g+1\) old variables. The \(r\) calibration triples \((y,y,y)\) precede the two guard triples per old clause, for \(t=2m+r\) triples and \(k=42t\) path coordinates.

The signed occurrence check from the last calibration singleton to the first guard singleton has a check-side endpoint in the calibration block. Call its **adjacent matching pair** the seam. Include every matching equality except this one. All calibration switch occurrences then decode to one common bit \(c\), and all guarded-side switch occurrences to another bit \(d\). All other occurrences, internal checks and helper values decode as on the full code. The single exceptional check-side bit is determined by the guard occurrence link. Starting with the two coherent sections, it changes from \(1-c\) to \(1-d\), adding \(c-d\) to the total odd count. Conversely all choices of \(c,d\), old bits and helpers produce distinct compatible words by this construction. The last equality succeeds exactly when \(c=d\).

In one homogeneous selector chart let \(q\) be the odd-over-even path-parity odds, \(0<q\le2^{-89}\), and put \(u=q^{24}\). Let \(Z_d(u)\) sum \(u^{V_d}\) over old words and helpers, with \(V_d\) the loss in the \(2m\) guarded suffix triples at switch \(d\). Relative to the common factor for \(18t\) odd edges, the \((c,d)\) sector has exact reference mass \(q^{24r(1-c)+c-d}Z_d\). Thus with \(L=Z_1/Z_0\) the reference odds of seam agreement are
\[
                     \frac{q^{24r}+L}{q+q^{24r-1}L}.                 \tag{1}
\]
This formula sums the two matched sectors and the two broken sectors before normalizing.

## Entropy of the guarded helpers

Fix one old word. In an old clause denote the first literal's truth by \(a_1\) and the disjunction of the other two by \(b\). Its private helper contributes the following sum of the two allowed weights in its pair of guards.

| \(a_1\) | \(b\) | Switch zero | Switch one |
| ---: | ---: | ---: | ---: |
| 0 | 0 | \(1+u\) | \(2u\) |
| 0 | 1 | \(2\) | \(1+u\) |
| 1 | 0 | \(1+u\) | \(1+u\) |
| 1 | 1 | \(2\) | \(2\) |

Across the eight NO corners the group factors are \(64(1+u)^2\) at switch zero and \(16u(1+u)^4\) at switch one, for every old triple. Hence
\[
                     L_{\rm NO}=\left[\frac{u(1+u)^2}{4}\right]^g .
\]
On YES the first-literal change leaves the switch-zero factor uniform. The maximum switch-one/switch-zero group ratio is \(s=(1+u)^3/8\), attained at the all-zero old triple. Relative to this maximum, the three other cases \((x_i,x_{i+1}\vee z_i)=(0,1),(1,0),(1,1)\) have factors \(4u/(1+u)^2,\ 4u^2/(1+u)^2,\ u\). Each is at most \(4u\). The all-zero word gives the lower bound below. If exactly the groups in a set \(D\) have a nonzero triple, every one-bit belongs to their union of at most \(3|D|\) sites. At most \(8^{|D|}\) old words have this set. Division by the \(2^{2g+1}\) equiprobable old words in switch zero gives
\[
  2^{-5g-1}(1+u)^{3g}\ \le\ L_{\rm YES}\
             \le\ 2^{-5g-1}(1+u)^{3g}(1+32u)^g .                    \tag{2}
\]
The two-state exact transfer in the checker sums each group's eight literal helper contributions over \(z_i\) at fixed adjacent \(x_i,x_{i+1}\). Multiplying these matrices gives the exact guard ratio at any rational dyadic chart odds used in the checks.

## Restoring all microscopic weights

For any parity event the physical unnormalized mass lies between its two-chart reference mass and \(F\) times that mass, in common units. The published original-strength estimate gives \(\ln F\le144k(2^{-96}+.01/1024)\). Since \(\ln 2>2/3\), \(\log_2 F<k/450<m/5\). Therefore the physical odds are between the minimum chart odds divided by \(F\) and the maximum chart odds multiplied by \(F\). This applies also to the reciprocal odds, in the same units, for arbitrary legal private order. [Full physical chart comparison](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

On NO the exact expression for \(L\) gives \(L\le q^{24g}\). The reference agreement odds in (1) are at most \(2q^{24r-1}\). The physical agreement probability is bounded by those upper odds times \(F\), hence is below \(2^{1+m/5-89(24r-1)}\le2^{-63m}\) for \(m\ge32\).

On YES at \(m=32\), \(g=4\) and (2) gives \(L\ge2^{-21}\). The reference disagreement odds are at most \(q/L+q^{23}\le2^{-68}+2^{-2047}\). Here \(k/450<13/2\), so the physical probability of disagreement is below \(2^{-61}\). For growing \(m\), \(u<1/1024\) and \(3\ln(1+u)+\ln(1+32u)\le35u<(\ln2)/8\). Thus \(L_{\rm YES}\le2^{-39g/8-1}\). With \(q_-=\min_b q_b>0\) at the fixed original strengths, (1) gives
\[
  \Pr(\text{last seam agrees on YES})\le
          (1+q_-^{-1})\,2^{-2m/5}.
\]
Indeed the first term is bounded by \(Fq^{24r-1}\), and the second by \(Fq_-^{-1}2^{-39m/64-1}\). The prefactor records the fixed strength dependence. The eventual YES cost comes from the larger suffix helper entropy at switch zero, even though switch one permits a perfect old word. Ordering the seam last creates that barrier on the same printed inputs for which clause-order acceptance has a uniform positive lower bound.

Run `python3 -B experiments/ordering_hard_path_matching_equalities.py`. The checker takes 2,835 literal matching prefixes, including 1,422 words initially failing the next pair. It verifies that the bounded repair closes the whole current block and preserves all previous constraints. Eighty signed seam words realize all four switch sectors. Direct summation over 4,416 fixed old-word/switch choices agrees with the independent transfer. The exact integer comparisons include a 32-clause control at \(q=2^{-89}\). [Prefix repair, seam weights and transfer](../experiments/ordering_hard_path_matching_equalities.py)
