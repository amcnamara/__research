# Erroneous and withheld original proofs on one negative permission law

**December 6, 2026.** On a polynomially samplable distribution of negative two-shore half-clique inputs, the best probability with which a positive circuit can return one correct, literally named native refutation is exactly
\[
        p_0(n)=\frac{1-1/n!}{Z_n},\qquad Z_n=(n+1)H_n-2n,\quad n\ge 2 .
\]
There is no circuit size bound. Nonuniform gates, random coins, invalid outputs and abstention are allowed. A single fixed proof attains the optimum. At sides three and four the values are \(5/8\) and \(23/58\). With \(q\) shared NOT evaluations and signed instruction batches \(b_t\), success is at most \(\min\{1,2^q\prod_t(b_t+1)p_0(n)\}\). The comparison below also gives the exact optimum for any number of fixed native proofs submitted together for free external verification. [Measured signed proof interface](signed-instruction-batches-for-proofs-on-the-original-half-clique-host.md) · [Single-observation sampler and exact menu prices](../experiments/native_proof_success_on_row_freezing_permission_samples.py)

## Which input and which output

Use two cliques of size \(n\), arbitrary cross edges and two isolated vertices on the original numbered printer. The goal is an \((n+1)\)-clique. The circuit receives the positive indicators \(X\) of the missing cross edges. Its proof output includes the actual signed original axioms, extension definitions, clauses, inference rules and parent indices, with one-hot fields and padding. Two different well-formed outputs are incomparable. At inputs where the circuit fails we impose no one-hot condition. Proofs use actual original leaves and acyclic extensions conservative over all physical assignments. [Native construction](width-three-coloring-refutations-of-the-original-numbered-half-clique-clauses.md)

To generate a path, start with all cross edges missing. Freeze rows in public order. If \(r\) columns remain free for the current row, discard a uniformly chosen one of its \(k\) remaining free choices at each step until a single choice survives. Freeze that pair and move to the next row. Occupied columns do not participate in the remaining deletions. Every state still has a perfect missing matching and hence has a native refutation. The distribution chooses one predeletion state, assigning weight \(1/(kZ_n)\) to each stage with \(r=n,\ldots,2\) and \(k=r,\ldots,2\). Indeed \(\sum_{r=2}^n\sum_{k=2}^r1/k=Z_n\). The sampled object is the canonical numbered formula of this matrix. Its order does not disclose a future deletion. The underlying matching game and the sampler are documented in the separate matching result. [Oblivious matching streams](oblivious-edge-deletions-and-named-matching-witnesses.md)

The experiment is the probability of reporting an accepted proof on one sampled formula. The circuit may be run with fresh independent coins on each actual call. For analysis, couple its marginal at each hypothetical path position by using one input-independent random tape on the whole path. A fixed tape gives a deterministic circuit. Neither the current input nor the tape discloses the future random choices. The constant verdict that all inputs are negative is correct on this law and supplies no proof.

## Proof of the optimum, including intermittent errors

The seven-row packet theorem says that the fully cited cross denials in the reachable leaves of any valid trace contain a perfect matching. Each fixed prescribed matching also has a pure width-three trace on the original clauses whose only variable cross leaves are its own denials. In particular, this trace verifies on every input containing that missing matching. [Proof-leaf theorem and converse](missing-matchings-in-the-original-half-clique-proof-leaves.md)

Fix the tape. Positive gates and the permitted proof consequences are monotone on every mask-chain interval where all paid inversion values are fixed. The previous proof-interface theorem partitions the path online into at most \(L=2^q\prod_t(b_t+1)\) such intervals. An interval starts when a paid signal changes, after observing the current input. Positive circuits without paid signals have one interval. In that interval any two successful outputs are the same signed proof, since they are comparable and well-formed. No correctness assumption between them is needed. If the outputs at two positions are identical, monotonicity forces the intervening output bits to be identical as well. For a fixed proof, the original leaf membership conditions along a descending mask path are an interval: each required denial can disappear once, and each required enabled row can appear once. Fresh, fully specified acyclic definitions and fixed inferences are syntactically checkable independent of the path. Thus two distinct valid proofs cannot be separated by invalid observations inside one monotone interval. An additional external censor that sometimes suppresses a fixed candidate can leave gaps, but cannot increase its success.

At each valid observation, designate the first perfect matching \(M\) in the trace's fully cited packets, using a fixed order. During the current step \(M\) uses exactly one of the \(k\) surviving free columns of the row. The next uniform deletion therefore removes a designated edge with conditional probability \(1/k\). Call this event a hit. Once hit, the trace has lost a required signed original row for the rest of the decreasing path. At most one hit can occur in a monotone interval, even if the candidate was invalid or absent earlier.

There is an additional probability of no hit. At the first valid observation of an interval, all previously frozen matches are forced. There remain exactly \(k(r-1)!\) possible terminal perfect matchings. The row-freezing process gives them equal conditional probability at this stopping time: the current last column is uniform on its remaining \(k\) options and the later last columns form a uniform permutation of the others. The prior observations, circuit signals and independent tape introduce no further conditioning on those future choices. With probability at least \(1/n!\), the terminal matching is the designated \(M\). In that event no edge of \(M\) is ever deleted. Every later valid observation of the same interval has the same proof and designation, so the interval has no hit. An interval with no valid report has no hit either.

If \(p\) is the single-observation success, summing the conditional hit probabilities gives \(Z_np=\mathbb E[\#\mathrm{hits}]\). The stopping-time bound gives \(\mathbb E[\#\mathrm{hits}]\le L(1-1/n!)\), and averaging over the tape proves the asserted upper. The argument only samples a state from the fixed law. It does not run an adversary that sees which proof the generator selected.

For equality at \(L=1\), return the minimal native proof for one fixed permutation. At stage \(r,k\), the chance that its earlier rows agree with the frozen prefix is \(r!/n!\). Given this, its current choice survives with probability \(k/r\). Later rows are unrestricted. Its success weighted by \(Z_n\) is
\[
 \sum_{r=2}^n\sum_{k=2}^r \frac{1}{k}\frac{r!}{n!}\frac{k}{r}
 = \frac{1}{n!}\sum_{r=2}^n (r-1)(r-1)! =1-\frac1{n!}.
\]
This also proves the exact optimum when arbitrary positive computation can choose different valid proofs on incomparable observed masks.

If a report only specifies original-row usage, let a valid report contain at most \(n+s\) fully flagged cross packets, all present in the received input and containing a matching. Once an interval has its first valid report, its later flags can only shrink. Every hit removes from the underlying graph a distinct edge of the first such set. After more than \(s\) removals from that set no valid report can follow. Hence at most \(s+1\) hits occur per interval, giving \(p\le L(s+1)/Z_n\). A surviving first designated matching need not prevent later hits for a different shrinking report, so the one-transcript correction above is specific to a fixed successful proof.

For an anytime single-sign procedure, let \(K\) be the number of paid one-bit stages it runs, counting ordinary inversions or singleton signed batches. Assume its prefix at stage \(j\) can be truncated to an \(L\le 2^j\) circuit and preserves every valid output already returned by that stage. If its final success is \(p\), then
\[
 \Pr(K>j)\ge (p-2^jp_0(n))_+,\qquad
 \mathbb E K\ge\sum_{j\ge0}(p-2^jp_0(n))_+ .
\]
For fixed positive \(p\) this is \(p\log_2(n\log n)-O_p(1)\). Stopping based on an uncharged external verifier that can select between different candidates would need its own interface analysis.

## Optimal static lists of physical proofs

Suppose an external verifier may choose any valid member of a publicly supplied list of \(\ell\) complete original-labelled proofs after seeing the new input. Any fixed proof with nonempty validity domain supplies a fixed matching in its own seven-row leaves, so its success domain is contained in that matching's domain. Conversely the prescribed minimal trace attains the entire domain. Thus the exact optimum over all such lists equals the optimum over \(\ell\) fixed permutations. This conclusion permits arbitrary proof widths and original leaves in a submitted list. A compact computation that produces a different list on each input is a distinct model.

Write \(P_d=n!/(n-d)!\) for the number of ordered frozen prefixes of length \(d\). At a prefix \(\sigma\) of length \(d\), let \(t_\sigma\) be the number of distinct next columns offered by list members with this prefix and put \(r=n-d\). Subject to the prefix, the current \(k\) free choices are a uniform \(k\)-subset. This prefix contributes
\[
 \frac1{P_d}\sum_{k=2}^r \frac{1}{k}
    \left(1-\frac{\binom{r-t_\sigma}k}{\binom rk}\right)
   =\frac{H_{t_\sigma}-t_\sigma/r}{P_d}
\]
to \(Z_n\) times the list success. Here \(H_0=0\). To prove the sum identity, temporarily include \(k=1\). Increasing \(t-1\) to \(t\) adds \(\sum_{j=0}^{r-t}\binom{r-t}j/[r\binom{r-1}j]=1/t\) by the hockey-stick identity. Removing \(k=1\) subtracts \(t/r\).

For \(1\le\ell\le n!\), the total telescopes to
\[
 1-\ell/n!+
 \sum_{d=0}^{n-2}\frac1{P_d}
    \sum_{\sigma:\ t_\sigma>0}(H_{t_\sigma}-1).
\]
There are exactly \(\ell-1\) branch increments beyond the first child of every nonempty prefix. The \(j\)-th child, \(j\ge2\), is worth \(1/(jP_d)\). Even the last such increment at depth \(d\) is worth \(1/P_{d+1}\), more than the first extra child of any deeper prefix. Consider the \(\ell-1\) largest increments in the whole permutation prefix tree, ignoring feasibility. They are feasible together: fill all levels above the first partial level, distribute additional children there as evenly as possible, and complete each selected prefix along one continuation. This proves optimality and prints a list in time polynomial in its output length.

Explicitly choose the largest \(d\le n-1\) with \(P_d\le\ell\), and put \(k=\lfloor\ell/P_d\rfloor\), \(\alpha=\ell/P_d-k\). The maximum is
\[
  \frac{\sum_{j=0}^{d-1}(H_{n-j}-1)+H_k+\alpha/(k+1)-\ell/n!}{Z_n}.
\]
The minimum list covering every observed state has \(n!/2\) members. At \(r=k=2\) all \(P_{n-2}\) frozen prefixes occur, and a permutation represents only one of them. The balanced list at that size attains full coverage. Polynomial-size fixed lists have success \(O_D(1/n)\) for \(\ell\le n^D\). More generally \(Z_n p_{\rm best}=\log\ell+O(n)\) uniformly for nonempty lists, by \(H_j=\log j+O(1)\) in the exact formula. The logarithm in this last comparison is natural.

## Literal and intermittent controls

At \(n=3\) the law has seven distinct masks. The checker first verified six complete, fixed native proofs and their definitions across 640,828 inference lines. It then made 1,871,436 original-leaf membership checks against the seven actual 728,336-clause inputs. For any comparable pair of successful masks a partial positive report must use the same proof label. Conversely any assignment satisfying that constraint on its declared successful masks extends to positive output wires on them: raise each label on the upward closure of the masks assigned that label. Every valid report has a fixed matching, and the six real proof templates realize every matching option. Of 23,625 partial assignments, 349 passed the comparability check. Their best mass was \(5/8\). One explicit positive rule gave three distinct valid proofs on incomparable masks and a malformed multiple-label output elsewhere, with success \(3/8\). Free external selection among one, two or three fixed proofs gave \(5/8,7/8,1\). An additional 13,286 exact comparisons checked the fixed-list formula through side five. [Raw proof and partial-report verifier](../experiments/check_intermittent_native_proof_reports_on_negative_half_clique_inputs.py)

The following control uses three successive masks of this same law, \(511\to510\to508\), and the **same** seven-state distribution to price every readout. Let \(A\) be the identity missing matching and \(B=(2,1,0)\) in zero-based column labels. The two matchings share one edge. One signed gate for \(\neg X_{00}\) can mark \(510\) by ANDing with \(X_{01},X_{02}\). On that mark the malformed reader raises a second opcode in the final resolution field of the fixed proof \(B\). The withheld version returns no root opcode. The leaf-union reader instead reports all original leaves of \(B\) together with those of \(A\) whenever the positive trigger \(X_{01}\) is present.

| Readout | Mask 511 | Mask 510 | Mask 508 | Success on the fixed law |
|---|---|---|---|---:|
| Complete fixed proof \(B\) | valid | valid | valid | \(5/8\) |
| Fixed \(B\) with one signed malformed-root mark | valid | malformed | valid | \(1/2\) |
| Fixed \(B\) with one signed withholding mark | valid | withheld | valid | \(1/2\) |
| Positive-only original-leaf union | valid | one absent denial row | valid | \(1/2\) |
| External choice among the enabled complete candidates | valid | valid | valid | \(3/4\) |

The union reports five, five and three complete cross packets. At the middle observation, proof \(A\)'s original signed denial is absent while the full proof \(B\) still verifies. Hence a shrinking leaf-set report can regain validity inside one positive interval. A fully named single proof has the antichain and membership properties used above. All controls concern candidate acquisition on negative inputs. The general P versus NP objective remains open.
