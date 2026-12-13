# One fair acceptance probability counts multicolored cliques

A layered deterministic program has two live states. A node reads one named Boolean bit and updates the state. Bits may be reread. An exceptional layer may halt early; the parameter \(b\) counts layers with any halting edge. At the end state one accepts. For its Boolean decision \(f\) on \(N\) names the canonical multilinear polynomial has value $`\widetilde f(1/2,\ldots,1/2)=2^{-N}\#\{x:f(x)=1\}`$ over the rationals.

**Theorem.** From a graph with \(k\ge2\) nonempty color classes, one can recover the exact number of cliques selecting one vertex per class from a single exact fair acceptance probability. The program has \(b=2k-1\) exceptional layers, all of them ordinary rejections. Its description has length \(2^{O(k)}\operatorname{poly}(n)\) for \(n\) vertices. If the rational evaluation point may depend on the input length, \(k-1\) exceptional layers suffice with every coordinate still identical and strictly between zero and one.

This prices the uniform evaluation problem in bit complexity. A strict two-state program admits a small circuit for its canonical multilinear polynomial even with repeated reads. Upper bounds allowing \(b\) exceptional layers have an exponent depending on \(b\). The construction below shows that a sublinear exponent for the general evaluator would give one for Clique. Related work in this project treats singular layers on three nonzero vector states. [Strict two-state compiler](canonical-polynomials-of-strict-two-state-decisions.md) · [Singular matrix filters](witness-pencils.md) · [Executable programs](../experiments/clique_counts_with_early_exit_layers.py)

## Selecting a row of affine tests

Suppose an ordered list of bits \(x_z\) selects the first address with value one. Let \(L_z\) be an affine bit (an XOR of named inputs and a constant). A strict block returns \(L_z\) at the selected address, or zero when empty. Start at zero and process the list in reverse priority. XOR \(L_z\) into the current state, reset the state to zero if \(x_z=1\), and XOR \(L_z\) again. When \(x_z=0\) this preserves the incoming bit; when \(x_z=1\) the result is \(L_z\). Each XOR of a named bit is a single strict layer. A constant flip or a constant reset can read any name with identical transitions on its two values. Reversing the address order retrieves the last selected row. A following exceptional layer may reject state zero and continue from zero on state one. These conventions apply on every Boolean input, including selections with many bits set.

## Encoding the count at the fair point

Index the parts by \(0,\ldots,k-1\) and let \(m=\binom{k}{2}\). Write \(d_{ij}(v,w)=1\) for a missing edge from \(v\) in part \(i\) to \(w\) in part \(j>i\). Part \(j\) gets \(M_j=|V_j|2^j\) address bits, one for each \(z=(w,s)\) with \(s\in\{0,1\}^j\). Each also has its own independent named bit \(g_z\). Write \(D=\sum_j M_j\). For nonempty selections let \(z_i^-\) and \(z_i^+\) be the first and last selected addresses in part \(i\), and let \(v_i^-\) be the vertex at \(z_i^-\). Define
\[
 r_i=\bigoplus_{j>i}\;\bigoplus_{(w,s)\ {\rm selected\ in}\ j}
                   s[i]\,d_{ij}(v_i^-,w).
\]
At a fixed first address in part \(i\) the right side is linear in the later parts' named selector bits.

Introduce one named report \(f_i\) for every part and one report \(\ell_i\) for each \(i<k-1\). A first-address block followed by an exceptional layer verifies \(f_i=g_{z_i^-}\oplus r_i\), rejecting empty selections via its default zero. For \(i<k-1\) a last-address block verifies \(\ell_i=g_{z_i^+}\) in the same way. For the last part, a strict block retrieves \(g_{z_{k-1}^+}\). The terminal test accepts when its XOR with all \(2k-1\) reports is zero. There are \(N=2D+2k-1\) fair inputs. Each legal selection and \(g\)-word has exactly one consistent setting of the reports, independent of the terminal decision.

Let \(E\) denote the number of complete accepting inputs. Let \(O\) count consistent inputs with odd terminal parity. Their sum is known without knowing the edges,
\[
 E+O=2^D\prod_{i=0}^{k-1}(2^{M_i}-1).
\]
If any part has at least two selected addresses, fix all selectors and toggle \(g\) at its first address, updating the uniquely determined reports. The first and last addresses differ there. Exactly one sign changes and \(r_i\) depends only on selectors. Thus these inputs cancel in \(E-O\).

With one selection per part, the first and last tags cancel in the parity. Fix the underlying vertices. The masks give one independent bit \(s_j[i]\) for each pair \(i<j\). The terminal sign is
\[
 (-1)^{\sum_{i<j}s_j[i]d_{ij}(v_i,v_j)}.
\]
It is one on every mask of a clique. On any other tuple, toggling the mask bit for one missing edge pairs opposite signs. There are \(2^D\) free \(g\)-words throughout. Consequently
```math
 \#\mathrm{cliques}
 =\frac{2E-2^D\prod_i(2^{M_i}-1)}{2^{D+m}},
 \qquad E=2^N\widetilde f(1/2,\ldots,1/2).                              \tag{1}
```
All actual transitions and acceptance counts in this construction are unsigned. The subtraction in (1) is performed on the returned integer. The layer count follows from the \(k\) first and \(k-1\) last checks. Direct listing of the affine rows takes \(O(D^2+kD)\) layers, with \(O(\log N)\) bits per name. The integer postprocessing has polynomial bit cost.

If both early outcomes are allowed, even the strict comparison with one half decides Clique. Introduce one independent fair bit \(h\). At a failed check, query \(h\) in that same layer and immediately return its value. All inconsistent inputs now contribute exactly half, and all consistent inputs retain their original terminal answer. The program has \(N+1\) inputs, the same \(2k-1\) exceptional layers, and acceptance
```math
 \tfrac12+2^{D+m-N-1}\#\mathrm{cliques}.
```
In particular the no-clique case reaches the threshold exactly. The single shared bit suffices because each failing trajectory takes just one early exit.

## A positive common bias with \(k-1\) exceptional layers

First, a parsimonious control uses the original vertex indicators as addresses. Check each color for nonemptiness. Then for each pair \(i<j\) address the first part's selected vertex and return the parity of adjacent selected vertices in part \(j\). Take the last comparison as the final output. There are \(k+m-1\) exceptional layers. At total Hamming weight \(k\) every part is a singleton, so the number accepted on that layer is exactly the clique count.

For a linear layer bound, use the mask addresses above. Additionally include a bit \(a_i\) as part of each address label in the interior colors \(0<i<k-1\). The first and last colors have no such bit. In each interior part check \(r_i=a_i\) at the first address. In part zero check \(r_0=\bigoplus a\), where the XOR runs over selected interior addresses with bit one. Each is a first-address affine test with zero default. Follow it by one early reject. End with a strict OR on the last part to check nonemptiness. These are \(k-1\) exceptional layers.

At weight \(k\) all colors are singletons. On each tuple of vertices and masks the interior bits are uniquely determined. The part-zero test accepts precisely when the sum of masked nonedges is even. Writing \(T=\prod_i|V_i|\), the number accepted at weight \(k\) is
```math
 c_k=2^{m-1}(T+\#\mathrm{cliques}).
```
This follows because every nonclique accepts exactly half its masks. For \(N'\) names choose \(B=2^{N'+1}\) and evaluate every coordinate at \(1/(B+1)\). Multiplication by \((B+1)^{N'}\) gives the integer \(\sum_j c_j B^{N'-j}\). All digits are below \(B\); the base-\(B\) digit at position \(N'-k\) is \(c_k\). The input and exact answer have polynomial bit length. The biased construction also works for \(k=2\) with no interior colors.

## Complexity consequence and accuracy

An \(f(b)L^{O(1)}\)-time exact evaluator, for description length \(L\), gives a fixed-parameter algorithm for counting multicolored cliques. Turning an ordinary graph into \(k\) partite copies with only distinct adjacent originals connected recovers its \(k\)-clique count after division by \(k!\). The same reduction with an \(f(b)L^{o(b)}\)-time deterministic evaluator gives \(g(k)n^{o(k)}\)-time Clique, which contradicts the Exponential Time Hypothesis. One way to see the exponent transfer from sparse 3-SAT to Clique is to group \(O(n)\) clauses into \(k\) sets, enumerate satisfying assignments on the variables in each set, and join consistent pairs across sets. The resulting part size is \(2^{O(n/k)}\). For any prescribed exponential-rate improvement choose a sufficiently large fixed \(k\); the \(k\)-only overhead is then constant. The sparsification lemma connects this formulation to ETH. [Clique lower bounds](https://www.cs.lafayette.edu/~gexia/research/jcss72_8.pdf) · [Impagliazzo, Paturi and Zane, sparsification](https://doi.org/10.1006/jcss.2001.1774)

Equation (1) concerns exact evaluation. At the fair point ordinary independent Boolean trials estimate acceptance to constant additive accuracy in constant sample count. Correct rounding of (1) requires additive error strictly below \(2^{D+m-N-2}\) in the returned probability, which can be exponentially small. The ETH consequence concerns deterministic running time. The reduction itself makes no computational assumption and yields no separation of ordinary polynomial-time classes. [Direct and compiled controls](../experiments/check_clique_counts_with_early_exit_layers.py)
