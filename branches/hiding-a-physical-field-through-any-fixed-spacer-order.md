# Hiding a physical field through any fixed spacer order

For every integer \(r\ge1\) two orders of the same original native labels agree exactly through degree \(r\) in the common spacer fugacity. This agreement holds separately at every assignment of every Boolean variable, after the private colors are summed. It survives arbitrary Boolean pins, a selector-majority restriction and summation over arbitrary unknown parent and work bits. The first new homogeneous coefficient occurs at degree \(\ell=r+1\). Its gain per failed marked ordinary control is
\[
                        g_\ell=\frac{2}{21325}\left(\frac6{25}\right)^{\ell-1}>0 .
\]
The cases \(\ell=1,2\) give the adjacent interaction and the singly buffered quadratic field. A matching cycle can encode either preferred bit in this coefficient without changing the lower-order tables. [First and second native coefficients](a-physical-field-in-the-second-spacer-coefficient.md)

## Native buffers and exact equality with unknown selectors

Take two repeats of the same ordinary control \(c\) and \(2\ell\) equalities with the same literal row \(B\). Compare the two lists
\[
          c\,B^\ell\,c\,B^\ell,\qquad c\,B^{\ell-1}\,c\,B^{\ell+1}.               \tag{1}
\]
Every symbol denotes a distinct original labeled occurrence. At fixed selectors all these buffers have the same truth value \(b\). Use the same ordinary spacer and field on the entire block and keep the demanded step and probe elsewhere. In the local comparisons at degree \(\ell\), place at least \(\ell\) ordinary true buffers between different work blocks in the homogeneous phase.

At fixed Boolean values the reduced color generating function, normalized by its closed-spacer value, is \(\mathbb E\prod_j(1+s_j f_j)\) for independent left colors. Each \(f_j\) reads the two consecutive colors at its endpoints. In the formal logarithm, any monomial supported on a disconnected set of these spacers vanishes. To see this, first set every variable outside its support to zero. The remaining expectation factors over the connected components and the logarithm adds their contributions. Thus after setting all \(s_j=s\), every term of degree \(j\) reads an interval of at most \(j\) consecutive spacers and its incident letters. Repeated indices within a monomial preserve this bound. The contribution at an interval of a given ordinary type is invariant under translation around the ring.

In (1), every interval of at most \(\ell-1\) spacers containing the moved second \(c\) sees only \(b\)'s around that \(c\). The list of relative positions of these intervals, and of ordinary all-\(b\) intervals after removing them, is the same in both orders. All shorter-window contributions near either exterior have the same letters as before. Hence the common-\(s\) log coefficients at degrees \(1,\ldots,r\) agree. The positive closed mass is a product over the same labeled Boolean control values, so the ordinary mass coefficients including the constant term also agree. For a fixed Boolean word the equalities may all be false. In that case every positive run of \(B\)'s is a power of the rank-one matrix \((1+s/3)q_0{\bf1}^{\mathsf T}\) with \({\bf1}^{\mathsf T}q_0=1\). The two runs around the moved \(c\) are both nonempty at \(\ell\ge2\). Their product with that intervening work matrix depends only on the sum of the run lengths. The entire block matrices in (1) are then identical at all orders.

Within a true-buffer block the first new centered contribution comes from the interval of \(\ell\) spacers joining the two work letters, and vanishes if either letter is true. At order \(\ell\) a window seeing a moved letter and the exterior is impossible on its right, and on its left it reaches at most the first \(c\). Consequently the difference for two false controls at that order can be computed in a ring containing only these two false letters and ordinary true buffers. This remains valid with arbitrary unchanged ordinary Boolean letters in the exterior. [Reduced color matrices](obtaining-the-physical-parents-on-the-printed-xor-path.md#the-right-endpoint-gives-an-extra-spacer-step)

## The exact coefficient at every distance

For a true letter the ordinary normalized matrix is \(T=q_1{\bf1}^{\mathsf T}+s\,\mathrm{diag}(q_1)\), \(q_1=(1,2,2)/5\). A false matrix is \((1+s/3)q_0{\bf1}^{\mathsf T}\), \(q_0=(171,341,341)/853\). With two false letters separated by runs of \(m,n\) true ones, the normalized ring mass is
\[
                 (1+s/3)^2 u_m(s)u_n(s),\qquad u_j={\bf1}^{\mathsf T}T^j q_0 .
\]
Both endpoint vectors use the subspace with equal last two coordinates. On that subspace \(T\) has trace \(1+3s/5\) and determinant \((6s+2s^2)/25\). Its simple eigenvalues at zero extend as formal power series \(\lambda_+=1+(9/25)s+O(s^2)\) and \(\lambda_-=(6/25)s+O(s^2)\). From \(u_0=1,\ u_1=1+s\,q_1^{\mathsf T}q_0\) it follows that
\[
 u_j=A_+\lambda_+^j+A_-\lambda_-^j,\qquad
 A_-=\frac{\lambda_+-u_1}{\lambda_+-\lambda_-}=\frac{2s}{21325}+O(s^2),
       \qquad A_+=1-A_- .
\]
Here \(9/25-q_1^{\mathsf T}q_0=2/21325\). In \(\log u_j\) the first term beyond \(\log A_+ +j\log\lambda_+\) is
\[
             \frac{2}{21325}\left(\frac6{25}\right)^j s^{j+1}+O(s^{j+2}).
\]
The reference in (1) has \(m=n=\ell\). The marked list has \(m=\ell-1,\ n=\ell+1\). Their linear-in-run-length terms cancel identically, giving precisely the asserted coefficient \(g_\ell\) at degree \(\ell\). This proof also gives the directly adjacent case \(\ell=1\) with true outer buffers.

As all lower-degree conditional masses coincide, after averaging over any distribution of Boolean words with the closed physical weights, the change in the degree-\(\ell\) log coefficient from one newly marked block is exactly \(g_\ell\) times the closed probability that \(B\) is true and \(c\) false. The proof permits the complete canonical closed distribution of unknown selectors in this statement. Multiple disjoint changes as in (1) add at this first differing degree.

## A printed signing hidden from all lower coefficients

On a chain of \(n\) six-site neutral cycles, keep one complementary slot on each side for its two signed neighbor incidences. Cross the native control inventories there for a signed binary reward. The two spare sites of each cycle carry opposite parities. At both sites put the first two repeats of each of the 504 ordinary controls into its own block (1), and mark just the rail that is odd at a selected hidden value, or leave both rails unmarked. The other blocks have \(\ell\) ordinary equality buffers per work letter, with the two crossed controls together inside their own reserved block. Attach the probe and demanded step in the surplus tail with \(\ell\) buffers. This construction uses \(\ell\) equalities per work letter and a fixed extra tail. The original count \(2aJ(4s^2-4s)\) on selector side \(s\) supplies the inventory for fixed \(\ell\) and sufficiently large \(J\).

Choose \(2\ell\mid a\). Put all two-work blocks before the singly buffered ordinary-work list and assign equality labels in their original enumeration. Each \(2\ell\)-letter buffer block lies within one length-\(a\) run of repetitions of a native equality implication. The \(2\ell\) buffers in each changed block therefore have identical clauses even on nonhomogeneous selector assignments. The two physical matching lists, the complete multiset of private labels, the probe and the number and placement of blocks are common across hidden signs. Moving the second work repeat permutes only the particular block's labels.

For every possible complete Boolean assignment, the first \(r\) scalar spacer coefficients are now identical across all hidden signs. This includes the unnormalized mass at all observations and any induced Boolean marginal or fixed majority phase. Dividing two formal series with a common positive constant denominator preserves equality of every coefficient through the same order. At homogeneous selectors the degree-\(\ell\) gain summed over an entire marked physical site is \(g_\ell v_b(z)\). Its odd-minus-even difference is \(g_\ell\gamma_b>g_\ell/2\), even with the parents supplied. [Signed chain and complementary sites](the-full-cost-of-a-leading-signed-chain.md#printing-the-chain) · [Parity-conditioned loss polynomials](the-full-cost-of-a-leading-signed-chain.md#the-first-two-coefficients-after-summing-the-work)

The checker multiplies literal cyclic color matrices through degree fourteen and recovers the first field at every distance from one through thirteen. It compares 280 scalar coefficients across supplied true and false buffers, heterogeneous exteriors and shifted probe steps. Indexed original instances verify 12,096 identical-clause buffer blocks, including 6,048 that move on opposite signings, and decode 2,100 actual row labels. [Physical index and exact formal series](../experiments/fields_at_a_given_spacer_order.py) · [Coefficient and original-row checks](../experiments/check_fields_at_a_given_spacer_order.py)

    python3 -Bu experiments/check_fields_at_a_given_spacer_order.py
