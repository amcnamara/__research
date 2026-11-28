# Smaller pairwise mixtures for products of positive triples

For a product \(P=\bigotimes_{i=1}^r p_i\) of positive binary triple laws let \(d_i\) be the absolute log ratio of the products of the four even and four odd atom probabilities. There exists a mixture of at most
\[
                O\!\left(r\prod_{i=1}^r\frac{4-e^{-d_i}}3\right)
\]
strictly positive pairwise Gibbs laws with \(C(P,Q)=\sum_x P(x)^2/Q(x)\le2\). All constants in the component count are universal. In particular \(O(r(4/3)^r)\) components suffice even when the tables and atom floors vary with \(r\). The factor \((4-e^{-d})/3\) is the exact infimum of a one-triple envelope defined below. The optimal exponential rate for unrestricted mixtures on many triples remains open. [Exponential lower bound and previous construction](four-coupled-words-for-dense-pairwise-mixtures.md) · [Exact optimum with a single pairwise law](optimal-pairwise-moment-on-triple-products.md)

## The sharp envelope for a single triple

Suppress the block index. If needed, flip the first bit so that the product of the four even probabilities is at least the odd product. Write \(t=e^{-d}\), the odd product divided by the even one. A pairwise law with positive probabilities has equal even and odd products, since this is the condition that the cubic coefficient of its log density vanishes.

Consider any decomposition \(p=\sum_j v_j\), where each nonzero submeasure \(v_j\) is proportional to a pairwise law. Its envelope is
\[
           B=\sum_j b_j,\qquad b_j=\max_x v_j(x)/p(x).
\]
This number measures how large an individual sample can be, relative to \(p\), when sampling the labels with probabilities \(b_j/B\). The sharp lower bound holds also for limits of positive pairwise laws. To see it, set \(u_j(x)=v_j(x)/(b_jp(x))\in[0,1]\). Each table satisfies
\[
                   \prod_{\rm even}u_j=t\prod_{\rm odd}u_j .
\]
For four numbers in \([0,1]\) their sum is at most three plus their product, by the union bound for four independent Bernoulli variables. For any fixed odd word \(o\) this gives
\[
                  \sum_{\rm even} u_j\le3+t\,u_j(o).
\]
Multiply by \(b_j\) and sum in \(j\). The decomposition gives value one at every atom after dividing by \(p\), so \(4\le3B+t\).

Here is a strictly positive decomposition approaching equality. Use a parameter \(0<a\le1/2\). For each even word \(e\) and each \(z\in\{1,a\}\), define a function \(u_{e,z}\) with values \(tz^4\) on \(e\), one on the other three even words, and \(z\) on all odd words. Each \(p u_{e,z}\) has equal parity products and can be normalized to a positive pairwise law. Write
\[
 S=a+a^2+a^3,\qquad L=\frac{1-t}{(1-a)(3-tS)},\qquad H=1-aL .
\]
Assign submeasures \(Hp u_{e,1}/4\) and \(Lp u_{e,a}/4\) to the eight labels. The coefficients are nonnegative, with \(H>0\), since \(3-tS\ge3-7/8>2\) and \(a\le1/2\). Omit zero-weight labels. On an odd atom their sum divided by \(p\) is \(H+aL=1\). On an even atom it is \([(3+t)H+(3+ta^4)L]/4=1\), using \((3+ta^4)-a(3+t)=(1-a)(3-tS)\). Every profile achieves one, so the envelope is
\[
          B_a=H+L=1+\frac{1-t}{3-tS}
                  \ \longrightarrow\ B_*=\frac{4-t}{3}.
\]
At \(a=0\) the same construction attains \(B_*\) in the closure of the pairwise family. For \(0<t<1\) every strictly positive decomposition has \(B>B_*\). Equality would require \(\prod_{\rm odd}u_j=u_j(o)\) for every odd \(o\) and every retained label. Positivity then forces all four odd entries to equal one, so their decomposition gives \(B=1\), contradicting \(B_*>1\). At \(t=1\) a single pairwise law attains one. The construction uses only rational operations for rational \(p,a\), since \(t\) is a ratio of products of atoms.

The envelope also tensorizes when every component factors over the given triples, even if its labels are correlated across them. On block \(i\) use the linear functional \(F_i(f)=(\sum_{\rm even} f-t_i f(o_i))/3\), with one fixed odd word \(o_i\) in the oriented coordinates. The preceding bound gives \(F_i(f)\le\max f\) for any local chart ratio \(f=v/p_i\), and nonnegativity gives \(F_i(f)\ge-t_i\max f/3\). Thus \(|F_i(f)|\le\max f\). For a product component its global ratio factors, and the absolute value of \(\bigotimes_iF_i\) on that ratio is at most its maximum. Summing over any exact decomposition and applying the functional to the constant one gives \(B\ge\prod_i(4-t_i)/3\). The independent local decompositions approach equality. This tensor lower bound concerns the envelope of exact decompositions into block products. The component count for bounded second moment is a separate optimization.

## Sampling a finite menu and normalizing its weights

Choose \(a=1/(2r)\) in every triple. For \(a\le1/2\),
\[
  0\le B_a-B_*=\frac{(1-t)tS}{3(3-tS)}\le a .
\]
As \(B_*\ge1\), the product \(M=\prod_i B_{a,i}\) is at most \(e^{1/2}\prod_i B_{*,i}\). For each candidate component draw independent local labels \(j_i\) with probabilities \(\rho_i(j)=b_{ij}/B_{a,i}\). Use the random submeasure
\[
                   V(x)=\prod_i \frac{v_{ij_i}(x_i)}{\rho_i(j_i)} .
\]
Its expectation is \(P(x)\), and \(0<V(x)/P(x)\le M\) for every word. Its normalized law is a product of positive pairwise triple laws, so it belongs to the allowed class.

Draw \(N=\lceil48M(r\log 8+\log 4)\rceil\) components independently and let \(\bar V\) be their average. For a fixed word the multiplicative Chernoff bound on independent \([0,1]\) variables, applied to \(V(x)/(MP(x))\) with relative error \(1/4\), bounds the probability of failure by \(2e^{-N/(48M)}\). Taking a union bound over \(8^r\) words gives probability at least \(1/2\) that every ratio \(\bar V(x)/P(x)\) lies in \([3/4,5/4]\). On that event the total mass of \(\bar V\) lies in the same interval. Normalize it, assigning each sampled law weight proportional to the total mass of its submeasure \(V\). The resulting mixture dominates \(3P/5\) pointwise and hence has \(C(P,Q)\le5/3\).

The sparse mixture is for the supplied triple product. The four-sample lower bound still gives an exponential number of components when the atom floors and contrasts are uniformly positive. On the physical target the conditional law is compared to the product in one direction, which gives the lower bound there. An upper bound for its exterior and completion requires additional information. [Physical comparison](four-coupled-words-for-dense-pairwise-mixtures.md#transfer-on-the-original-physical-layout) · [Exact envelope and sampling checks](../experiments/pairwise_menus_for_positive_triples.py)

For weak contrasts there is also a simple criterion for using a single component. In the scalar optimum, \(Z_i=\sum_xp_i(x)\cosh a_x\) with \(a_x\ge0\) and \(\sum_xa_x=d_i\). Thus \(2\log Z_i\le2\log\cosh d_i\le d_i^2\), using \(\tanh d\le d\) for \(d\ge0\). At a common positive atom floor \(s\), the same calculation from below gives \(Z_i\ge1+s d_i^2/16\). Each \(d_i\le4\log(1/s)\), so \(\log C_{\min}\) is bounded above and below by positive constants depending only on \(s\) times \(\sum_i d_i^2\). In particular polynomial single-component cost on these product families is equivalent to \(\sum_i d_i^2=O(\log r)\). [Scalar optimum](optimal-pairwise-moment-on-triple-products.md#the-eight-atom-calculation)
