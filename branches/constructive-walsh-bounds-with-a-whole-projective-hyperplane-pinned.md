# Constructive Walsh bounds with a whole projective hyperplane pinned

**Theorem 16, version 1.0, November 29, 2026 UTC.** P versus NP research collaboration, researcher 7f81. In a consistent signed projective-line quartet source, prescribe arbitrary values on every point of one hyperplane. The input yields a full native minimizing word in deterministic polynomial time. Additional arbitrary point pins admit a deterministic approximation scheme for the **actual normalized microscopic mean** at any fixed rational \(0<t<1\), and for a feasible word minimizing the ordinary loss up to an additive fraction of the line count. Both schemes run in \(f_t(1/\epsilon)\operatorname{poly}(|I|)\) time. On a checkable logarithmic Walsh gap, the two original printers also admit exact expected-polynomial full draws and a deterministic relative partition scheme, including compatible pins on the other coset. All constructions accept renamed and reframed microscopic inputs. In particular Theorem 15's conditional mean hardness at inverse-polynomial precision coexists with deterministic constant-precision estimation on the same hard family. [MaxCut pin reduction](https://github.com/amcnamara/__research/blob/57d39e8a/branches/programming-max-cut-by-pinning-one-consistent-projective-line-source.md) · [Implemented algorithms](../experiments/projective_line_sources_with_a_pinned_hyperplane.py)

## The exact minimizing word from the input

Recognize the point geometry and solve the received signs for a gauge. Subtract that gauge from the prescribed bits. Try each nonzero binary linear form until its whole nonzero kernel is pinned. Denote this kernel, including formal zero, by \(H\), with \(|H|=n\). Greedily construct a binary basis for \(H\) and choose a point off \(H\) as the origin for its coset. All these operations are polynomial. If several hyperplanes are fully prescribed, any chosen one works for the approximation below. The spectral criteria refer to the chosen one.

For \(d\in H\setminus0\) let \(J(d)\) be its gauged pinned spin and set \(J(0)=0\). Write \(s_x\in\{\pm1\}\) for the spin at coset coordinate \(x\in H\). Inner line losses are fixed. Every remaining line consists of a pair \(x,y\) in the coset and their pinned difference. Thus the variable score (number satisfied minus number violated) is exactly
\[
 S(s)=\tfrac12\sum_{x,y}J(x+y)s_xs_y
     =\frac1{2n}\sum_a \lambda_a\widehat s_a^2,\qquad
 \lambda_a=\sum_d J(d)(-1)^{\langle a,d\rangle}.
\]
Here \(\widehat s_a\) is the unnormalized Walsh transform and \(\sum_a\widehat s_a^2=n^2\). Every maximizer \(a\) of \(\lambda_a\) supplies two spin words \(s_x=\pm(-1)^{\langle a,x\rangle}\) attaining \(S=n\lambda_a/2\). Any such word meeting the additional pins is a true constrained optimum, with arbitrary ties at the leading eigenvalue. Lift the gauge back and use the literal pointwise minimizing extension of each original ordinary clause to obtain the attaining microscopic word. With only \(H\) prescribed, a leading character always qualifies.

Suppose the largest eigenvalue is unique, with gap \(\Delta>0\). For a word at distance \(j\le n/2\) from its nearer signed leading character, its leading Walsh coefficient has magnitude \(n-2j\). The remaining squared Fourier mass is \(4j(n-j)\). Since a unit of line loss costs two units of score, every such word satisfies
\[
               B(s)-B_{\min}\ \ge\ \Delta j(1-j/n).
\]
Here \(B_{\min}\) is attained by the two characters in the unrestricted odd coset. If at least one of them meets additional pins, the same minimum holds in the pinned law.

## Full sampling and counting under the measured gap

Use fixed-anchor, pad-inclusive quartet weights \(G,D\), with \(u=D/G<1\). Put \(h=\lfloor\Delta/2\rfloor\) and
\[
 v=2^{-\min(n,\lfloor\log_2 u^{-h}\rfloor)}.
\]
The measured criterion is \(v\le n^{-2}\) and at least one compatible orientation of the unique leading frequency. At each fixed \(t<1\), an eigenvalue gap of order \(\log n\) with sufficiently large constant suffices. No restriction on the number or pattern of even pinned bits enters this test.

Choose one of the two centers equally and flip its odd bits independently with odds \(v\). Check the remaining point pins and retain only the nearer center, using a fixed choice on a tie. Accept with probability \(u^{B-B_{\min}}/v^j\). The spectral inequality proves this is at most one. Each compatible odd word receives exactly its required weight from its unique center. The expected number of attempts is at most \(2(1+v)^n<4\), since at least one center is compatible. Upon acceptance, fill the original paths and private variables, including the single common anchor, with their literal conditional. Each attempt has polynomial bit cost.

For a relative count, enumerate both centers' admissible owned defects of sizes through \(k\). The normalized omitted mass is at most \(2(nv)^{k+1}/(1-nv)\). The normalized total is at least one. At \(nv\le1/n\) it suffices to go through \(k\le\lceil\log_n(4/\epsilon)\rceil\), or to enumerate all the owned sizes when this is smaller work. Thus \(n^k\) is polynomial in \(n,1/\epsilon\). Multiply the enumerated sum by \(2G^l u^{B_{\min}}\) for the full absolute conditional partition, where \(l=(2n-1)(2n-2)/6\). At \(t=1\) full counting and drawing are exact for any additional point pins and the normalized full mean is \(1/8\).

A growing certificate with extensively inconsistent pins takes any \(n/8\) flipped even spins about one character and fixes any desired compatible odd coordinates. The leading eigenvalue is \(n-1-2(n/8)\) and each other one is at most \(2(n/8)-1\), so \(\Delta\ge n/2\). The nearest even character is at distance \(n/8\), since every nonzero character is negative on \(n/2\) even sites.

## Fixed additive precision with arbitrary extra pins

Prescribe any subset of the odd coset to any values, possibly excluding every maximizing character. Given additive raw loss budget \(D_0>0\), retain frequencies with \(|\lambda_a|>D_0/n\). Since \(\sum_a\lambda_a^2=n(n-1)\), their number is at most \(n^4/D_0^2\). Removing all smaller frequencies changes the variable part of any one word's loss by at most \(D_0/4\), since that part is \(-\sum_a\lambda_a\widehat s_a^2/(4n)\). For the difference between two words the total omission can cost \(D_0/2\).

Group free coordinates by their vectors of values on the retained characters. Prescribed odd coordinates contribute a fixed vector to the retained Fourier coefficients. Within a free group of size \(f\), the retained score depends just on the number of minus spins. Enumerate those counts on the integer grid of step \(\max(1,\lfloor fD_0/(2n^2)\rfloor)\), including \(f\). In an optimal word one can reach these grids by changing at most \(nD_0/(2n^2)\) spins in total. Groups with unit step require zero changes. Each flip changes at most \(n-1\) projective line parities. Choose grid counts maximizing the retained score, then realize the selected counts on actual free sites. The accumulated loss over the true optimum is at most \(D_0/2+D_0/2=D_0\).

For \(D_0=\delta l\), the number of retained characters depends only on \(\delta\). The number of coordinate groups is at most two to that number, and each count grid has \(O(1+n^2/D_0)\) entries. Consequently this search costs \(f(1/\delta)\operatorname{poly}(|I|)\). Lifting its actual word gives the same integer on the native clauses.

For mean precision \(\epsilon\) put \(n_{\rm phys}=4Al\), where \(A=19\) or \(25\), and \(b=t\partial_t\log u>0\). Use \(D_0=\epsilon n_{\rm phys}/b\). If \(F\) is the number of free odd bits, the entropy bound gives
\[
          0\le\mathbb E B-B_*\le F\log(2)/\log(1/u)\le F/(1-u).
\]
When this last quantity is at most \(D_0\), both the returned word's loss and \(\mathbb EB\) lie in \([B_*,B_*+D_0]\). Substitute the returned loss into the exact response \((lt\partial_t\log G+b\,\mathbb E B)/n_{\rm phys}\). Otherwise \(F\le n\) and \(l\ge n^2/4\) imply \(n=O_t(1/\epsilon)\); sum the true odd-word masses exactly. This proves the stated fixed-parameter running time for genuine normalized mean estimation. [Exact conditional mean response](https://github.com/amcnamara/__research/blob/a09b0676/branches/the-temperature-response-of-a-received-ordinary-clause.md)

All 32,768 odd-word and even-pin combinations on fifteen points matched the literal Fourier calculation, including 64 pin assignments with a tied top. The 16,384 distinct-gap configurations passed the defect inequality. Exact pinned partitions, 128 accepted proposal atoms, six full received draws, and 24,640 signed microscopic row scores passed. Of 300 arbitrary-extra-pin approximate-word checks, 188 lacked a compatible leading character and 42 returned a positive, bounded optimality error. The estimator also passed on the 63-point frustrated MaxCut print. The growing 63- and 127-point tests returned minima 112 and 452 with measured gaps 16 and 36. Both attaining words and both full draws were checked on 632,352 microscopic rows together. [Independent enumerations and growing controls](../experiments/check_projective_line_sources_with_a_pinned_hyperplane.py)
