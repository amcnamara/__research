# A cold partition estimate with shared private junctions

At the fixed clause activity \(t=2^{-256}\), a planar retained spin graph can carry a second, arbitrary graph on the private bits. For the packet costs below, the printed formula has a deterministic polynomial-time estimate of \(\log_2 Z\) inside the original \(6m\)-bit decision allowance whenever at least three quarters of the packets have thirteen rows. The algorithm also gives a checkable error on every mixture. It reads a supplied decomposition and checks its clauses. Private degree, crossings, and the number of independent private cycles do not enter the time exponent.

## Printed input and target

Let \(p\ge1\) packets mark distinct retained pairs, and let \(b_e\) be the XOR of the two bits of pair \(e\). At fixed \(b_e\), two distinct private sites \(i,j\), and a fresh private helper \(z_e\), the exact loss of a packet must be
\[
 (w_e+b_e)\big([h_i\ne a_e]+[h_j\ne c_e]\big)
    +[(h_i,h_j,z_e)=u_e].
\]
Here \(w_e=1\) for thirteen proper ternary clauses, \(w_e=0\) for five, and the literal rows determine both preferences and the forbidden private triple \(u_e\). Enumerating the 32 assignments checks this identity. The private sites may repeat across packets, including parallel links. The helpers occur once as packet variables and do not occur elsewhere. The retained loss has only constant, unary and pair Walsh coefficients. Check planarity after adding the common field vertex for unary terms and all marked pairs. A mark may have zero prior coupling. No planarity check involves the private sites.

Count all original words with weight \(t^{\rm loss}\), including retained free bits and private helpers. The older two-stage rational fit traces an ordered private cycle. Here one junction may touch all \(p\) packets and no traversal order is supplied. [Cycle implementation at the opening cutoff](../experiments/hidden_state_strips_on_ordered_clause_faces.py)

## Eliminating one site with a uniform error bound

At a fixed retained word, write \(E_0,E_1\) for the endpoint losses at a given site when it takes value 0 or 1. Both are affine in the incident \(b_e\). The exact minimum contribution is
\[
 m_i=(E_0+E_1-|D|)/2,\qquad D=E_0-E_1.
\]
Minimizing these terms separately gives the **exact** private minimum \(M=\sum_i m_i\). Every helper can avoid its single forbidden triple at the same time. With \(v\) distinct private state bits, the conditional private log partition is in
\[
 [-256 M,\;-256 M+v+p].
\]

Bound \(D\) on the unrestricted cube of incident \(b_e\)'s by maximizing and minimizing each signed coefficient. At degree \(d\) this interval has length \(d\). When it lies on one side of zero, the fit is exact. Otherwise let its ends be \(-L,R\). The chord of \(|D|\) through those ends exceeds \(|D|\) most at zero, by \(2LR/(L+R)\). Lower the chord by half this amount. Substitution in \(m_i\) gives an affine approximation with absolute error at most
\[
 \delta_i=\frac{LR}{2(L+R)}\le\frac{d}{8}.
\]
This argument allows every feasible incidence pattern, including patterns correlated by the retained planar core. For the balanced interval with attainable endpoints and zero, the midpoint-versus-endpoints comparison gives the same lower bound for any line in \(D\).

Sum the affine functions, multiply by \(-256\), and add \((v+p)/2\). Round the aggregate constant and each aggregate edge coefficient to the nearest integer. The sum \(r\) of their absolute rounding errors is at most \((p+1)/2\). At **every** retained word the resulting integer \(S\) estimates the conditional private log partition with error at most
\[
 B=256\sum_i\delta_i+(v+p)/2+r .
\]
The fitted weight \(2^S\) is a dyadic scalar times one rational weight on each marked retained edge. Multiply these weights into the original retained model and compute its partition \(\widehat Z\) by a planar Ising Pfaffian, retaining the scalar and dividing out the duplicated field orientation if an anchor was used. Positive summation preserves the same bound for \(|\log_2 Z-\log_2\widehat Z|\). Computing the needed offsets uses only the incidence list. Rational coefficients before rounding have polynomial bit length, and the absolute rounded exponents have polynomial magnitude. The Pfaffian calculation uses polynomial bit time. [Implementation](../experiments/cold_shared_private_junctions.py) · [Schraudolph and Kamenetsky, exact planar inference](https://proceedings.neurips.cc/paper/2008/hash/816b112c6105b3ebd537828a39af4818-Abstract.html)

Since \(\sum_i d_i=2p\), the fitting charge is at most \(64p\) bits. If \(v\le2p-1\), the entropy and rounding together cost at most \(2p\). If \(v=2p\), every private site has a single incidence and its minimum is identically zero, making the fitting charge zero. Thus \(B\le66p\). With \(f\) five-row packets, the printed count is at least \(13p-8f\), so \(f\le p/4\) suffices for \(B\le6m\). Use the measured \(B\) for other mixtures. For a native YES source \(Z\ge1\). On a native NO with minimum at least \(m/16\) and at most \(3m\) named bits, \(Z\le2^{-13m}\). Comparing the center to \(2^{-13m/2}\) separates these promises. A multiplicative error exponential in \(p\) is allowed here. This calculation supplies neither relative counting at arbitrary precision nor a sampler.

## Native controls and limits

Four private links can join the same two degree-four sites. On the same retained four-cycle and the same 60 clause scopes, changing the endpoint preferences gives minima 0 and 4, with all 16,384 full words counted on each instance. The certified errors are 3 and 259 bits against a 360-bit budget. A mixed example switches its unique minimizing private pair when a single retained bit changes. Its bare 29-row certificate is \(524/3\) bits, just above the allowed 174. With two added retained rows, the same private switch occurs inside the allowance. A further literal check uses all nine edges of a private \(K_{3,3}\). [Reproducer](../experiments/check_cold_shared_private_junctions.py)

For an all-thirteen-row source, zero private loss at a fixed core word merely asks whether every site receives compatible signed requests. The extra content there is the log-partition estimate on all signs, including inconsistent requests. Five-row links can turn a request on or off using a retained difference. Nothing in the theorem finds the required decomposition in an arbitrary formula or proves a small measured error on arbitrary signed five-row networks.
