# A four-percent SAT word under the fixed majority rainbow promise

Given proper signed ternary OR clauses with five occurrences of every variable, first switch each variable so its majority literal is positive. Suppose there exist phases in the three-element cyclic group such that a positive literal displays its variable's phase and a negative literal displays that phase minus one, and every row displays three different colors. A deterministic polynomial-time receiver returns a Boolean word of strict ordinary loss below 4 percent. It uses the numbered signed clauses alone. Exact Boolean search on this promise is NP-hard. An existing, more general algorithm for arbitrary independent color orientations already guarantees an ideal loss of at most 0.043869915 per clause and finite passage at one sixteenth. The fixed orientation supplies the stronger pair inequalities below. [Exact-five fixed-gauge construction](fixed-majority-gauge-rainbow-sat-at-exactly-five-occurrences.md) · [Arbitrary-orientation SAT receiver](a-passing-sat-word-without-the-promised-literal-colors.md)

## Constraints available from the signs

Represent the three possible raw phases by a unit equilateral triangle centered at the origin. Introduce a real unit Gram for the variables, use its vectors for positive literals, and negate them for negative literals. For each equal-sign pair in a row, constrain its signed inner product to be at most −1/2. For each mixed row also constrain the sum of the two opposite-sign inner products to be at most −1/2. The equilateral representation meets every constraint at equality. In a mixed row the two like literals have distinct raw phases. If both are positive, the negative literal displays the remaining color, and its raw phase is that color plus one. If both are negative, the positive literal displays the remaining shifted color, which is one of their two raw phases. The cross inner products are therefore −1 and 1/2 in some order. The receiver builds these linear inequalities directly from the signs.

For correlations \(a,b,c\) on a Gaussian signed triple the probability of the all-false corner is \(1/8+(\arcsin a+\arcsin b+\arcsin c)/(4\pi)\). Indeed, expand the product of three sign indicators. The odd moments vanish and the pair signs have correlation \(2\arcsin(a)/\pi\). The formula extends to singular Grams by continuity. A unanimous-sign row has zero corner probability. On a mixed row write \(a\) for the like pair and \(S=b+c\) for the other two. For a fixed negative \(S\), the sum \(\arcsin(S/2-t)+\arcsin(S/2+t)\) decreases for \(t\ge0\) in its domain, since the derivative of arcsine increases with absolute value. Thus the all-false price of a mixed row is at most

\[
\beta=\tfrac1{12}-\frac{\arcsin(1/4)}{2\pi}
      =0.0431180217\ldots.
\]

This local Gaussian bound is attained. For a row with signs \((+,+,-)\) average the two honest unit Grams of the raw phases \((0,1,0)\) and \((0,1,1)\). The resulting signed correlations are \((-1/2,-1/4,-1/4)\) and the determinant is \(9/16\).

Let \(q\) be the fraction of normalized rows with unanimous sign. Score both constant normalized words. Their losses sum to \(qm\). The ideal Gaussian yields loss at most \(\beta(1-q)m\) in expectation. Their lower envelope has its maximum at \(q=2\beta/(1+2\beta)\), giving

\[
\min\{q/2,\beta(1-q)\}\le
   \beta/(1+2\beta)=0.0396948913\ldots.
\]

## Finite deterministic output

The receiver scores the two constants first. If neither passes 1/25, then \(q\ge2/25\). A positive rational arcsine series with remainder at most 16/15 of its next term, together with the Machin series for π, encloses \(\beta\) in \((0.04311802,0.04311803)\). For its upper endpoint \(b\) use \(\gamma=(1/25-(1-q)b)/2>0\). The worst case here has a positive instance-independent margin. Run the existing rational unit Gram projections for the new halfspaces, with violation tolerance \(e=(\gamma/16)^2\). Each off-diagonal normal has squared norm at most two. The original distance decrease, lattice precision, positive-pivot separation and polynomial cutoff apply. After adding \(eI\) and normalizing, each like dot and each cross sum is at most \(-1/2+2e\). [Finite Gram, integer factors and Gaussian quantiles](uncanceled-cubic-mass-at-the-original-signed-clause-verifier.md)

At these upper endpoints the arcsine derivative is below two on the intervals from −1/2 to \(-1/2+2e\) and from −1/4 to \(-1/4+e\). The equal-cross-sum bound still applies since the sum remains negative. Increasing a unanimous-row price costs at most \(12e/(4\pi)\) and increasing a mixed-row price costs at most \(8e/(4\pi)\). In either case the increase is below \(2e\). Use the inherited integer-factor precision of \(\lceil32n/\gamma\rceil\) and a one-dimensional quantile grid of size \(J\ge256n/\gamma\). Integer factor rounding changes the Gaussian sign of each variable with probability at most \(\gamma/32\). For a fixed triple, the event that its literals are monochromatic is a union of at most two intervals in each normal coordinate conditional on the others. Replacing all coordinates by the finite law changes that probability by at most \(32n/J\). These estimates also handle deterministic ties of the rounded normal.

A word and its Boolean complement have total OR loss exactly the number of monochromatic rows. The continuous monochromatic price is twice the continuous all-false price. The deterministic receiver minimizes the conditional expectation of finite monochromatic loss one normal coordinate at a time using the existing tables of three integer projections. The cheaper orientation has loss fraction at most \((1-q)b+2e+3\gamma/64+\gamma/16<1/25\). Undo the observed sign switches. Each returned bit is an assignment to the original numbered variable and the final word is scored. The same proof gives any fixed rational target strictly above the displayed lower-envelope maximum by tightening precision if necessary. [Input-only receiver](../experiments/rounding_fixed_majority_phase_sat_by_signed_pair_correlations.py)

## Signed controls

The checker tests all 48 signed local rainbow assignments and the tight direct-sum Gram. Four positive triples on four names admit a not-all-equal word, whereas their six like-pair constraints would make the squared norm of the vector sum at most −2. This distinguishes the two Gram feasibility conditions.

On a ten-clause exact-five source with six variables the two constants lose two and six clauses. The new receiver builds fourteen constraints and produces 001111. The arbitrary-orientation receiver with its recorded finite draw produces 110001. Both words have zero loss. The test also switches variable signs, assigns nonconsecutive names and reverses the row and slot orders, then scores complete private extensions of both acquired words on each 190- and 250-clause native print. The loss bound applies at the input where the phase promise is imposed. Construction of a passing word on every YES source in the project's full SAT gap remains open. [Literal checker and complete native scores](../experiments/check_pair_correlations_of_the_fixed_majority_rainbow_gauge.py)
