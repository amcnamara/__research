# How much can a quadratic description compress?

A quadratic Boolean phase on $d$ bits has an integer signed sum divisible by $2^{\lceil d/2\rceil}$. This limits attempts to rewrite a cubic interference experiment as a sum of easy quadratic experiments. The limit depends on the measured integer and the dimensions, so changing the names or the basis of the bits leaves it in force. Divisibility questions for polynomials over finite fields have a long history. [Quadratic elimination and divisibility](../PhysicalPnp/QuadraticPhaseCost.lean) · [Ax, 1964](https://www.math.mcgill.ca/goren/SeminarOnCohomology/Ax.pdf)

Suppose the original experiment has $N$ bits and its signed sum is $2^v$ times an odd integer. Give a proposed representation $a$ extra bits and allow an overall scale factor $2^b$ in the signed sum. If every quadratic piece retains at least $N+a-k$ free bits, then

$$
N+a \leq k+2(v+b).
$$

To see this, consider what happens if every piece retains at least $2(v+b)+1$ bits. Every contribution is then divisible by $2^{v+b+1}$, even after multiplication by an arbitrary integer weight. Their sum cannot equal the target, whose exact power of two is $2^{v+b}$. This argument allows pieces with different dimensions, positive and negative weights, any number of pieces, and arbitrary choices of coordinates. Fractional weights would require accounting for their denominators. [`dimension_bound`](../PhysicalPnp/PhaseCompression.lean)

## Applying the bound to an actual verifier

For a formula on $n$ declared variables with $R$ clause headers and literal occurrences, the compiler uses $N=n+2R+1$ bits. Its signed sum is $2^{R+1}$ times the number of models. If that number is $2^h$ times an odd integer, substitution gives $n+a\le k+2b+2h+1$. Preserving the mean sign corresponds to $b=a$, since each additional bit doubles the number of assignments. A representation with odd model count must therefore satisfy **$k+a\ge n-1$**. Here $n$ counts variables in the source formula. For the verifier construction those variables include its encoded computation history. [Compiler bound, normalization and verifier specialization](../PhysicalPnp/PhaseCompression.lean)

A concrete control makes the distinction between representing and deciding visible. The empty-certificate, always-yes machine accepts in one step. Its compiled formula at that deadline has 896 variables and exactly one model. If a change of representation preserves the mean sign, the sum of the allowed dimension loss and added bits must already be at least **895**. The yes/no decision itself takes the one transition we started with. The bound concerns preserving an exact observable and, on its own, guarantees a deep piece. Counting how many pieces are needed requires further structure. [One-step budget](../PhysicalPnp/PhaseCompression.lean)
