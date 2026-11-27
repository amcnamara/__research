# Computing low binary digits of physical minimum-word counts

On any consistent all-stars-one square truncation, the counts of all minimum-Hamming words and of those minima carrying a specified value on an exterior link can be computed modulo 2^k in deterministic 2^O(k) poly(N) bit operations, where N is the explicit physical size. Thus logarithmically many low binary digits are accessible even on the guarded SAT images. The algorithm works with a supplied minimum and can also find the required minimum level or certify both residues zero without that promise. The marked count always uses the global minimum level.

## Charge from the actual rim table

Trace the closed strands and compute the offsets from each strand bit to its exterior links. At an odd square the compatible rims have weights one and three; the lightest is unique. Around each strand exactly half of the incoming bits at its odd visits are one because only these visits toggle the bit. At each even square write x,y for its two incoming bits, including repeats on a self-crossing. The least local weight, with both incoming links, is 2+[x≠y]. Exactly two rims attain this minimum unless x=y=1, which has a unique lightest rim. [Physical square calculation](uniform-star-square-noise.md)

Let h count even squares with x≠y and a count zero endpoints of even squares with multiplicity. A zero-zero square contributes two to a, a discordant square contributes one to a and one to h. Hence the number of tied rim choices is 2^j for j=(a+h)/2, and the minimum lift weight of this strand assignment is |V|/2+h. In particular h≤a. Let h* be the global minimum of h. For a supplied minimum one reads it off directly. If h*≥k every required residue vanishes. Otherwise only words with h=h* and a≤L=2k−2 can contribute. Define

    F(z,y) = Σ_strand words z^a y^h.

For a marked count just fix the corresponding strand bit using its link offset. Compute [z^a y^h*]F for a≤L, multiply by 2^((a+h*)/2) when a+h* is even and sum modulo 2^k. Full physical words with unnecessarily heavy rims can never be global minima.

## Count by incident degree, including on unbounded-degree graphs

Each strand with both offsets among its even endpoints incurs at least one zero regardless of its bit. If there are more than L such strands the answer is zero. Enumerate all their assignments, respecting the mark. A strand with no even incidence gives an independent factor two unless pinned. Fix any pinned strand as well. Every remaining strand i has one uniform offset and a positive number d_i of even endpoints. Its baseline sets all those endpoints to one; flipping i now costs **exactly d_i powers of z**. This charge is unchanged throughout the computation.

Within a branch let a₀,h₀ be the baseline exponents. Skip a₀>L. For a set S of flipped strands the change in h equals

    Σ_{i∈S} l_i − 2 Σ_{i<j, i,j∈S} m_ij,

where l_i is the change from flipping only i and m_ij counts even events between distinct free strands i,j. This follows term by term because the baseline is 11 on each such edge. Self-events and fixed neighbors are already included in the baseline and the individual changes. At a positive evaluation y, the branch polynomial after division by its baseline is the ordinary binary subset partition sum with activities z^d_i y^l_i and factors χ_ij=y^(−2m_ij) when both sites are flipped. The free graph has at most d_i distinct neighbors at i.

Here is an explicit truncated series algorithm. For a current induced graph and current unary factors u_i multiplying z^d_i, let R_i be the ratio of the included to excluded mass at i. Remove i. In a fixed order through its remaining neighbors j, compute R_j on the smaller graph after multiplying the activities of earlier neighbors by their χ_il. The ratio identity is

    R_i = z^d_i u_i ∏_j (1+χ_ij R_j)/(1+R_j).

Indeed changing a single activity by χ changes its partition function by the indicated quotient. Multiplying these successive ratios gives the partition with i included relative to i excluded. Each denominator has constant term one. To evaluate R_i through degree b, return zero if d_i>b; otherwise the child calls require only precision b−d_i. At most d_i children are requested. The bound on the number of recursive calls follows, for example, from 1+d_i·2^(b−d_i+1)≤2^(b+1) for d_i≥1 and b≥d_i. Compute the whole normalized partition as the product of 1+R_i over successive deletions with the unmodified residual activities at the top level. Retain at most degree L−a₀, restore the baseline and sum the branches.

One can avoid interpolation. With s original strands, take y=2^(s+1). For each retained degree a, the resulting integer [z^a]F(z,y) packs every coefficient by h into disjoint base-y digits: each counts at most 2^s strand assignments and h≤a. All intermediate rationals are dyadic. In each induced subproblem the exponent on an activity is O(d_i), since it receives at most two units per incident multiplicity in neighbor adjustments plus its original O(d_i) change. A subset of charge at most L therefore changes the exponent by O(L), even after the pair factors. The coefficients of a normalized subpartition count at most 2^s subsets with such weights. Truncating its reciprocal at L uses a geometric series of at most L+1 terms and multiplies only positive-degree terms with total degree at most L. It follows that intermediate numerators and denominators have polynomial bit length in N,k, also for the products, sparse power shifts and baseline. This gives the claimed bit bound with at most 2^L mixed-strand branches and O(s·2^L) recursive calls per branch, apart from polynomial factors.

## Finding the minimum level when it matters

Each even event is a binary preferred parity on its two strand bits and h counts violations. Maintain a solution violating at most k−1 equations for the processed prefix. When inserting a new equation, the old violated equations and the new one form a set S of size at most k. The graph outside S is consistent: use the previous solution to gauge all its edges to equality. Enumerate the at most 2^(2k) assignments on the endpoints of S. In each case the cost on S is fixed. Minimize discordances elsewhere by an ordinary unit-capacity minimum s–t cut between the two pinned classes in that gauge, with terminal capacities exceeding the total number of edges. Parallel tests count separately and a self-test costs a constant. The cut supplies optimal labels for this trial. Every full assignment is represented in one endpoint trial, so choose the least total cost and keep its violated set. A failed budget at any prefix certifies h*≥k for the full instance. Otherwise the final iteration computes h* exactly. For an empty list h*=0. This is an edge version of the [strand frustration compression](frustration-posterior-inference.md). Use the unconstrained h* also for any marked count.

The same algorithm handles a joint pattern on exterior links and on rim bits in t specified squares in 2^O(k+t) poly(N) time. Enumerate consistent values of both incoming bits at each marked square by pinning their strands, in at most 4^t branches. With these values the two raw rims are known. If no lightest rim satisfies the local pattern, discard the branch. Otherwise every marked even square with two lightest rims and an observed rim bit leaves exactly one valid choice, since the two rims are complements. If there are b such squares, the branch count with just the strand pins is divisible by 2^b and its desired contribution is the quotient. Compute that count modulo 2^(k+b) and shift its canonical residue down by b bits. Sum the branch residues. The global minimum can first be determined up to the cutoff k+t; beyond it all contributions vanish even after the b shifts.

Residues of small absolute order do not give significant digits of the ratio of the marked count to the total. In particular, a common large power of two multiplying both counts can erase *every* requested low digit without changing the posterior. No estimate of the hard marginal follows from this residue algorithm.

Run the finite physical and series controls with `python3 experiments/binary_digits_square_minima.py`.
