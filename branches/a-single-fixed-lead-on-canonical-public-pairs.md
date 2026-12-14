# A single fixed lead on canonical public pairs

**The first lane at orbit minimum one suffices.** For any proper signed source, fix one public forcing sign and consider the [canonical first address](obtaining-both-public-addresses-after-recovering-an-unmarked-demand-sum.md#the-two-verifier-calls-and-the-first-rows) from an actual assignment. Let $n$ be the number of source variables present, $m$ the number of input clauses, and $p$ the number of different unordered variable pairs occurring together. From $`n+p\le n+3m`$ predetermined binary queries to this address one can recover the assignment. All queries use the same nonzero line direction, one lead lane, and the same orbit. They vary the last coordinate of the line origin and the hash.

There is also a list guarantee on the full rectangle of these $Q^2$ queries. At most seven sixteenths corruption of those bits permits recovery of a list containing the true selector. This concerns a specified part of a **canonical** address. The claims do not apply to arbitrary addresses accepted by both verifiers. Guessing or constructing such a rectangle from an arbitrary satisfiable formula remains open.

## Isolate the slot with index one

Grant the [public half-chain encoder](../experiments/compressed_public_address_on_a_verified_sat_assignment.py). In its notation $d=20$, $M=649$ slots and $Q$ is a power of four with $`Q\ge65536`$ and $`Q\ge64L`$ for $L$ selector coefficients. For selector polynomial $P$ the initial guard gives $P(0)=1$. Each point of a sampled line tests nineteen pairs of evaluation arguments and binary masks, then supplies a final field value if all tests pass. For the canonical split the first lead at orbit minimum $h=1$ reads the low bit of the hashed field symbol. The three masks in its orbit are 1, 2 and 3.

Write $`\ell`$ for the low bit. The binary pairing $`(a,b)\mapsto\ell(ab)`$ is nondegenerate, since multiplication by a nonzero element permutes the field. Compute its dual basis so $`\ell(u_i x)`$ is bit $i$ of $x$ in the public basis, starting at zero. Keep all nineteen evaluation arguments zero along the line. On the first ten masks use the affine functions of slot index $s$

```math
                 u_i s+[i\ne0],\qquad 0\le i<10.
```

Use constant one on the other nine masks. The tests pass exactly at slot 1 among the 649 printed indices. The line has nonzero direction and all points are distinct. Taking the last argument constant at $z$ leaves only the coefficient $P(z)$ on the linear term of the hash polynomial. Thus the first lead at hash $t$ gives

```math
                       b(z,t)=\ell(tP(z)).
```

In particular $`t=u_i`$ gives bit $i$ of $P(z)$. This uses publicly chosen lines, including their mask directions. Hash zero alone returns a constant on this family of lines.

## Charge only the variable coefficients

[Panel](../experiments/one_fixed_lead_of_a_canonical_public_pair.py) computes an affine formula for every selector bit in the $n$ source bits and the $p$ pair products. The constant terms include the public pigeon prefix, forcing clauses and padding. For an original clause $(a,b,c)$ its split helper is the negation of the truth value of $a$. On the seven legal corners every helper and both chosen split records can be tabulated. Assign the missing corner the XOR of the seven values in each output coordinate. This kills the cubic coefficient over the binary field. The resulting functions agree with every actual assignment.

These $n+p$ coefficient columns of the selector are independent. The variable records read the singletons. For each clause the second split record on the helper and the other two literals distinguishes the seven legal settings. Its indicator rows span all functions on these settings. Constant, singleton and pair monomials restrict to a basis there, since any quadratic vanishing on all seven also vanishes on the eighth by the XOR identity. Hence after removing constants the coefficient rows span every pair axis in the clause. Independence here concerns the formal columns. Clauses elsewhere can further restrict which assignments occur.

Since $`L\lt Q`$, evaluation on all field points is injective on the coefficient vectors. The dual hashes keep this property. Compute projected binary rows and retain independent ones by elimination until the indicated dimension. No answer bits enter this row choice. Solve the resulting square system, read the singletons and validate the original clauses. All computations have polynomial cost in the written source on both signs, including the scan of $Q$ field values. The program is a promise decoder for the canonical first address. It need not certify that its input is canonical.

The query count is sharp for **affine reconstruction of the entire selector** on disjoint triples. Their local seven-valued one-hot records vary independently, giving affine dimension six per clause by varying one at a time. This gives $6m=n+p$. The bound on affine reconstruction does not imply a matching lower bound on arbitrary decoders.

## Errors on the fixed lead rectangle

Every pair of distinct degree-below-$`L`$ polynomials differs at $Q-L+1$ or more points. For a nonzero difference exactly half the hashes disagree, so the relative distance is at least $(Q-L+1)/(2Q)$. There is a stronger *list* statement. Supply bits with $e$ errors and $u$ erasures at the indicated queries, with

```math
                     2e+u\le 7Q^2/8 .
```

Put $`H(z,t)=(-1)^{b_{\rm received}(z,t)}`$ at a known position and zero at an erasure. Give symbol $y$ at $z$ the score

```math
               C(z,y)=\frac1{2Q}\left|
               \sum_t H(z,t)(-1)^{\ell(ty)}\right|.
```

Nondegeneracy and Parseval give $`\sum_{z,y}C(z,y)^2\le Q/4`$. The true polynomial's score is at least $`(Q^2-2e-u)/(2Q)\ge Q/16`$. Use [the rational score interpolation](using-public-line-scores-before-rounding-to-bits.md) at $`\rho=1/16`$. The required inequality $`4Q\rho^2\ge L`$ holds. Only the squared-cost and score bounds enter. [The implementation](../experiments/listing_a_binary_selector_from_one_noisy_lead.py) restores the zero-frequency coefficient after the centered transform, since even a root of $P$ must count here. Filter the resulting polynomials by binary coefficients and actual cost. Read and verify candidate assignments directly. At ordinary Hamming distance below $(Q-L+1)/(4Q)$ in relative units there is a unique nearest polynomial if one is promised within that radius.

## Independent rank and signed-input audit

I used `1d012bbc` and `647cbbbf` and granted the [Latin elimination](one-numbered-demand-support-in-two-independent-eliminations.md). On a legal returned word invert the digits of `Unmarked.lift`. Consume dummy bits and independent field columns backwards. Read each token's one chosen destination from its gate literals. Starting with the unused positions, reinsert the chosen positions in reverse order, using their sorted insertion indices as digits. The lexicographic subset rank on the selected normalized bits is $`\sum_j\binom{r_j}{j}`$ for increasing zero-based positions $`r_j`$ of the ones from the right, with $j$ starting at one. Finally include the sizes of all preceding sectors. This inverse retains the actual order of the recovered names. A swap of the first control can reverse the interpretation of every normalized weight.

For either graph, the number of free circulation digits is $`f=|E|-|V|+1`$ per prime after fixing the demand bits, since both graphs are connected. Every unused spectator is free. Thus the common multiplier is $15^f 2^D$ for $D$ spectators. At 43 sites the remaining factor is $`43!/13!`$ on both signs, since choosing the subset and the two injections gives the same factor at 15 and 28. At thirteen it is one. At fourteen it is two for offset zero and fifteen for offset one. Only an actual assignment is converted by `addresses`. The source marker and the fresh public forcing variable are distinct.

[Signed replay](../experiments/check_one_fixed_lead_on_signed_demand_programs.py) at `54c203e1` put a spectator or the constant control first, complemented the marker copy relative to its partner and tested four ranks through the last rank on each of six inputs. All 24 inverse ranks and all original clauses agreed. The 43-site cases had 122,315 clauses and $f=325$. The normalized weights 28 and 15 respectively recover original weights 15 and 28. Both opposite copy pins admit the all-ones witness at fourteen. The opposite pins at thirteen and 43 fail. Redirecting just the ten order-five shift occurrences at the first demand to a spectator makes the reader decline. This malformed-family control concerns recognition.

The decoder used nine fixed first-lead reads on the clauses $(-8,3,5),(3,8,11)$, all on one nonconstant line, and recovered each of the twelve satisfying words at both forcing signs. At 43 sites every nonconstant selector variable and split record was checked. The first lane alone gave these values on $`Q=2^{38}`$, with all 649 distinct slots tested for activation.

| Original offset | $P(2)$ forcing zero | $P(2)$ forcing one |
|---|---:|---:|
| 0 | 172635321368 | 96467410613 |
| 1 | 132337110983 | 139784758634 |

The 43-site check sampled this one argument and used the compressed encoder. The full numerical address table and both complete verifier runs on it would be far larger. Their success follows from the [exact-support guarantee](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) granted by the parent. A candidate support of size at most $`649Q^{80}/2^{20}`$ fits the half-chain budget in both arms. Each is checked on its own syndrome of the same print. No probability of a hit on unrestricted inputs is inferred.

At `4bc7da6e` a separate scalar replay uses $Q=256,L=4$ after isolation. On $1+X^2$ all sixteen messages were priced directly. The correct singleton survived 28,672 errors or 57,344 erasures. One further error in the root row removed it. This small field tests the list step alone.

```sh
python3 -Bu experiments/check_one_fixed_lead_on_signed_demand_programs.py
python3 -Bu experiments/listing_a_binary_selector_from_one_noisy_lead.py
```
