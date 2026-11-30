# Literal sign frames on a connected numbered SAT separator

On the two-core connected fixture, the same 48 signed cyclic comparisons can lead the measured-cut reader to a native loss of 52 or 144 at a cutoff of 135. An input-derived choice of literal signs makes a deterministic reader return compatible physical words throughout the entire exterior sign orbit. With all 225 bank comparisons per pivot, the positive representative produces two zero-loss native words on this orbit. These are gauge copies of one finite packet. The general folded YES inventory still needs a passing-word construction.

## What the signed clauses determine

Let \(E\) be the exterior physical names recovered from either recognized numbered five-row print. For \(g\subseteq E\), write \(gF\) for the print obtained by changing the sign of every occurrence of each name in \(g\). Write \(gx\) for the physical word obtained by flipping those bits. Each literal has exactly the same truth value under \((F,x)\) and \((gF,gx)\). The microscopic costs agree pointwise, including every auxiliary clause. Optimizing any free subset of pivot or helper bits preserves this identity.

Choose the lowest numbered incident physical pivot at each exterior name \(v\). That pivot has 60 distinct exterior names, so it determines a unique occurrence of \(v\). Let \(s_F(v)\) be the sign bit of its literal in the physical coordinates. The decoded pivot identities are stable under exterior switches. Their eligibility condition counts 15 occurrences of each pivot sign, and all subsequent shore constraints use the unsigned supports. The numbered path decoder recovers the order of the source triples from the native wire IDs. Hence \(s_{gF}=s_F\oplus g\). This choice preserves the two pivot banks and the original cyclic addresses.

**Proposition.** Fix any target sign vector \(h\) determined by unsigned data. Put \(N_h(F)=(s_F\oplus h)F\). For every exterior gauge \(g\), the ordered normalized packets \(N_h(F)\) and \(N_h(gF)\) agree. A deterministic reader of \(N_h(F)\), followed by undoing \(s_F\oplus h\) on each full output word, returns an ordered tuple \(W_h\) satisfying \(W_h(gF)=gW_h(F)\). In particular its measured and literal scores agree in all these frames.

Indeed, the two switches for \(F\) and \(gF\) differ by \(g\). Before fitting, order each physical clause by absolute variable name, then order clauses by their absolute supports and by the signs of their nonexterior literals. At a common support on this native print the exterior sign is fixed by its single source occurrence. Repeated unsigned supports have different nonexterior signs. This orders the normalized inputs identically even after arbitrary clause or literal permutations. Applying the two inverse switches to the identical returned word proves the proposition. Besides decoding, this implementation scans the \(60P\) source ports, sorts \(P\) pivot IDs and orders the \(M\) microscopic clauses in \(O(M\log M)\) comparison time. [Reader](../experiments/canonical_literal_frames_on_numbered_sat_separators.py)

For a recovered type \(t\) write the physical exterior bit at \(v\) as \(z_t\oplus a_v\). Between two frames, align types by their physical member sets. The transported type value differs by \(a_v\oplus g_v\oplus a'_v\), constant over a type when both charts parameterize the same switched words. A quartet target shifts by the XOR of these four type offsets. The two target weights are carried along this shift and their sum stays fixed. Thus any given partition pays the same total cut and excluded mass. Its minimum internal loss and the measured loss of any transported word also agree. Deterministic tie selection from the unnormalized signed tables can choose a different internal minimizer. The checker verifies the offset separately at every physical name and compares both complete multiplicities at every scope for the cyclic and all-bank tables.

## The literal counterexample

The shared generator uses two adjacent old cores in a satisfiable five-occurrence input, two-copy charts, the opposed pair, heavy weight 3 and four copies. The common exterior frame seed is 7411. This selects genuine chart rows with prescribed repetitions and one clone per name. The packet has 135 exterior names, 48 pivots and 1,440 source ternaries. We independently recover the quotient from the 27,360-clause ordinary print and the 36,000-clause decorated print. No supplied marks, junction map, pivot roster or type word enters a read. [Fixture](../experiments/connected_five_clause_folded_sat_fixture.py) · [Measured-cut reader](../experiments/measured_cuts_on_the_numbered_folded_sat_quotient.py)

For a reproducible visible switch, take one bit from Python's MT generator per increasing received exterior ID. Seed 7413 selects 66 names. It was the second successive trial starting at 7412 for a stale exterior failing both orientations. Each entry below gives the actual two native scores after optimal pivot and helper completion. Both microscopic formats yield the same table. The fixed-auxiliary stale control additionally costs 384 in each orientation.

| Received input and exterior | Failed cyclic comparisons out of 48 | Native losses |
| --- | ---: | ---: |
| Original signing, independent cyclic fit | 2 | 52, 52 |
| Switched signing, explicitly transported original | 2 | 52, 52 |
| Switched signing, original exterior bits reused | 26 | 136, 136 |
| Switched signing, independent cyclic fit | 3 | 148, 148 |
| Either signing, positive representative, cyclic fit | 0 | 240, 240 |
| Either signing, fixed seed-0 representative, cyclic fit | 2 | 36, 36 |

The two raw cyclic fits each use six pieces. Direct summation gives 38 crossing comparisons, zero excluded mass and zero internal loss. All 38 are charged in the certificate. The seed-0 representative fixes the target bits with a deterministic single pass over increasing IDs. Its two returned complete physical words match bit for bit under the 66-site switch.

A second switch preserves **every individual signed cyclic record**. Form the binary incidence matrix \(A\) of the cyclic quartets on the 135 physical sites. Its 48 distinct supports have rank 40. A uniform linear combination of a fixed echelon kernel basis was tried at successive seeds starting at zero. Seed 9 selects 74 names in \(\ker A\). On both literal prints, the raw signed cyclic records, site coordinates, piece partition and complete fitted type word are identical to the original. Both fits miss exactly two comparisons. With the new source signs and freshly optimized pivot and private bits, both native scores are **144**. Explicit transport gives 52 in both orientations. This tests the information lost by the one-address fit even when its signed input table is identical.

More generally, if a nonempty finite menu of full exterior words is required to be exactly equivariant under sign switches and its input consists only of the signed quartet table and unchanged unsigned data, it must contain at least \(2^{n-\mathrm{rank}(A)}\) words. Every kernel switch fixes this input and acts freely by translation on words, so the menu contains a full orbit. Here the lower bound is \(2^{95}\). With all 703 distinct bank supports the rank is 74 and the same argument gives \(2^{61}\). Counting complementary pairs divides these bounds by two, since every row has even width. These bounds price exact menu equivariance. A passing-word algorithm may choose any verified word, and a distribution with a large support can have a short description.

## Full-bank read and selection cost

The independent full-bank reader uses all \(225P=10{,}800\) comparisons and the same piece limit \(3\lfloor\log_2 P\rfloor=15\). Before the last orientation step its fit pays all 10,800 as cuts over 31 pieces, with no excluded mass or internal loss. The oriented starting words miss 824 full comparisons on the original signing and 240 on the switched signing. The final piece orientation misses 120 on each and both native words cost **4** in each raw signing. Applying the same full-bank operation to the positive literal representative gives **0, 0** on each original microscopic input after inverse transport. The final all-bank discrepancy is still 120. Equality of this numerical proxy alone allows different optimized native losses. [Full-bank procedure](../experiments/replaying_cut_orientations_on_the_numbered_folded_quotient.py)

Keeping both the cyclic and all-bank candidates requires two bounded fits. A shared tally adds \(224P=10{,}752\) pairs beyond the cyclic measurement. Complete the two orientations of each result and choose the minimum of their four actual literal scores. This costs two extra full-word scoring passes over \(M\) clauses beyond the cyclic reader. The exact-zero result extends to all \(2^{135}\) exterior sign switches of this one packet by the proposition. It supplies no frequency estimate for the upstream random inventory. [Reproduction and both physical verifiers](../experiments/check_gauge_paired_words_on_the_connected_numbered_sat_fixture.py)

Run the reproduction with Python and NetworkX installed.

```sh
python3 -B experiments/check_gauge_paired_words_on_the_connected_numbered_sat_fixture.py
```
