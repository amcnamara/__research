# The spectral normalization of the numbered wire list

The side-13 decoder needs a bound on a square wire graph of side \(s\), which can be any positive integer. Each vertex receives one of three numerical values \(-1,0,1\). Let \(a,b,f\) count the negative, positive and zero values, let \(n=s^2\), and let \(E\) be the actual owned edge energy in the decoder. Lean now derives
\[
                        12\bigl(4ab+(a+b)f\bigr)\le 13n E
\]
from the published centered quadratic estimate on the eight labeled MGG moves. The resulting numbered mean interval has the original hypotheses on the signed formula, physical printer, routing and a supplied minimizing old word. It applies to both printers at the original activity. The spectral theorem is established in Isabelle and is passed as an explicit argument to Lean. Computing the old optimum on an unrestricted input remains a separate obligation. [Wire inequality](../lean/MGGWireRayleigh.lean) · [Complete numbered conclusion](../lean/RobustMGGMean.lean) · [Original endpoints and accuracy](the-original-clause-tilts-in-the-numbered-minimum-loss-bound.md)

## The published quadratic form

Emin Karayel's *Expander Graphs* entry in the Archive of Formal Proofs dates from March 2023. In the Isabelle2025 version of `Expander_Graphs_MGG`, the locale `margulis_gaber_galil` assumes a positive side. Each arc retains its starting vertex, one of four labels and its direction. The lemma `mgg_numerical_radius_aux` bounds the absolute unnormalized adjacency quadratic form on real functions with sum zero by \(5\sqrt2\) times the squared norm. The normalized theorem `mgg_numerical_radius` divides by degree eight. [AFP entry](https://isa-afp.org/entries/Expander_Graphs.html) · [Isabelle2025 theory and proof](https://raw.githubusercontent.com/isabelle-prover/mirror-afp-2025/master/thys/Expander_Graphs/Expander_Graphs_MGG.thy)

For an integer test \(z\) of sum zero put \(Q=\sum_v z_v^2\) and \(A=\sum_{(v,u)} z_vz_u\), with all directed labeled multiplicities. Regard \(z\) as a real function on the coordinate square using row-major indexing. The unnormalized AFP theorem gives \(A^2\le50Q^2\). This is exactly the parameter `AFPSquaredRadius`. Its restriction to integer tests and the squaring preserve the consequence needed here. The new Lean declaration consumes that integer statement explicitly. The published Fourier proof was checked in Isabelle. [Source theorem](https://raw.githubusercontent.com/isabelle-prover/mirror-afp-2025/master/thys/Expander_Graphs/Expander_Graphs_MGG.thy) · [Lean interface](../lean/MGGWireRayleigh.lean)

## From the signed shear to the physical energy

In AFP order the four positive moves are horizontal with shift \(2y\), vertical with shift \(2x\), horizontal with shift \(2y+1\), and vertical with shift \(2x+1\). The physical order interchanges the middle two. `afp_slots` identifies the destination of every signed label with the printer's natural-number computation, including the inverse that adds \(3s\) before subtraction. For \(0\le x,y<s\), the inverse displacement is at most \(3s\), so natural subtraction yields the same remainder as signed subtraction. `reverse_steps` proves the two compositions are the identity at every listed site. The resulting list permutation gives, for every integer observable \(h(v,u)\),
\[
  \sum_{\text{eight directed slots}}h(v,u)
     =\sum_{\text{four forward slots}}\bigl(h(v,u)+h(u,v)\bigr).
\]
This pairs each labeled slot independently of the other three. Parallel edges survive. At side one all four forward moves are loops. Their squared differences vanish and the variance is zero. The physical seam coloring uses simple edges to choose sites to identify. The spectral sum keeps all slot multiplicities. [Lean arc bijections](../lean/MGGWireArcs.lean) · [Printer's seam enumeration](../lean/RobustReplay.lean)

Let \(D(z)=\sum_{\text{forward slots}}(z_v-z_u)^2\). Applying the arc identity to products and squares gives \(D(z)+A=8Q\). Since \(Q\ge0\) and \(92^2-50\cdot13^2=14\), the squared estimate gives \(13A\le92Q\), hence \(12Q\le13D(z)\). All these steps use integer arithmetic in Lean.

For labels \(\ell_v\in\{-1,0,1\}\) take \(z_v=n\ell_v-(b-a)\). Direct summation gives \(\sum z_v=0\) and
\[
   Q=n\bigl(n(a+b)-(b-a)^2\bigr)=n\bigl(4ab+(a+b)f\bigr).
\]
On each forward slot the two directed ownership contributions add to \((\ell_v-\ell_u)^2\), including the cost four for opposite signs. Thus \(D(z)=n^2E\). Cancel the positive \(n\) to obtain precisely `RobustLift.MGGGap`. `numbered_interval_of_afp` then supplies this implication to the existing numbered theorem with its strict \(2^{-22}\) midpoint radius. [Variance, ownership and constant conversion](../lean/MGGWireRayleigh.lean) · [Downstream declaration](../lean/RobustMGGMean.lean)

## Independent finite checks

For sides \(1,2,3,4,6,8,9,10,12\) an independent signed-coordinate constructor checks the printer's nonloop forward list and compares every one of the 3,640 numbered Lean destinations. The checker exercises 20,343 three-label words, including all \(3^9\) choices on side three. On side two, for the word \((-1,-1,1,1)\) the forward energy is 16. Merging all parallel edges gives 8, detecting a normalization error that checking only the final inequality can miss.

On the same nine sides, form \(B=50I-A_{\rm mat}^2\) from the actual integer adjacency matrix and restrict it to the columns \(e_i-e_{n-1}\). Fraction-free elimination checks exact divisions and strict positivity of all 446 nonempty leading principal determinants. This proves the squared quadratic estimate independently on these individual grids by Sylvester's criterion and Cauchy–Schwarz. The side-one centered space has dimension zero. The growing-side assertion uses the published theorem. [Independent matrices, finite words and kernel rebuild](../experiments/check_lean_mgg_wire_rayleigh.py)

The reproducer checks the source dependency closure with Lean 4.19.0 revision `6caaee842e94` at trust zero and reports the axioms of the named declarations. `rational_radius` and `three_way_norm` use `propext` and `Quot.sound`. The full conversion and numbered theorem also use `Classical.choice`. The spectral argument is part of the theorem type. The dependency check rules out proof placeholders.

    python3 -B experiments/check_lean_mgg_wire_rayleigh.py --lean /path/to/lean-4.19.0
