import PhysicalPnp.ClauseCubicGaugeOptimizer

/-! On genuine width-three clause data, the bank-derived monomial table
has exactly eight times the absolute coefficient mass of the switched
ordinary clause table. This bounds unit capacities even when a physical
reading reaches the flow through a different ordering of the supports. -/

namespace PhysicalPnp.ClauseCubicGauge

open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (WidthAtMost)
open ClauseWalsh (Terms)
open ClauseCubicCut (mass split items)
open private coeff_absent keys live from PhysicalPnp.ClauseEnergyPolynomial
open private measured_val from PhysicalPnp.ClauseCubicGaugeOptimizer
open ClauseThermalPinReconstruction.ArrayDecoder (recover sample)

private theorem distinct_mass (ts : Terms n) (distinct : (ts.map Prod.fst).Nodup) :
    mass ts=∑s : Support n,(ClauseEnergyPolynomial.coeff ts s).natAbs := by
  induction ts with
  | nil=>simp [mass,ClauseEnergyPolynomial.coeff]
  | cons t ts ih=>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp distinct
    have point (s : Support n) : (ClauseEnergyPolynomial.coeff (t::ts) s).natAbs=
        (if t.1=s then t.2.natAbs else 0)+(ClauseEnergyPolynomial.coeff ts s).natAbs := by
      by_cases same : t.1=s
      · subst s; simp [ClauseEnergyPolynomial.coeff,coeff_absent ts t.1 fresh]
      · simp [ClauseEnergyPolynomial.coeff,same]
    simp only [point,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,←ih distinct]
    rfl

private theorem scale_eval (k : ℤ) (p : Terms n) (x : Bits n) :
    ClauseEnergyPolynomial.evaluate x (ClauseWalsh.liftScale k p)=k*ClauseEnergyPolynomial.evaluate x p := by
  induction p with
  | nil=>simp [ClauseWalsh.liftScale,ClauseEnergyPolynomial.evaluate]
  | cons t ts ih=>
    change k*t.2*_+ClauseEnergyPolynomial.evaluate x (ClauseWalsh.liftScale k ts)=k*(t.2*_+_)
    rw [ih]; ring

private theorem scale_coeff (k : ℤ) (p : Terms n) (s : Support n) :
    ClauseEnergyPolynomial.coeff (ClauseWalsh.liftScale k p) s=k*ClauseEnergyPolynomial.coeff p s := by
  induction p with
  | nil=>simp [ClauseWalsh.liftScale,ClauseEnergyPolynomial.coeff]
  | cons t ts ih=>
    change (if t.1=s then k*t.2 else 0)+ClauseEnergyPolynomial.coeff (ClauseWalsh.liftScale k ts) s=_
    by_cases same : t.1=s <;> simp [ClauseEnergyPolynomial.coeff,ih,same,mul_add]

theorem scaled_mass (F : Formula n) (ts : Terms n)
    (value : ∀x,ClauseWalsh.evaluate x ts=8*(EqualityChainCut.violations F x:ℤ)) (g : Bits n) :
    mass (monomials ts g)=8*mass (ClauseEnergyPolynomial.table (switchedFormula g F)) := by
  let q := ClauseEnergyPolynomial.table (switchedFormula g F)
  have values (x : Bits n) : ClauseEnergyPolynomial.evaluate x (monomials ts g)=
      ClauseEnergyPolynomial.evaluate x (ClauseWalsh.liftScale 8 q) := by
    rw [monomials_eval,value,scale_eval,ClauseEnergyPolynomial.table_exact,switch_formula_violations]
  have coeffs (s : Support n) : ClauseEnergyPolynomial.coeff (monomials ts g) s=
      8*ClauseEnergyPolynomial.coeff q s :=
    (ClauseEnergyPolynomial.coefficients_unique _ _ values s).trans (scale_coeff _ _ _)
  rw [distinct_mass _ (monomials_distinct ts g),distinct_mass _ (ClauseEnergyPolynomial.distinct_supports _)]
  simp only [coeffs,Int.natAbs_mul,Finset.mul_sum,q]
  rfl

private theorem length_mass (ts : Terms n) (all : ∀t∈ts,t.2≠0) : ts.length≤mass ts := by
  induction ts with
  | nil=>simp [mass]
  | cons t ts ih=>
    have pos : 0<t.2.natAbs := Int.natAbs_pos.mpr (all t (.head _))
    have rest := ih (fun r hr=>all r (.tail _ hr))
    change ts.length+1≤t.2.natAbs+mass ts
    omega

theorem flow_size (F : Formula n) (width : WidthAtMost F 3) (ts : Terms n)
    (value : ∀x,ClauseWalsh.evaluate x ts=8*(EqualityChainCut.violations F x:ℤ)) (g : Bits n) :
    let m := split (monomials ts g)
    (ClauseQuadraticFlow.records (items m)).length≤1408*F.length ∧ m.triples.length≤64*F.length := by
  let M := split (monomials ts g)
  let G := switchedFormula g F
  have src := ClauseCubicCut.source_mass G (switch_formula_width g F width)
  rw [ClauseCubicCut.compile,ClauseCubicCut.split_mass] at src
  have same : G.length=F.length := List.length_map ..
  rw [same] at src
  have equivalent := scaled_mass F ts value g
  change mass (monomials ts g)=8*mass (ClauseEnergyPolynomial.table G) at equivalent
  have bounded : mass (monomials ts g)≤64*F.length := by omega
  have edges := ClauseCubicCut.unit_bound M
  change _≤22*(mass (split (monomials ts g)).base+ClauseCubicCut.cubeMass (split (monomials ts g)).triples) at edges
  rw [ClauseCubicCut.split_mass] at edges
  have count := ClauseCubicCut.split_count (monomials ts g)
  have len := length_mass (monomials ts g) (by
    intro t ht
    obtain ⟨s,member,rfl⟩ := List.mem_map.mp ht
    simpa using (List.mem_filter.mp member).2)
  dsimp only
  exact ⟨edges.trans (by omega),by omega⟩

theorem flow_probes (F : Formula n) (width : WidthAtMost F 3) (ts : Terms n)
    (value : ∀x,ClauseWalsh.evaluate x ts=8*(EqualityChainCut.violations F x:ℤ)) (g : Bits n) :
    let model := split (monomials ts g)
    let e := 2816*F.length
    let N := n+model.triples.length
    let run := SignedCutFlow.solve (ClauseQuadraticFlow.graph (items model))
      (SignedCutFlow.source N) (SignedCutFlow.sink N)
    run.edgeProbes+run.pathProbes≤(e+1)*((n+64*F.length+2)*e)+e*(e*e) := by
  dsimp only
  obtain ⟨edges,aux⟩ := flow_size F width ts value g
  have doubled : (ClauseQuadraticFlow.records (items (split (monomials ts g)))).length*2≤2816*F.length := by omega
  apply (ClauseQuadraticFlow.flow_budget _).trans
  gcongr

theorem bank_flow_size (F : Formula n) (width : WidthAtMost F 3) (read : Support n→ℚ)
    (close : Close F read) (g : Bits n) :
    let m := split (monomials (recover (sample read)) g)
    (ClauseQuadraticFlow.records (items m)).length≤1408*F.length ∧ m.triples.length≤64*F.length :=
  flow_size F width _ (measured_val F width read close) g

end PhysicalPnp.ClauseCubicGauge
