import PhysicalPnp.ClauseCubicCutFormula
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Combining equal supports can only decrease the total absolute
coefficient mass. A width-three clause expands to at most eight unit
monomials. The resulting cut has at most 176 undirected unit records per
input clause across the whole graph, including auxiliary interactions. -/
namespace PhysicalPnp.ClauseCubicCut

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Terms Term coeff collect raw table Width)
open ClauseQuadraticFlow (Item units records)
open private live keys from PhysicalPnp.ClauseEnergyPolynomial
open private raw_records from PhysicalPnp.ClauseEnergyPolynomialCost
open private array_read map_index from PhysicalPnp.ClauseCubicCut

def mass (p : Terms n) := (p.map (fun t=>t.2.natAbs)).sum
def cubeMass (ts : List (Triple n)) := (ts.map (fun t=>t.c.natAbs)).sum

theorem collected_mass (p : Terms n) : mass (collect p)≤mass p := by
  have keyBound (s : Finset (Finset (Fin n))) (l : Terms n) : (∑k∈s,(coeff l k).natAbs)≤mass l := by
    induction l with
    | nil=>simp [coeff,mass]
    | cons t l ih=>
      calc
        _≤∑k∈s,((if t.1=k then t.2.natAbs else 0)+(coeff l k).natAbs) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases eq : t.1=k
          · simpa only [coeff,if_pos eq] using Int.natAbs_add_le t.2 (coeff l k)
          · simp [coeff,eq]
        _≤_ := by
          rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
          change _≤t.2.natAbs+mass l
          split <;> omega
  have nd : (live p).Nodup := (List.nodup_dedup _).filter _
  change (((live p).map (fun s=>(s,coeff p s))).map _).sum≤_
  rw [List.map_map,←List.sum_toFinset _ nd]
  exact keyBound _ p

theorem split_mass (p : Terms n) :
    mass (split p).base+cubeMass (split p).triples=mass p := by
  induction p with
  | nil=>rfl
  | cons r rs ih=>
    cases h : triple? r with
    | none=>simp [split,h,mass,cubeMass] at ih ⊢; omega
    | some t=>
      have coef:=(triple_spec r t h).2.1
      simp [split,h,mass,cubeMass,coef] at ih ⊢
      omega

theorem split_count (p : Terms n) : (split p).base.length+(split p).triples.length=p.length := by
  induction p with
  | nil=>rfl
  | cons r rs ih=>cases h : triple? r <;> simp [split,h] at ih ⊢ <;> omega

theorem adjusted_mass (g : Model n) : mass (adjusted g)≤mass g.base+3*cubeMass g.triples := by
  have trip (t : Triple n) : mass t.pairs≤3*t.c.natAbs := by
    by_cases h : 0<t.c <;> simp [Triple.pairs,h,mass]
    omega
  have append (l r : Terms n) : mass (l++r)=mass l+mass r := by simp [mass]
  have three (ts : List (Triple n)) : mass (ts.flatMap Triple.pairs)≤3*cubeMass ts := by
    induction ts with
    | nil=>rfl
    | cons t ts ih=>
      have h:=trip t
      simp only [List.flatMap_cons,append]
      change _≤3*(t.c.natAbs+cubeMass ts)
      omega
  exact (collected_mass _).trans (by rw [append]; exact Nat.add_le_add_left (three _) _)

private theorem ordinary_units (r : Term n) (m : ℕ) :
    units (raiseItem m (ClauseQuadratic.lower r.1 r.2))≤3*r.2.natAbs := by
  have lift (q : Item n) : units (raiseItem m q)=units q := by cases q <;> rfl
  rw [lift]
  unfold ClauseQuadratic.lower
  split
  · simp [units]
  · simp [units]; omega
  · have opp : (-r.2).toNat≤r.2.natAbs := Int.toNat_le.mpr (by rw [Int.natCast_natAbs]; exact neg_le_abs _)
    exact Nat.mul_le_mul_left 3 opp
  · simp [units]

private theorem cubic_units (t : Triple n) (k : Fin m) : ((t.items k).map units).sum≤13*t.c.natAbs := by
  have th : (threshold t.c).natAbs≤2 := by unfold threshold; split <;> decide
  have mag:=Nat.mul_le_mul_left t.c.natAbs th
  change 2*((t.c.natAbs:ℤ)*threshold t.c).natAbs + (3*t.c.natAbs+(3*t.c.natAbs+(3*t.c.natAbs+0)))≤_
  rw [Int.natAbs_mul]
  change 2*(t.c.natAbs*(threshold t.c).natAbs)+_≤_
  omega

theorem unit_bound (g : Model n) : (records (items g)).length≤22*(mass g.base+cubeMass g.triples) := by
  have ord (ts : Terms n) :
      ((ts.map (fun t=>raiseItem g.triples.length (ClauseQuadratic.lower t.1 t.2))).map units).sum≤3*mass ts := by
    induction ts with
    | nil=>rfl
    | cons t ts ih=>
      have h:=ordinary_units t g.triples.length
      exact (Nat.add_le_add h ih).trans_eq (Nat.mul_add 3 t.2.natAbs (mass ts)).symm
  have cubes (ks : List (Fin g.triples.length)) :
      (((ks.flatMap (fun k=>((array g).get k).items k)).map units).sum)≤13*(ks.map (fun k=>((array g).get k).c.natAbs)).sum := by
    induction ks with
    | nil=>rfl
    | cons k ks ih=>
      have h:=cubic_units ((array g).get k) k
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      omega
  have ca:=cubes (List.finRange g.triples.length)
  simp only [array_read] at ca
  rw [map_index g.triples (fun t=>t.c.natAbs)] at ca
  have ordinary:=ord (adjusted g)
  have compensated:=adjusted_mass g
  rw [ClauseQuadraticFlow.record_count,items,List.map_append,List.sum_append]
  change _≤22*(mass g.base+(g.triples.map (fun t=>t.c.natAbs)).sum)
  unfold cubeMass at compensated
  simp only [array_read] at ca ⊢
  omega

theorem source_mass (F : Formula n) (width : Width F 3) :
    mass (compile F).base+cubeMass (compile F).triples≤8*F.length := by
  rw [compile,split_mass]
  have small:=ClauseEnergyPolynomial.raw_size F 3 width
  have unit : (raw F).map (fun t=>t.2.natAbs)=(raw F).map (fun _=>1) := by
    apply List.map_congr_left
    intro t ht
    rcases (raw_records F 3 width t ht).2 with h|h <;> simp [h]
  apply (collected_mass (raw F)).trans
  simp [mass,unit,List.map_const',List.sum_replicate_nat]
  omega

theorem auxiliary_bound (F : Formula n) (width : Width F 3) : (compile F).triples.length≤8*F.length := by
  have size:=split_count (table F)
  have count:=(ClauseEnergyPolynomial.table_size F).trans (ClauseEnergyPolynomial.raw_size F 3 width)
  change (split (table F)).triples.length≤_
  omega

theorem formula_units (F : Formula n) (width : Width F 3) : (records (items (compile F))).length≤176*F.length :=
  (unit_bound _).trans ((Nat.mul_le_mul_left 22 (source_mass F width)).trans_eq (by ring))

/-- The flow is polynomial in the public width-three clauses even though
it implements capacities by unit edges. Arbitrary externally supplied
binary coefficients are charged by their total absolute magnitude. -/
theorem flow_probes (F : Formula n) (width : Width F 3) :
    let m:=352*F.length
    let N:=n+(compile F).triples.length
    let out:=SignedCutFlow.solve (ClauseQuadraticFlow.graph (items (compile F))) (SignedCutFlow.source N) (SignedCutFlow.sink N)
    out.edgeProbes+out.pathProbes≤(m+1)*((n+8*F.length+2)*m)+m*(m*m) := by
  dsimp only
  have E:=formula_units F width
  have S:=auxiliary_bound F width
  have doubled : (records (items (compile F))).length*2≤352*F.length := by omega
  apply (ClauseQuadraticFlow.flow_budget (items (compile F))).trans
  gcongr

end PhysicalPnp.ClauseCubicCut
