import PhysicalPnp.ClauseCubicCutBudget
import PhysicalPnp.ClauseCubicGaugeFace

/-! The coefficient test is attained by an actual Boolean face of the
canonical cubic energy. With two coordinates left free, turn every other
coordinate on exactly when its incident cubic coefficient is positive.
This converts a semantic submodularity certificate into an executable cut. -/
namespace PhysicalPnp.ClauseCubicCut

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Terms Term bit mono evaluate table coeff Width)
open ClauseCubicGauge (pin curvature Submodular)
open private members_set from PhysicalPnp.ClauseCubicCutFormula
open private coeff_absent from PhysicalPnp.ClauseEnergyPolynomial
open private coeff_good from PhysicalPnp.ClauseQuadratic

private theorem mono_face (s : Finset (Fin n)) (x : Fin n→Bool) (i j : Fin n) (ne : i≠j) :
    curvature (mono s) i j x=if i∈s ∧ j∈s then mono ((s.erase i).erase j) x else 0 := by
  have spec (a b : Bool) : (∀k∈s,pin x i j a b k=true) ↔
      (∀k∈(s.erase i).erase j,x k=true) ∧ (i∈s→a=true) ∧ (j∈s→b=true) := by
    constructor
    · intro h
      refine ⟨?_,fun mem=>by simpa [pin,Function.update_of_ne ne] using h i mem,
        fun mem=>by simpa [pin] using h j mem⟩
      intro k hk
      obtain ⟨kj,ki,inside⟩ := by simpa only [Finset.mem_erase] using hk
      simpa [pin,Function.update_of_ne kj,Function.update_of_ne ki] using h k inside
    · rintro ⟨other,il,jl⟩ k hk
      by_cases kj : k=j
      · subst k; simpa [pin] using jl hk
      by_cases ki : k=i
      · subst k; simpa [pin,Function.update_of_ne ne] using il hk
      simpa [pin,Function.update_of_ne ki,Function.update_of_ne kj] using other k (by simp [ki,kj,hk])
  by_cases hi : i∈s <;> by_cases hj : j∈s <;> by_cases rest : ∀k∈(s.erase i).erase j,x k=true <;>
    simp [curvature,mono,spec,hi,hj,rest]

def extremal (p : Terms n) (i j k : Fin n) := decide (0<coeff p (insert k {i,j}))

private def faceTerm (r : Term n) (i j : Fin n) (x : Fin n→Bool) :=
  if i∈r.1 ∧ j∈r.1 then r.2*mono ((r.1.erase i).erase j) x else 0

private theorem summed_face (p : Terms n) (i j : Fin n) (ne : i≠j) (x : Fin n→Bool) :
    curvature (fun y=>evaluate y p) i j x=(p.map (fun r=>faceTerm r i j x)).sum := by
  induction p with
  | nil=>simp [curvature,evaluate]
  | cons t p ih=>
    have h:=mono_face t.1 x i j ne
    unfold curvature at h ih ⊢
    simp only [evaluate,List.map_cons,List.sum_cons]
    rw [show faceTerm t i j x=t.2*(if i∈t.1 ∧ j∈t.1 then mono ((t.1.erase i).erase j) x else 0) by
      unfold faceTerm; split <;> simp_all]
    linarith only [congrArg (t.2*·) h,ih]

private theorem noncubic (r : Term n) (u : triple? r=none) (small : r.1.card≤3) : r.1.card≤2 := by
  have nodup : (members r.1).Nodup := (List.nodup_finRange n).filter _
  have len := (List.toFinset_card_of_nodup nodup).symm.trans (congrArg Finset.card (members_set r.1))
  by_cases ok : r.1.card≤2
  · exact ok
  exfalso
  obtain ⟨a,b,c,h⟩:=List.length_eq_three.mp (show (members r.1).length=3 by omega)
  simp [triple?,h] at u

private theorem pair_subset {a b : Fin n} {s : Finset (Fin n)} :
    ({a,b}:Finset (Fin n))⊆s ↔ a∈s ∧ b∈s := by
  constructor
  · intro h; exact ⟨h (by simp),h (by simp)⟩
  · intro h x hx
    rcases (by simpa only [Finset.mem_insert,Finset.mem_singleton] using hx : x=a ∨ x=b) with rfl|rfl
    · exact h.1
    · exact h.2

private theorem pair_same (a b c d : Fin n) :
    ({a,b}:Finset (Fin n))={c,d} ↔ (a=c∨a=d) ∧ (b=c∨b=d) ∧ (c=a∨c=b) ∧ (d=a∨d=b) := by
  constructor
  · intro h
    have ab:=pair_subset.mp h.le
    have cd:=pair_subset.mp h.ge
    simpa only [Finset.mem_insert,Finset.mem_singleton] using And.intro ab.1 (And.intro ab.2 cd)
  · intro h
    apply Finset.Subset.antisymm
    · exact pair_subset.mpr (by simpa only [Finset.mem_insert,Finset.mem_singleton] using And.intro h.1 h.2.1)
    · exact pair_subset.mpr (by simpa only [Finset.mem_insert,Finset.mem_singleton] using h.2.2)

private theorem triple_pair (t : Triple n) (i j : Fin n) (ne : i≠j)
    (ab : t.i≠t.j) (ac : t.i≠t.k) (bc : t.j≠t.k) :
    coeff t.pairs {i,j}=if i∈({t.i,t.j,t.k}:Finset (Fin n)) ∧ j∈({t.i,t.j,t.k}:Finset (Fin n))
      then max t.c 0 else 0 := by
  rw [pair_contribution]
  by_cases cp : 0<t.c
  · rw [if_pos cp,max_eq_left cp.le]
    have ab' := Ne.symm ab
    have ac' := Ne.symm ac
    have bc' := Ne.symm bc
    by_cases both : i∈({t.i,t.j,t.k}:Finset (Fin n)) ∧ j∈({t.i,t.j,t.k}:Finset (Fin n))
    · rw [if_pos both]
      simp only [Finset.mem_insert,Finset.mem_singleton] at both
      rcases both with ⟨hi,hj⟩
      rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
        simp_all [pair_same]
    · rw [if_neg both]
      have diff (u v : Fin n) (sub : ({u,v}:Finset (Fin n))⊆{t.i,t.j,t.k}) : ({u,v}:Finset (Fin n))≠{i,j} := by
        intro eq
        rw [eq] at sub
        exact both ⟨sub (by simp),sub (by simp)⟩
      simp [diff t.i t.j (pair_subset.mpr ⟨by simp,by simp⟩),
        diff t.i t.k (pair_subset.mpr ⟨by simp,by simp⟩),diff t.j t.k (pair_subset.mpr ⟨by simp,by simp⟩)]
  · simp [cp,max_eq_right (le_of_not_gt cp)]

private def chargeAt (r : Term n) (s : Finset (Fin n)) :=
  match triple? r with
  | none=>if r.1=s then r.2 else 0
  | some t=>coeff t.pairs s

theorem split_charge (p : Terms n) (s : Finset (Fin n)) :
    coeff (split p).base s+((split p).triples.map (fun t=>coeff t.pairs s)).sum=(p.map (fun r=>chargeAt r s)).sum := by
  induction p with
  | nil=>rfl
  | cons r p ih=>
    cases h : triple? r with
    | none=>
      simp only [split,h,coeff,List.map_cons,List.sum_cons]
      rw [show chargeAt r s=(if r.1=s then r.2 else 0) by simp [chargeAt,h],←ih]
      ring
    | some t=>
      simp only [split,h,List.map_cons,List.sum_cons]
      rw [show chargeAt r s=coeff t.pairs s by simp [chargeAt,h],←ih]
      ring

private theorem remainder (s : Finset (Fin n)) (i j : Fin n) (ne : i≠j) (hi : i∈s) (hj : j∈s)
    (three : s.card=3) : ∃k,(s.erase i).erase j={k} ∧ insert k {i,j}=s := by
  obtain ⟨k,single⟩:=Finset.card_eq_one.mp (show ((s.erase i).erase j).card=1 by
    rw [Finset.card_erase_of_mem (by simp [Ne.symm ne,hj]),Finset.card_erase_of_mem hi,three])
  refine ⟨k,single,?_⟩
  have source : insert i (insert j ((s.erase i).erase j))=s := by
    rw [Finset.insert_erase (by simp [Ne.symm ne,hj]),Finset.insert_erase hi]
  rw [single] at source
  calc insert k {i,j} = {i,j,k} := by ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
       _ = s := source

private theorem term_charge (p : Terms n) (r : Term n) (i j : Fin n) (ne : i≠j)
    (small : r.1.card≤3) (canonical : coeff p r.1=r.2) :
    faceTerm r i j (extremal p i j)=chargeAt r {i,j} := by
  have both_iff : i∈r.1 ∧ j∈r.1 ↔ ({i,j}:Finset (Fin n))⊆r.1 := pair_subset.symm
  cases h : triple? r with
  | none=>
    have low:=noncubic r h small
    by_cases both : i∈r.1 ∧ j∈r.1
    · have eq:=Finset.eq_of_subset_of_card_le (both_iff.mp both) (low.trans_eq (Finset.card_pair ne).symm)
      simp [faceTerm,chargeAt,h,←eq,mono,ne,Ne.symm ne]
    · have diff : r.1≠{i,j} := fun eq=>both (by rw [eq]; simp)
      simp [faceTerm,chargeAt,h,both,diff]
  | some t=>
    obtain ⟨support,cost,ab,ac,bc⟩:=triple_spec r t h
    simp only [chargeAt,h]
    rw [triple_pair t i j ne ab ac bc,←support,←cost]
    by_cases both : i∈r.1 ∧ j∈r.1
    · have three : r.1.card=3 := by rw [support]; simp [ab,ac,bc]
      obtain ⟨k,rest,known⟩:=remainder r.1 i j ne both.1 both.2 three
      by_cases positive : 0<r.2
      · simp [faceTerm,both,rest,mono,extremal,known,canonical,positive,max_eq_left positive.le]
      · simp [faceTerm,both,rest,mono,extremal,known,canonical,positive,max_eq_right (le_of_not_gt positive)]
    · simp [faceTerm,both]

private theorem term_le_charge (r : Term n) (i j : Fin n) (ne : i≠j)
    (x : Fin n→Bool) (small : r.1.card≤3) : faceTerm r i j x≤chargeAt r {i,j} := by
  cases h : triple? r with
  | none=>
    by_cases both : i∈r.1 ∧ j∈r.1
    · have eq:=Finset.eq_of_subset_of_card_le (pair_subset.mpr both)
        ((noncubic r h small).trans_eq (Finset.card_pair ne).symm)
      simp [faceTerm,chargeAt,h,←eq,mono,ne,Ne.symm ne]
    · have diff : r.1≠{i,j} := fun eq=>both (by rw [eq]; simp)
      simp [faceTerm,chargeAt,h,both,diff]
  | some t=>
    obtain ⟨support,cost,ab,ac,bc⟩:=triple_spec r t h
    simp only [chargeAt,h]
    rw [triple_pair t i j ne ab ac bc,←support,←cost]
    by_cases both : i∈r.1 ∧ j∈r.1
    · simp only [faceTerm,if_pos both,mono]
      split
      · simpa only [mul_one] using le_max_left r.2 0
      · simpa only [mul_zero] using le_max_right r.2 0
    · simp [faceTerm,both]

/-- This upper bound also holds on uncollected inputs. Distinct supports
are needed to attain the sum of the separate positive contributions. -/
theorem face_le (p : Terms n) (degreeThree : ∀t∈p,t.1.card≤3)
    (i j : Fin n) (ne : i≠j) (x : Fin n→Bool) :
    curvature (fun y=>evaluate y p) i j x≤coeff (adjusted (split p)) {i,j} := by
  rw [summed_face _ i j ne,adjusted_coeff,split_charge]
  exact List.sum_le_sum (fun r hr=>term_le_charge r i j ne x (degreeThree r hr))

private theorem own_coeff (p : Terms n) (distinct : (p.map Prod.fst).Nodup) (r : Term n) (m : r∈p) :
    coeff p r.1=r.2 := by
  induction p with
  | nil=>simp at m
  | cons t ts ih=>
    have nd:=List.nodup_cons.mp distinct
    rcases List.mem_cons.mp m with eq|tail
    · subst r
      simp [coeff,coeff_absent ts t.1 nd.1]
    · have different : t.1≠r.1 := by
        intro eq
        apply nd.1
        rw [eq]
        exact List.mem_map_of_mem (f:=Prod.fst) tail
      simp [coeff,different,ih nd.2 tail]

/-- A single choice of the other bits maximizes each incident cubic
contribution simultaneously, even if the monomials came from measurements. -/
theorem extremal_face_terms (p : Terms n) (degreeThree : ∀t∈p,t.1.card≤3)
    (distinct : (p.map Prod.fst).Nodup) (i j : Fin n) (ne : i≠j) :
    curvature (fun x=>evaluate x p) i j (extremal p i j)=coeff (adjusted (split p)) {i,j} := by
  rw [summed_face _ i j ne,adjusted_coeff,split_charge]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r mem
  exact term_charge p r i j ne (degreeThree r mem) (own_coeff p distinct r mem)

theorem extremal_face (F : Formula n) (degreeThree : ∀t∈table F,t.1.card≤3) (i j : Fin n) (ne : i≠j) :
    curvature (fun x=>(EqualityChainCut.violations F x:ℤ)) i j (extremal (table F) i j)=
      coeff (adjusted (compile F)) {i,j} := by
  have point : (fun x=>(EqualityChainCut.violations F x:ℤ))=fun x=>evaluate x (table F) :=
    funext (fun x=>(ClauseEnergyPolynomial.table_exact F x).symm)
  rw [point]
  exact extremal_face_terms _ degreeThree (ClauseEnergyPolynomial.distinct_supports F) i j ne

private theorem base_small (p : Terms n) (degreeThree : ∀t∈p,t.1.card≤3) :
    ∀t∈(split p).base,t.1.card≤2 := by
  induction p with
  | nil=>simp [split]
  | cons r p ih=>
    have rest:=ih (fun t m=>degreeThree t (.tail _ m))
    cases h : triple? r with
    | none=>
      rw [split,h]
      intro t ht
      rcases List.mem_cons.mp ht with eq|tail
      · rw [eq]; exact noncubic r h (degreeThree r (.head _))
      · exact rest t tail
    | some t=>simpa [split,h] using rest

/-- Semantic submodularity suffices for the graph-cut algorithm on canonical cubics. -/
theorem recognize_split_of_submodular (p : Terms n) (degreeThree : ∀t∈p,t.1.card≤3)
    (distinct : (p.map Prod.fst).Nodup) (sm : Submodular (fun x=>evaluate x p)) :
    recognize (split p)=true := by
  apply recognize_of_coefficients _ (base_small p degreeThree)
  intro s two
  obtain ⟨i,j,ne,eq⟩:=Finset.card_eq_two.mp two
  rw [eq,←adjusted_coeff,←extremal_face_terms p degreeThree distinct i j ne]
  exact sm i j ne _

theorem recognize_split_iff (p : Terms n) (degreeThree : ∀t∈p,t.1.card≤3)
    (distinct : (p.map Prod.fst).Nodup) :
    recognize (split p)=true ↔ Submodular (fun x=>evaluate x p) := by
  refine ⟨?_,recognize_split_of_submodular p degreeThree distinct⟩
  intro ok i j ne x
  exact (face_le p degreeThree i j ne x).trans
    ((coeff_good _ (fun t m=>of_decide_eq_true (List.all_eq_true.mp ok t m)) _).2 (Finset.card_pair ne))

/-- A rejected canonical cubic has a positive-curvature face, with every
remaining bit given by the explicit coefficient-sign rule. -/
theorem rejected_face (p : Terms n) (degreeThree : ∀t∈p,t.1.card≤3) (distinct : (p.map Prod.fst).Nodup)
    (bad : recognize (split p)=false) :
    ∃ i j, i≠j ∧ 0<curvature (fun x=>evaluate x p) i j (extremal p i j) := by
  by_contra h
  apply Bool.noConfusion ((recognize_split_of_submodular p degreeThree distinct ?_).symm.trans bad)
  intro i j ne x
  apply (face_le p degreeThree i j ne x).trans
  rw [←extremal_face_terms p degreeThree distinct i j ne]
  exact le_of_not_gt (fun pos=>h ⟨i,j,ne,pos⟩)

theorem of_semantic (F : Formula n) (degreeThree : ∀t∈table F,t.1.card≤3)
    (sm : Submodular (fun x=>(EqualityChainCut.violations F x:ℤ))) : recognized F=true := by
  apply recognize_split_of_submodular _ degreeThree (ClauseEnergyPolynomial.distinct_supports F)
  simpa only [ClauseEnergyPolynomial.table_exact] using sm

theorem of_submodular (F : Formula n) (width : Width F 3)
    (sm : Submodular (fun x=>(EqualityChainCut.violations F x:ℤ))) : recognized F=true :=
  of_semantic F (fun r h=>(ClauseEnergyPolynomial.record_bounds F 3 width r.1 r.2 h).1) sm

theorem recognized_iff (F : Formula n) (width : Width F 3) :
    recognized F=true ↔ Submodular (fun x=>(EqualityChainCut.violations F x:ℤ)) := by
  have h:=recognize_split_iff (table F)
    (fun r m=>(ClauseEnergyPolynomial.record_bounds F 3 width r.1 r.2 m).1)
    (ClauseEnergyPolynomial.distinct_supports F)
  simpa only [ClauseEnergyPolynomial.table_exact] using h

end PhysicalPnp.ClauseCubicCut
