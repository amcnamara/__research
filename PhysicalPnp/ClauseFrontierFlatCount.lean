import PhysicalPnp.ClauseFrontierAffineSearch
import PhysicalPnp.ClauseFrontierFlatCountRank

/-! A clause fails when every literal has its opposite value. Within a public
affine system, intersections of failures are therefore counted by pinned
linear equations. One Gaussian factorization gives the rank and checks the
right-hand side. An independent chart proves the same answer by parametrization.
Finite assignment sets below specify its result and never enter the evaluator. -/
namespace PhysicalPnp.ClauseFrontierFlatCount

open ClauseLocalAffine
open ClauseFrontierAffine (Data chart chart_rows chart_complete)
open Std.Sat (CNF)

def space (es : List (Equation n)) : Finset (Bits n) :=
  Finset.univ.filter (fun x=>es.all (fun e=>ClauseWalsh.parity e.1 x==e.2))

@[simp] theorem mem_space (es : List (Equation n)) (x : Bits n) : x∈space es ↔ Satisfies es x := by
  simp [space,Satisfies,holds]

def chartCount (es : List (Equation n)) : ℕ :=
  match chart es with
  | none => 0
  | some c => 2^c.generators.length

/-- The powerset of affine directions is used only in the proof. -/
theorem chartCount_eq (es : List (Equation n)) : chartCount es=(space es).card := by
  classical
  cases hc : chart es with
  | none =>
    have empty : space es=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
      intro x mem; obtain ⟨c,hit⟩ := chart_complete es x ((mem_space ..).mp mem)
      rw [hc] at hit; contradiction)
    simp [chartCount,hc,empty]
  | some c =>
    have prop := chart_rows hc
    have same : (c.rows.toFinset.image Vector.get)=space es := by
      ext x
      rw [Finset.mem_image,mem_space]
      constructor
      · rintro ⟨v,h,rfl⟩; exact (prop.2 v).mp (List.mem_toFinset.mp h)
      · intro ok
        let v := Vector.ofFn x
        have eq : v.get=x := by funext i; simp [v,Vector.get]
        exact ⟨v,List.mem_toFinset.mpr ((prop.2 v).mpr (eq ▸ ok)),eq⟩
    have inject : Function.Injective (Vector.get : Data n→Bits n) :=
      fun u v h=>Vector.ext (fun i hi=>congrFun h ⟨i,hi⟩)
    rw [chartCount,hc,←same,Finset.card_image_of_injective _ inject,List.toFinset_card_of_nodup prop.1,
      ClauseFrontierAffine.Chart.rows_length]

/-- Production count using one factorization and a binary shift. -/
def affineCount (es : List (Equation n)) := (Rank.report es).value

theorem affineCount_eq (es : List (Equation n)) : affineCount es=(space es).card := by
  let e : ↥(space es) ≃ Rank.Fiber (lhs es) (rhs es).get :=
    Equiv.subtypeEquivRight (fun x=>(mem_space es x).trans (equations_iff es x))
  exact (Rank.report_card es).trans ((Fintype.card_congr e).symm.trans (Fintype.card_coe _))

theorem agrees_with_chart (es : List (Equation n)) : affineCount es=chartCount es :=
  (affineCount_eq es).trans (chartCount_eq es).symm

theorem affineCount_le (es : List (Equation n)) : affineCount es≤2^n := by
  rw [affineCount_eq]; simpa [Bits] using (space es).card_le_univ

abbrev Lit (n : ℕ) := Fin n × Bool

def pin (l : Lit n) : Equation n := ({l.1},l.2)

def pinned (es : List (Equation n)) (lits : List (Lit n)) : List (Equation n) := es ++ lits.map pin

theorem pinned_iff (es : List (Equation n)) (lits : List (Lit n)) (x : Bits n) :
    Satisfies (pinned es lits) x ↔ Satisfies es x ∧ ∀l∈lits,x l.1=l.2 := by
  simp [pinned,Satisfies,pin,holds,or_imp,forall_and]

/-- Pins include repeated names, in either polarity. -/
theorem pinned_count (es : List (Equation n)) (lits : List (Lit n)) :
    affineCount (pinned es lits)=((space es).filter (fun x=>lits.all (fun l=>x l.1==l.2))).card := by
  rw [affineCount_eq]; congr 1; ext x
  simp [pinned_iff]

def contrary (l : Lit n) : Lit n := (l.1,!l.2)
def failedPins (cs : List (CNF.Clause (Fin n))) := cs.flatMap (List.map contrary)
def failureCount (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) := affineCount (pinned es (failedPins cs))

def failures (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) :=
  (space es).filter (fun x=>cs.all (fun c=>!(c.eval x)))

@[simp] theorem mem_failures (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) (x : Bits n) :
    x∈failures es cs ↔ Satisfies es x ∧ ∀c∈cs,c.eval x=false := by simp [failures]

private theorem opposite (a b : Bool) : a = !b ↔ (a==b)=false := by cases a <;> cases b <;> decide

theorem fail_iff (cs : List (CNF.Clause (Fin n))) (x : Bits n) :
    (∀l∈failedPins cs,x l.1=l.2) ↔ ∀c∈cs,c.eval x=false := by
  constructor
  · intro chosen c hc; apply List.any_eq_false.mpr
    intro l hl; have eq := chosen (contrary l) (List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩)
    change x l.1 = !l.2 at eq
    have low := (opposite _ _).mp eq
    change ¬(x l.1 == l.2)=true; rw [low]; decide
  · intro all_ v hv
    obtain ⟨c,hc,inside⟩ := List.mem_flatMap.mp hv
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inside
    have low := List.any_eq_false.mp (all_ c hc) l hl
    change x l.1 = !l.2
    apply (opposite _ _).mpr
    change ¬(x l.1 == l.2)=true at low
    cases h : (x l.1 == l.2) <;> simp_all

theorem failureCount_eq (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) :
    failureCount es cs=(failures es cs).card := by
  rw [failureCount,affineCount_eq]; congr 1; ext x
  rw [mem_space,mem_failures,pinned_iff,fail_iff]

@[simp] theorem failures_nil (es : List (Equation n)) : failures es []=space es := by ext; simp

theorem failures_cons (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) (c : CNF.Clause (Fin n)) :
    failures es (c::cs)=(failures es cs).filter (fun x=>!(c.eval x)) := by
  ext x; simp [and_assoc,and_left_comm,and_comm]

/-- The third failure is required on every assignment in the intersection.
An empty premise intersection satisfies this implication. -/
def forcesFailure (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) (c : CNF.Clause (Fin n)) :=
  failureCount es (c::cs) == failureCount es cs

theorem forcesFailure_iff (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) (c : CNF.Clause (Fin n)) :
    forcesFailure es cs c=true ↔ ∀x∈failures es cs,c.eval x=false := by
  rw [forcesFailure,beq_iff_eq,failureCount_eq,failureCount_eq,failures_cons]
  constructor
  · intro sizes x hx
    have eq := Finset.eq_of_subset_of_card_le (Finset.filter_subset ..) sizes.ge
    have mem := eq.symm ▸ hx
    simpa using (Finset.mem_filter.mp mem).2
  · intro all_
    have eq : (failures es cs).filter (fun x=>!(c.eval x))=failures es cs :=
      Finset.filter_true_of_mem (fun x hx=>by simp [all_ x hx])
    rw [eq]

theorem forces_pair_iff (es : List (Equation n)) (a b c : CNF.Clause (Fin n)) :
    forcesFailure es [a,b] c=true ↔
      ∀x,Satisfies es x→a.eval x=false→b.eval x=false→c.eval x=false := by
  simp [forcesFailure_iff,and_imp]

/-- The matrix has one extra equation per failed literal occurrence. -/
theorem pinned_size (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) :
    (pinned es (failedPins cs)).length=es.length+(cs.map List.length).sum := by
  simp [pinned,failedPins,List.length_flatMap,List.map_map,Function.comp_def]

theorem failureCount_pos (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) :
    0<failureCount es cs ↔ ∃x,Satisfies es x ∧ ∀c∈cs,c.eval x=false := by
  rw [failureCount_eq,Finset.card_pos]
  exact ⟨fun ⟨x,h⟩=>⟨x,(mem_failures ..).mp h⟩,fun ⟨x,h⟩=>⟨x,(mem_failures ..).mpr h⟩⟩

/-- Clause/pin construction and the binary count are included in indexed
work. A complete returned natural requires at most n+1 binary digits. -/
def failureReport (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) : Rank.Report :=
  let p := failedPins cs
  let fit := Rank.report (pinned es p)
  ⟨fit.value,fit.fits,fit.work+6*p.length+3*cs.length+2*es.length+4⟩

theorem failure_report (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) :
    let r := failureReport es cs
    let a := (cs.map List.length).sum
    r.value=failureCount es cs ∧ r.fits=1 ∧
    r.work≤Rank.bound n (es.length+a)+6*a+3*cs.length+2*es.length+4 := by
  have h := Rank.report_work (pinned es (failedPins cs))
  rw [pinned_size] at h
  have len : (failedPins cs).length=(cs.map List.length).sum := by
    simp [failedPins,List.length_flatMap,List.map_map,Function.comp_def]
  refine ⟨rfl,rfl,?_⟩
  change (Rank.report (pinned es (failedPins cs))).work+6*(failedPins cs).length+3*cs.length+2*es.length+4≤_
  rw [len]; omega

theorem count_bits (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) :
    (failureCount es cs).size≤n+1 := by
  have cap := Nat.size_le_size (affineCount_le (pinned es (failedPins cs)))
  simpa [failureCount,Nat.size_pow] using cap

def failureBound (n e c a : ℕ) := Rank.bound n (e+a)+6*a+3*c+2*e+4

structure Containment where
  value : Bool
  fits : ℕ
  work : ℕ

/-- Two independent small systems suffice even if their failure sets
intersect in exponentially many assignments. -/
def containmentReport (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) (c : CNF.Clause (Fin n)) :
    Containment :=
  let a := failureReport es cs
  let b := failureReport es (c::cs)
  ⟨b.value==a.value,b.fits+a.fits,b.work+a.work+n+2⟩

theorem containment_report (es : List (Equation n)) (cs : List (CNF.Clause (Fin n))) (c : CNF.Clause (Fin n)) :
    let job := containmentReport es cs c
    let num := (cs.map List.length).sum
    job.value=forcesFailure es cs c ∧ job.fits=2 ∧ job.work≤
      failureBound n es.length (cs.length+1) (c.length+num)+failureBound n es.length cs.length num+n+2 := by
  have a := (failure_report es cs).2.2
  have b := (failure_report es (c::cs)).2.2
  simp only [List.map_cons,List.sum_cons,List.length_cons] at b
  exact ⟨rfl,rfl,Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add b a) n) 2⟩

end PhysicalPnp.ClauseFrontierFlatCount
