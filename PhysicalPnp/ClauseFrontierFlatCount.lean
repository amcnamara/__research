import PhysicalPnp.ClauseFrontierAffineSearch

/-! A clause fails when every literal has its opposite value. Within a public
affine system, intersections of failures are therefore counted by pinned
linear equations. The evaluator uses coordinate probes and a power of two.
Finite assignment sets below specify its result and never enter the evaluator. -/
namespace PhysicalPnp.ClauseFrontierFlatCount

open ClauseLocalAffine
open ClauseFrontierAffine (Data chart chart_rows chart_complete)
open Std.Sat (CNF)

def space (es : List (Equation n)) : Finset (Bits n) :=
  Finset.univ.filter (fun x=>es.all (fun e=>ClauseWalsh.parity e.1 x==e.2))

@[simp] theorem mem_space (es : List (Equation n)) (x : Bits n) : x∈space es ↔ Satisfies es x := by
  simp [space,Satisfies,holds]

def affineCount (es : List (Equation n)) : ℕ :=
  match chart es with
  | none => 0
  | some c => 2^c.generators.length

/-- The powerset of affine directions is used only in the proof. -/
theorem affineCount_eq (es : List (Equation n)) : affineCount es=(space es).card := by
  classical
  cases hc : chart es with
  | none =>
    have empty : space es=∅ := Finset.eq_empty_iff_forall_not_mem.mpr (by
      intro x mem; obtain ⟨c,hit⟩ := chart_complete es x ((mem_space ..).mp mem)
      rw [hc] at hit; contradiction)
    simp [affineCount,hc,empty]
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
    rw [affineCount,hc,←same,Finset.card_image_of_injective _ inject,List.toFinset_card_of_nodup prop.1,
      ClauseFrontierAffine.Chart.rows_length]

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

end PhysicalPnp.ClauseFrontierFlatCount
