import PhysicalPnp.UniqueProbeTranscript
import Mathlib.Data.Matrix.Notation

/-! Matching controls when every label has an individually readable query.
The reader splits a public enumeration into two halves and can halt at
the first positive test. A single fair three-way seed attains both the
expected baseline bound and the worst-case query bound. -/
namespace PhysicalPnp.UniqueProbeTranscript

variable {T Q R 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- Query in public list order and halt at the first positive test. -/
def scan (query : T→Q) (read : T→R→Bool) : List T→Tree Q R
  | [] => .leaf false
  | i::is => .ask (query i) (fun r=>if read i r then .leaf true else scan query read is)

theorem scan_no (query : T→Q) (read : T→R→Bool) (keys : List T) (base : Q→R)
    (neg : ∀i,read i (base (query i))=false) :
    (scan query read keys).run base=false ∧ (scan query read keys).cost base=keys.length := by
  induction keys with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    simpa only [scan,Tree.run,Tree.cost,Tree.trace,neg,Bool.false_eq_true,if_false,List.length_cons,
      Nat.add_right_cancel_iff] using ih

theorem scan_result [DecidableEq T] (query : T→Q) (read : T→R→Bool) (keys : List T)
    (yes : T→Q→R) (check : ∀i j,read j (yes i (query j))=decide (j=i)) (i : T) :
    (scan query read keys).run (yes i)=decide (i∈keys) := by
  induction keys with
  | nil => simp [scan,Tree.run]
  | cons j js ih =>
    by_cases eq : j=i
    · subst j; simp [scan,Tree.run,check]
    · simp [scan,Tree.run,check,eq,Ne.symm eq,ih]

theorem scan_cost (query : T→Q) (read : T→R→Bool) (keys : List T) (oracle : Q→R) :
    (scan query read keys).cost oracle≤keys.length := by
  induction keys with
  | nil => rfl
  | cons j js ih =>
    cases h : read j (oracle (query j)) <;>
      simp [scan,Tree.cost,Tree.trace,h] at ih ⊢
    exact ih

def three (first second third : Tree Q R) : Mixture (Fin 3) Q R 𝕜 where
  weight _ := 1/3
  nonneg _ := by norm_num
  mass := by norm_num
  tree := ![first,second,third]

theorem three_accept (x y z : Tree Q R) (oracle : Q→R) :
    (three x y z : Mixture (Fin 3) Q R 𝕜).accept oracle=
      (indicator (x.run oracle)+indicator (y.run oracle)+indicator (z.run oracle))/3 := by
  simp [Mixture.accept,three,Fin.sum_univ_succ]
  ring

theorem three_cost (x y z : Tree Q R) (oracle : Q→R) :
    (three x y z : Mixture (Fin 3) Q R 𝕜).expected oracle=
      ((x.cost oracle:𝕜)+y.cost oracle+z.cost oracle)/3 := by
  simp [Mixture.expected,three,Fin.sum_univ_succ]
  ring

/-- Either guess yes immediately, or scan one half of the public enumeration. -/
def capReader (query : T→Q) (read : T→R→Bool) (keys : List T) : Mixture (Fin 3) Q R 𝕜 :=
  three (.leaf true) (scan query read (keys.take (keys.length/2))) (scan query read (keys.drop (keys.length/2)))

theorem cap_expected (query : T→Q) (read : T→R→Bool) (keys : List T)
    (base : Q→R) (neg : ∀i,read i (base (query i))=false) :
    (capReader query read keys : Mixture (Fin 3) Q R 𝕜).expected base=(keys.length:𝕜)/3 := by
  rw [capReader,three_cost,(scan_no query read _ base neg).2,(scan_no query read _ base neg).2,
    show (Tree.leaf true : Tree Q R).cost base=0 from rfl,Nat.cast_zero,zero_add,←Nat.cast_add,
    ←List.length_append,List.take_append_drop]

theorem cap_attained [DecidableEq T] (query : T→Q) (read : T→R→Bool) (keys : List T)
    (all : ∀i,i∈keys) (unique : keys.Nodup) (base : Q→R) (yes : T→Q→R)
    (neg : ∀i,read i (base (query i))=false)
    (check : ∀i j,read j (yes i (query j))=decide (j=i)) :
    let M : Mixture (Fin 3) Q R 𝕜 := capReader query read keys
    M.accept base=1/3 ∧ (∀i,M.accept (yes i)=2/3) ∧ M.expected base=keys.length/3 ∧
      ∀s oracle,(M.tree s).cost oracle≤(keys.length+1)/2 := by
  intro M
  let left := keys.take (keys.length/2)
  let right := keys.drop (keys.length/2)
  have halves : left++right=keys := List.take_append_drop ..
  have distinct : (left++right).Nodup := halves ▸ unique
  have apart := (List.nodup_append.mp distinct).2.2
  refine ⟨?_,fun i=>?_,cap_expected query read keys base neg,fun s oracle=>?_⟩
  · change (three (.leaf true) (scan query read left) (scan query read right) : Mixture (Fin 3) Q R 𝕜).accept base=_
    rw [three_accept,(scan_no _ _ left _ neg).1,(scan_no _ _ right _ neg).1]
    norm_num [Tree.run,indicator]
  · change (three (.leaf true) (scan query read left) (scan query read right) : Mixture (Fin 3) Q R 𝕜).accept (yes i)=_
    rw [three_accept,scan_result _ _ left yes check,scan_result _ _ right yes check]
    have appears : i∈left++right := halves ▸ all i
    rcases List.mem_append.mp appears with h | h
    · have away : i∉right := apart h
      norm_num [Tree.run,indicator,h,away]
    · have away : i∉left := fun mem=>apart mem h
      norm_num [Tree.run,indicator,h,away]
  · fin_cases s
    · exact Nat.zero_le _
    · change (scan query read left).cost oracle≤_
      apply (scan_cost query read left oracle).trans
      simp only [left,List.length_take]
      omega
    · change (scan query read right).cost oracle≤_
      apply (scan_cost query read right oracle).trans
      simp only [right,List.length_drop]
      omega

/-- An exact response can be compared with its publicly calibrated baseline. -/
def changed [DecidableEq R] (query : T→Q) (base : Q→R) (j : T) (r : R) : Bool :=
  decide (r≠base (query j))

theorem changes [DecidableEq T] [DecidableEq R] (query : T→Q) (base : Q→R) (yes : T→Q→R)
    (hit : ∀i,yes i (query i)≠base (query i)) (away : ∀i j,j≠i → yes i (query j)=base (query j)) :
    (∀j,changed query base j (base (query j))=false) ∧
    ∀i j,changed query base j (yes i (query j))=decide (j=i) := by
  refine ⟨fun _=>by simp [changed],fun i j=>?_⟩
  by_cases eq : j=i
  · subst j; simp [changed,hit i]
  · simp [changed,away i j eq,eq]

noncomputable def changedReader [Fintype T] [DecidableEq R] (query : T→Q) (base : Q→R) :
    Mixture (Fin 3) Q R 𝕜 :=
  capReader query (changed query base) Finset.univ.toList

theorem changed_attained [Fintype T] [DecidableEq T] [DecidableEq R]
    (query : T→Q) (base : Q→R) (yes : T→Q→R)
    (hit : ∀i,yes i (query i)≠base (query i)) (away : ∀i j,j≠i → yes i (query j)=base (query j)) :
    let M : Mixture (Fin 3) Q R 𝕜 := changedReader query base
    M.accept base=1/3 ∧ (∀i,M.accept (yes i)=2/3) ∧ M.expected base=Fintype.card T/3 ∧
      ∀s oracle,(M.tree s).cost oracle≤(Fintype.card T+1)/2 := by
  obtain ⟨neg,check⟩ := changes query base yes hit away
  simpa only [changedReader,Finset.length_toList,Finset.card_univ] using
    cap_attained (𝕜:=𝕜) query (changed query base) Finset.univ.toList (by simp) (Finset.nodup_toList _)
      base yes neg check

theorem changed_exact [Fintype T] [DecidableEq T] [DecidableEq R]
    (query : T→Q) (base : Q→R) (yes : T→Q→R)
    (hit : ∀i,yes i (query i)≠base (query i)) (away : ∀i j,j≠i → yes i (query j)=base (query j)) :
    let tree := scan query (changed query base) Finset.univ.toList
    tree.run base=false ∧ (∀i,tree.run (yes i)=true) ∧ tree.cost base=Fintype.card T := by
  obtain ⟨neg,check⟩ := changes query base yes hit away
  obtain ⟨no,cost⟩ := scan_no query (changed query base) Finset.univ.toList base neg
  exact ⟨no,fun i=>by simpa using scan_result query (changed query base) Finset.univ.toList yes check i,
    by simpa only [Finset.length_toList,Finset.card_univ] using cost⟩

end PhysicalPnp.UniqueProbeTranscript
