import PhysicalPnp.ClauseConditionedRaw
import PhysicalPnp.ClauseOccurrenceQuotientPacking

/-! A growing control. Every data variable occurs in a four-site residual clause
whose other three literals are disabled by the public affine part. Private witness
values and the formula on the data may both vary from file to file. -/
namespace PhysicalPnp.ClauseConditioned.Family

open Std.Sat (CNF)
open ClauseLocalAffine (Bits Satisfies Closed xor3)
open ClauseFrontierAffine (constraints residual)
open ClauseLocalBlocks (scope fiber)
open ClauseFrontierFlatCount (Lit pinned_iff)

private theorem closed_one (h : m=1) (f : Bits m→Bool) : Closed f := by
  subst m
  intro x y z hx hy hz
  have choose : xor3 x y z 0=x 0 ∨ xor3 x y z 0=y 0 ∨ xor3 x y z 0=z 0 := by
    unfold xor3
    cases x 0 <;> cases y 0 <;> cases z 0 <;> decide
  have ext (u : Bits 1) (same : xor3 x y z 0=u 0) : xor3 x y z=u := by
    funext i
    rw [Subsingleton.elim i 0]
    exact same
  obtain h|h|h := choose
  · rwa [ext x h]
  · rwa [ext y h]
  · rwa [ext z h]

/-- An original singleton clause constrains every candidate produced by the public
extractor, even if other clauses use the same name or the same singleton scope. -/
theorem unit_in_base (F : CNF (Fin n)) (i : Fin n) (v : Bool) (unit : [(i,v)]∈F)
    (x : Bits n) (candidate : Satisfies (constraints F) x) : x i=v := by
  let s : Finset (Fin n) := {i}
  have small : s.card≤3 := by simp [s]
  let B := ClauseLocalBlocks.build s small (fiber F s)
  have one : B.address.length=1 := by simp [B,s,ClauseLocalBlocks.build]
  have scopeEq : scope [(i,v)]=s := by simp [scope,s]
  have member := (ClauseLocalBlocks.group_mem F B).mpr
    ⟨s,(ClauseLocalBlocks.key_mem F s).mpr ⟨[(i,v)],unit,scopeEq⟩,small,rfl⟩
  have hull :=  (ClauseLocalAffine.system_iff _ x).mp candidate B member
  have t := ((ClauseLocalAffine.exact_iff_closed B.table.get).mpr (closed_one one B.table.get) _).mp hull
  have good := (ClauseLocalBlocks.build_read F s small x).symm.trans t
  have atUnit := List.all_eq_true.mp good [(i,v)] (List.mem_filter.mpr ⟨unit,decide_eq_true scopeEq⟩)
  simpa [CNF.Clause.eval] using atUnit

abbrev Names (m n : ℕ) := (Fin m ⊕ Fin 3) ≃ Fin n

def data (e : Names m n) (i : Fin m) := e (.inl i)
def guard (e : Names m n) (j : Fin 3) := e (.inr j)

def guards (e : Names m n) : CNF (Fin n) := (List.finRange 3).map (fun j=>[(guard e j,false)])
def wide (e : Names m n) (i : Fin m) (b : Bool) : CNF.Clause (Fin n) :=
  [(data e i,b),(guard e 0,true),(guard e 1,true),(guard e 2,true)]

def formula (e : Names m n) (H : CNF (Fin m)) (want : Bits m) : CNF (Fin n) :=
  H.relabel (data e) ++ guards e ++ (List.finRange m).map (fun i=>wide e i (want i))

def witness (e : Names m n) (want : Bits m) (v : Fin n) :=
  Sum.elim want (fun _=>false) (e.symm v)

@[simp] theorem witness_data (e : Names m n) (want : Bits m) (i : Fin m) :
    witness e want (data e i)=want i := by simp [witness,data]

@[simp] theorem witness_guard (e : Names m n) (want : Bits m) (i : Fin 3) :
    witness e want (guard e i)=false := by simp [witness,guard]

theorem guard_mem (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (j : Fin 3) :
    [(guard e j,false)]∈formula e H want := by simp [formula,guards]

theorem wide_mem (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (i : Fin m) :
    wide e i (want i)∈formula e H want := by simp [formula]

theorem wide_residual (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (i : Fin m) :
    wide e i (want i)∈residual (formula e H want) := by
  have card : (scope (wide e i (want i))).card=4 := by
    simp [scope,wide,data,guard]
  apply (ClauseFrontierAffine.residual_mem ..).mpr ⟨wide_mem ..,?_⟩
  simp [ClauseFrontierAffine.known,card]

theorem guard_fixed (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (x : Bits n)
    (base : Satisfies (constraints (formula e H want)) x) (j : Fin 3) : x (guard e j)=false :=
  unit_in_base _ _ _ (guard_mem ..) _ base

theorem wide_eval (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (x : Bits n)
    (base : Satisfies (constraints (formula e H want)) x) (i : Fin m) :
    (wide e i (want i)).eval x=(x (data e i)==want i) := by
  simp [wide,CNF.Clause.eval,guard_fixed e H want x base]

/-- The counts discover all desired signs. They were not supplied to the solver. -/
theorem pins_data (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (i : Fin m) :
    (data e i,want i)∈forced (constraints (formula e H want)) (residual (formula e H want)) := by
  apply (mem_forced ..).mpr
  apply (blocked_iff ..).mpr ⟨wide e i (want i),wide_residual ..,?_⟩
  intro x base wrong
  rw [wide_eval e H want x base i,wrong]
  change ((!want i) == want i)=false
  cases want i <;> rfl

private theorem word_ext (e : Names m n) (want : Bits m) (x : Bits n)
    (dat : ∀i,x (data e i)=want i) (dummy : ∀j,x (guard e j)=false) : x=witness e want := by
  funext v
  obtain ⟨t,rfl⟩ := e.surjective v
  cases t with
  | inl i => exact (dat i).trans (witness_data e want i).symm
  | inr j => exact (dummy j).trans (witness_guard e want j).symm

theorem model (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (x : Bits n) :
    (formula e H want).eval x=true ↔ H.eval want=true ∧ x=witness e want := by
  constructor
  · intro sat
    have base := ClauseFrontierAffine.needed _ x sat
    have dat (i : Fin m) : x (data e i)=want i := by
      apply beq_iff_eq.mp
      rw [←wide_eval e H want x base i]
      exact List.all_eq_true.mp sat _ (wide_mem ..)
    have first : (H.relabel (data e)).eval x=true := List.all_eq_true.mpr
      (fun c hc=>List.all_eq_true.mp sat c (by simp [formula,hc]))
    have comp : x ∘ data e=want := funext dat
    exact ⟨by simpa [CNF.eval_relabel,comp] using first,word_ext e want x dat (guard_fixed e H want x base)⟩
  · rintro ⟨yes,rfl⟩
    have comp : witness e want ∘ data e=want := funext (witness_data e want)
    simp [formula,CNF.eval,guards,wide,CNF.Clause.eval,List.all_map,Function.comp_def,
      CNF.relabel,CNF.Clause.relabel] at yes ⊢
    exact yes

/-- The solver is complete here even if the original H contains genuinely nonlinear
residual clauses. The discovered values already determine every data and guard bit. -/
theorem decision (e : Names m n) (H : CNF (Fin m)) (want : Bits m) :
    (solve (formula e H want)).isSome=H.eval want := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    obtain ⟨v,found⟩ := Option.isSome_iff_exists.mp hit
    exact ((model ..).mp (sound _ v found)).1
  · intro yes
    let F := formula e H want
    let x := witness e want
    have sat : F.eval x=true := (model ..).mpr ⟨yes,rfl⟩
    have base := ClauseFrontierAffine.needed F x sat
    have rest := (ClauseFrontierAffine.substitution F x base).symm.trans sat
    obtain ⟨v,found⟩ := ClauseFrontierAffine.gaussian_complete (safe _ _ x base rest)
    obtain ⟨candidate,got⟩ := (pinned_iff ..).mp (ClauseFrontierAffine.gaussian_sound found)
    have same := word_ext e want v.get (fun i=>got _ (pins_data e H want i)) (guard_fixed e H want _ candidate)
    change (check F (constraints F) (residual F)).isSome=true
    exact Option.isSome_iff_exists.mpr ⟨v,Option.filter_eq_some.mpr ⟨found,same.symm ▸ sat⟩⟩

end PhysicalPnp.ClauseConditioned.Family
