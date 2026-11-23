import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Syntactically restrict an ordinary CNF by one public variable. A matching
literal drops its whole clause. Otherwise each occurrence of that variable
is erased, preserving every remaining literal and clause in source order. -/
namespace PhysicalPnp.ClausePairBlindRestriction

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
variable [DecidableEq α]

def row (u : α) (b : Bool) (c : CNF.Clause α) : Option (CNF.Clause α) :=
  if (u,b)∈c then none else some (c.filter (fun l=>decide (l.1≠u)))

def restrict (F : CNF α) (u : α) (b : Bool) : CNF α := F.filterMap (row u b)

@[simp] theorem row_nil (u : α) (b : Bool) : row u b []=some [] := by simp [row]

theorem row_cons (u v : α) (b a : Bool) (c : CNF.Clause α) :
    row u b ((v,a)::c)=if v=u then (if a=b then none else row u b c)
      else (row u b c).map ((v,a)::·) := by
  by_cases same : v=u <;> by_cases hit : a=b <;> by_cases mem : (u,b)∈c <;>
    simp_all [row,eq_comm]

theorem eval_row (u : α) (b : Bool) (x : α→Bool) (c : CNF.Clause α) :
    (row u b c).elim true (CNF.Clause.eval x)=c.eval (Function.update x u b) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    obtain ⟨v,a⟩ := l
    by_cases same : v=u
    · subst v
      by_cases hit : a=b
      · subst a; simp [row_cons]
      · have off : (b==a)=false := by simpa using (Ne.symm hit : b≠a)
        rw [row_cons,if_pos rfl,if_neg hit,CNF.Clause.eval_cons]
        simpa only [Function.update_self,off,Bool.false_or] using ih
    · cases h : row u b c with
      | none => simpa [row_cons,same,h,Function.update_of_ne same] using congrArg ((x v==a) || ·) ih
      | some r => simpa [row_cons,same,h,Function.update_of_ne same] using congrArg ((x v==a) || ·) ih

theorem eval_restrict (F : CNF α) (u : α) (b : Bool) (x : α→Bool) :
    (restrict F u b).eval x=F.eval (Function.update x u b) := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    have val := eval_row u b x c
    cases h : row u b c <;> simp [restrict,h] at val ih ⊢ <;> simp_all

theorem subset (F G : CNF α) (incl : G⊆F) (u : α) (b : Bool) :
    restrict G u b⊆restrict F u b := by
  intro c member
  obtain ⟨d,source,kept⟩ := List.mem_filterMap.mp member
  exact List.mem_filterMap.mpr ⟨d,incl source,kept⟩

theorem row_perm (c d r : CNF.Clause α) (perm : c.Perm d) (u : α) (b : Bool) (hit : row u b c=some r) :
    ∃s,row u b d=some s ∧ r.Perm s := by
  by_cases killed : (u,b)∈c
  · simp [row,killed] at hit
  · have no : (u,b)∉d := fun h=>killed (perm.mem_iff.mpr h)
    simp [row,killed] at hit
    exact ⟨_,by simp [row,no],hit ▸ perm.filter _⟩

theorem row_relabel [DecidableEq β] (f : α ↪ β) (u : α) (b : Bool) (c : CNF.Clause α) :
    row (f u) b (c.relabel f)=(row u b c).map (fun r=>r.relabel f) := by
  induction c with
  | nil => simp [CNF.Clause.relabel]
  | cons l c ih =>
    obtain ⟨v,a⟩ := l
    change row (f u) b ((f v,a)::CNF.Clause.relabel f c)=_
    by_cases same : v=u
    · subst v; by_cases hit : a=b <;> simp [row_cons,hit,ih]
    · have diff : f v≠f u := fun h=>same (f.injective h)
      rw [row_cons,row_cons,if_neg diff,if_neg same,ih]
      cases row u b c <;> rfl

theorem relabel [DecidableEq β] (f : α ↪ β) (F : CNF α) (u : α) (b : Bool) :
    restrict (F.relabel f) (f u) b=(restrict F u b).relabel f := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    cases h : row u b c <;> simp [restrict,CNF.relabel,row_relabel,h] at ih ⊢ <;> exact ih

/-- A single eager pass with at most three local decisions per literal. -/
def meterRow (u : α) (b : Bool) : CNF.Clause α→Meter (Option (CNF.Clause α))
  | [] => ⟨some [],1⟩
  | (v,a)::cs =>
    if v=u then
      if a=b then ⟨none,3⟩ else
        let tail := meterRow u b cs
        ⟨tail.value,tail.work+3⟩
    else
      let tail := meterRow u b cs
      ⟨tail.value.map ((v,a)::·),tail.work+3⟩

theorem meterRow_value (u : α) (b : Bool) (c : CNF.Clause α) : (meterRow u b c).value=row u b c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    obtain ⟨v,a⟩ := l
    by_cases same : v=u <;> by_cases hit : a=b <;> simp [meterRow,row_cons,same,hit,ih]

theorem meterRow_work (u : α) (b : Bool) (c : CNF.Clause α) : (meterRow u b c).work≤3*c.length+1 := by
  induction c with
  | nil => exact Nat.le_refl 1
  | cons l c ih =>
    obtain ⟨v,a⟩ := l
    by_cases same : v=u <;> by_cases hit : a=b <;> simp [meterRow,same,hit] <;> omega

def report (F : CNF α) (u : α) (b : Bool) : Meter (CNF α) :=
  match F with
  | [] => ⟨[],1⟩
  | c::cs =>
    let head := meterRow u b c
    let tail := report cs u b
    ⟨match head.value with | some d=>d::tail.value | none=>tail.value,head.work+tail.work+1⟩

theorem report_value (F : CNF α) (u : α) (b : Bool) : (report F u b).value=restrict F u b := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    cases h : row u b c <;> simp [report,restrict,meterRow_value,h] at ih ⊢ <;> exact ih

theorem report_work (F : CNF α) (u : α) (b : Bool) : (report F u b).work≤4*LocalCNF.records F+1 := by
  induction F with
  | nil => exact Nat.le_refl 1
  | cons c F ih =>
    have head := meterRow_work u b c
    change (meterRow u b c).work+(report F u b).work+1≤4*(1+c.length+LocalCNF.records F)+1
    omega

end PhysicalPnp.ClausePairBlindRestriction
