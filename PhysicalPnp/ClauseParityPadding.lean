import PhysicalPnp.ClauseParityTernary

/-! Embed a formula in a specified number of spin sites and clause slots.
Pin every added spin and fill spare clauses with tautologies so that each
original witness has precisely one extension. -/

namespace PhysicalPnp.ClauseParityPadding

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

def extraPins (n d : ℕ) : Formula d :=
  ((List.finRange d).filter fun j=>n≤j.val).map fun j=>[(j,false)]

def tautology (ref : Fin d) : CNF.Clause (Fin d) := [(ref,true),(ref,false)]

def fit (h : n≤d) (ref : Fin d) (count : ℕ) (F : Formula n) : Formula d :=
  let base := F.relabel (Fin.castLE h) ++ extraPins n d
  base ++ List.replicate (count-base.length) (tautology ref)

def extend (x : Fin n→Bool) (j : Fin d) : Bool :=
  if lt : j.val<n then x ⟨j.val,lt⟩ else false

private theorem pins (x : Fin d→Bool) :
    (extraPins n d).eval x=true ↔ ∀ j : Fin d,n≤j.val → x j=false := by
  simp [extraPins,CNF.eval,List.all_eq_true,CNF.Clause.eval]
  exact forall_congr' fun j=>by by_cases hj : n≤j.val <;> simp_all

private theorem taut (ref : Fin d) (x : Fin d→Bool) : (tautology ref).eval x=true := by
  cases eq : x ref <;> simp [tautology,CNF.Clause.eval,eq]

theorem fit_eval (h : n≤d) (ref : Fin d) (count : ℕ) (F : Formula n) (x : Fin d→Bool) :
    (fit h ref count F).eval x=true ↔
      F.eval (x ∘ Fin.castLE h)=true ∧ ∀ j : Fin d,n≤j.val → x j=false := by
  simp only [fit,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,pins]
  suffices ∀ k,CNF.eval x (List.replicate k (tautology ref))=true by simp [this]
  intro k
  simp only [CNF.eval,List.all_eq_true]
  intro c hc
  rw [List.eq_of_mem_replicate hc]
  exact taut ref x

theorem fit_length (h : n≤d) (ref : Fin d) {count : ℕ} (F : Formula n) (room : F.length+d≤count) :
    (fit h ref count F).length=count := by
  have enough : (extraPins n d).length≤d := by
    simpa only [extraPins,List.length_map,List.length_finRange] using
      (List.length_filter_le (fun j : Fin d=>decide (n≤j.val)) (List.finRange d))
  simp [fit,CNF.relabel]
  omega

theorem fit_width (h : n≤d) (ref : Fin d) (count : ℕ) (F : Formula n)
    (width : ∀ c∈F,c.length≤3) : ∀ c∈fit h ref count F,c.length≤3 := by
  intro c mem
  simp only [fit,CNF.relabel,List.mem_append,List.mem_map,extraPins] at mem
  rcases mem with ((⟨a,ha,rfl⟩|⟨j,_,rfl⟩)|last)
  · simpa [CNF.Clause.relabel] using width a ha
  · simp
  · have eq := List.eq_of_mem_replicate last
    subst c
    simp [tautology]

@[simp] theorem extend_cast (h : n≤d) (x : Fin n→Bool) :
    (extend x : Fin d→Bool) ∘ Fin.castLE h=x := by
  funext i
  simp [extend,Function.comp_def]

def models (h : n≤d) (ref : Fin d) (count : ℕ) (F : Formula n) :
    ParsimoniousCNF.Models (fit h ref count F) ≃ ParsimoniousCNF.Models F where
  toFun y := ⟨y.val ∘ Fin.castLE h,((fit_eval ..).mp y.property).1⟩
  invFun x := ⟨extend x.val,(fit_eval ..).mpr ⟨by simpa using x.property,
    fun j ge=>by simp [extend,Nat.not_lt_of_ge ge]⟩⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    by_cases lt : j.val<n
    · simp [extend,lt,Function.comp_def]
    · exact (by simpa [extend,lt] using (((fit_eval ..).mp y.property).2 j (Nat.le_of_not_gt lt)).symm)
  right_inv x := Subtype.ext (extend_cast h x.val)

end PhysicalPnp.ClauseParityPadding
