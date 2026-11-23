import PhysicalPnp.LocalReferenceSpin
import Mathlib.Logic.Relation

/-! Identify the endpoints of publicly supplied equality pairs. Every original
site keeps an address in the dense space. Each connected component receives its
least original address, and relabeling retains the signs, multiplicities, and
order of all literal records. -/
namespace PhysicalPnp.ClauseEqualityQuotient
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Labels (n : ℕ) := Vector (Fin n) n

def Agrees (es : List (Pair n)) (x : Fin n → α) : Prop :=
  ∀ i j, (i,j) ∈ es → x i = x j

def read (v : Labels n) (i : Fin n) : Fin n := v[i.val]

private def redirect (a b k : Fin n) : Fin n := if k = max a b then min a b else k

/-- Read both component labels once. All entries in the old larger class
receive the smaller label in one indexed vector pass. -/
def merge (v : Labels n) (e : Pair n) : Labels n :=
  let a := read v e.1
  let b := read v e.2
  let high := max a b
  let low := min a b
  v.map (fun k => if k = high then low else k)

def compile : List (Pair n) → Labels n
  | [] => Vector.ofFn id
  | e :: es => merge (compile es) e

def rep (es : List (Pair n)) : Fin n → Fin n := read (compile es)

@[simp] theorem rep_nil (i : Fin n) : rep [] i=i := by simp [rep,compile,read]

private theorem step (e : Pair n) (es : List (Pair n)) (i : Fin n) :
    rep (e::es) i=redirect (rep es e.1) (rep es e.2) (rep es i) := by
  simp [rep,compile,merge,read,redirect]

private theorem joined (a b : Fin n) : redirect a b a=redirect a b b := by
  rcases le_total a b with h|h
  · simp [redirect,max_eq_right h,min_eq_left h]
  · simp [redirect,max_eq_left h,min_eq_right h]

private theorem same_value (x : Fin n → α) (a b k : Fin n) (equal : x a=x b) :
    x (redirect a b k)=x k := by
  rcases le_total a b with h|h
  · simp only [redirect,max_eq_right h,min_eq_left h]
    split <;> simp_all
  · simp only [redirect,max_eq_left h,min_eq_right h]
    split <;> simp_all

theorem model_agrees (es : List (Pair n)) : Agrees es (rep es) := by
  induction es with
  | nil => simp [Agrees]
  | cons e es ih =>
    intro i j mem
    rcases List.mem_cons.mp mem with equal|tail
    · obtain rfl : e=(i,j) := equal.symm
      simpa only [step] using joined (rep es i) (rep es j)
    · simp only [step,ih i j tail]

/-- A value function consistent on the supplied pairs is preserved site by
site when each address is replaced by its representative. -/
theorem project (es : List (Pair n)) (x : Fin n → α) (h : Agrees es x) (i : Fin n) :
    x (rep es i)=x i := by
  induction es generalizing i with
  | nil => simp
  | cons e es ih =>
    have rest : Agrees es x := fun i j he => h i j (List.mem_cons_of_mem _ he)
    have equal := (ih rest e.1).trans ((h e.1 e.2 (by simp)).trans (ih rest e.2).symm)
    exact (congrArg x (step e es i)).trans ((same_value x _ _ _ equal).trans (ih rest i))

@[simp] theorem rep_fixed (es : List (Pair n)) (i : Fin n) : rep es (rep es i)=rep es i :=
  project es (rep es) (model_agrees es) i

theorem rep_le (es : List (Pair n)) (i : Fin n) : rep es i≤i := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [step,redirect]
    split
    · rename_i equal
      exact (min_le_max.trans_eq equal.symm).trans ih
    · exact ih

theorem rep_iff (es : List (Pair n)) (i j : Fin n) :
    rep es i=rep es j ↔ ∀ x : Fin n → Bool, Agrees es x → x i=x j := by
  constructor
  · intro same x h
    exact (project es x h i).symm.trans ((congrArg x same).trans (project es x h j))
  · intro all
    let x := fun k => decide (rep es k=rep es j)
    have agrees : Agrees es x := fun u v e => by simp only [x,model_agrees es u v e]
    have equal := all x agrees
    simpa [x] using equal

abbrev Connected (es : List (Pair n)) :=
  Relation.EqvGen (fun i j => (i,j)∈es)

/-- Label equality is exactly undirected path connectivity, even with
repeated edges, arbitrary orientations, self-pairs and isolated sites. -/
theorem rep_iff_connected (es : List (Pair n)) (i j : Fin n) :
    rep es i=rep es j ↔ Connected es i j := by
  classical
  constructor
  · intro eq
    let x := fun k => decide (Connected es i k)
    have good : Agrees es x := by
      intro u v edge
      have link : Connected es u v := .rel u v edge
      have same : Connected es i u ↔ Connected es i v :=
        ⟨fun h=>.trans i u v h link,fun h=>.trans i v u h (.symm u v link)⟩
      simp only [x,same]
    have equal := (rep_iff es i j).mp eq x good
    simpa [x,show Connected es i i from .refl i] using equal.symm
  · intro path
    induction path with
    | rel u v edge => exact model_agrees es u v edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem least (es : List (Pair n)) (i j : Fin n) (h : Connected es i j) : rep es i≤j :=
  ((rep_iff_connected es i j).mpr h).le.trans (rep_le es j)

/-- Reordering pairs, reversing their directions, or replacing them by any
other edges with the same components gives identical compiled addresses. -/
theorem canonical (es fs : List (Pair n))
    (paths : ∀i j, Connected es i j ↔ Connected fs i j) : rep es=rep fs := by
  have member (pairs : List (Pair n)) (i : Fin n) : Connected pairs i (rep pairs i) :=
    (rep_iff_connected ..).mp (rep_fixed pairs i).symm
  funext i
  exact le_antisymm (least es i _ ((paths ..).mpr (member fs i)))
    (least fs i _ ((paths ..).mp (member es i)))

theorem isolated (es : List (Pair n)) (i : Fin n) (h : ∀e∈es, e.1≠i ∧ e.2≠i) :
    rep es i=i := by
  let x := fun k => decide (k=i)
  have good : Agrees es x := by
    intro u v e
    obtain ⟨left,right⟩ := h (u,v) e
    simp [x,left,right]
  simpa [x] using project es x good i

/-- Form the raw quotient from a single materialized representative vector. -/
def quotient (es : List (Pair n)) (F : Formula n) : Formula n :=
  let v := compile es
  F.relabel (read v)

def lift (es : List (Pair n)) (x : Fin n→Bool) : Fin n→Bool :=
  let v := compile es
  fun i => x (read v i)

@[simp] theorem lift_apply (es : List (Pair n)) (x : Fin n→Bool) (i : Fin n) :
    lift es x i=x (rep es i) := rfl

theorem lift_agrees (es : List (Pair n)) (x : Fin n→Bool) : Agrees es (lift es x) :=
  fun i j h => congrArg x (model_agrees es i j h)

/-- Every quotient variable outside the representative set is free. Two
complete assignments lift to the same original bits exactly when the
assignments coincide on representatives. -/
theorem lift_eq_iff (es : List (Pair n)) (x y : Fin n→Bool) :
    lift es x=lift es y ↔ ∀i, rep es i=i → x i=y i := by
  constructor
  · intro same i fixed
    simpa [fixed] using congrFun same i
  · intro h
    exact funext (fun i => h (rep es i) (rep_fixed es i))

theorem eval_quotient (es : List (Pair n)) (F : Formula n) (x : Fin n→Bool) :
    (quotient es F).eval x=F.eval (lift es x) := CNF.eval_relabel _ _ _

theorem eval_project (es : List (Pair n)) (F : Formula n) (x : Fin n→Bool) (h : Agrees es x) :
    (quotient es F).eval x=F.eval x := by
  rw [eval_quotient,show lift es x=x from funext (project es x h)]

theorem lift_model (es : List (Pair n)) (F : Formula n) (x : Fin n→Bool)
    (h : (quotient es F).eval x=true) : F.eval (lift es x)=true :=
  (eval_quotient es F x).symm.trans h

theorem sat_iff (es : List (Pair n)) (F : Formula n) :
    (∃x,(quotient es F).eval x=true) ↔ ∃x,F.eval x=true ∧ Agrees es x := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨lift es x,lift_model es F x h,lift_agrees es x⟩
  · rintro ⟨x,h,g⟩
    exact ⟨x,(eval_project es F x g).trans h⟩

theorem sat_of_entailed (es : List (Pair n)) (F : Formula n)
    (sound : ∀x,F.eval x=true → Agrees es x) :
    (∃x,(quotient es F).eval x=true) ↔ ∃x,F.eval x=true := by
  rw [sat_iff]
  exact ⟨fun ⟨x,h,_⟩=>⟨x,h⟩,fun ⟨x,h⟩=>⟨x,h,sound x h⟩⟩

end PhysicalPnp.ClauseEqualityQuotient
