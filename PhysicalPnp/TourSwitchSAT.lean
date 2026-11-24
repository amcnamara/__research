import PhysicalPnp.HistoryCNF
import PhysicalPnp.VerifierMaskRigidityRaw
import Mathlib.GroupTheory.Perm.Fin

/-! A Boolean variable marks the vertex at each cyclic position. The actual
binary SAT file uses one-hot constraints in both directions, followed by
clauses forbidding each missing edge across adjacent positions including
the last-to-first step. Any certified order writes a checked raw occurrence
mask through the same verifier used for other SAT inputs. -/
namespace PhysicalPnp.TourSwitchSAT

open Std.Sat
open LocalCNF (each records)
abbrev Board (n : ℕ) := Fin n → Fin n → Bool
abbrev Position (n : ℕ) := Fin (n*n)

def site (t v : Fin n) : Position n := finProdFinEquiv (t,v)

/-- A missing edge forbids both marks at once. The two marks may coincide. -/
def require (allowed : Bool) (i j : Fin d) : CNF (Fin d) :=
  if allowed then [] else [[(i,false),(j,false)]]

theorem require_iff (allowed : Bool) (i j : Fin d) (a : Fin d → Bool) :
    (require allowed i j).eval a=true ↔ a i=true → a j=true → allowed=true := by
  cases allowed <;> cases hi : a i <;> cases hj : a j <;> simp [require,hi,hj]

def one (v : Fin n → Fin d) : CNF (Fin d) :=
  [List.ofFn (fun i => (v i,true))] ++
  each (fun i => each (fun j => require (decide (i=j)) (v i) (v j)))

theorem one_iff (v : Fin n → Fin d) (a : Fin d → Bool) :
    (one v).eval a=true ↔ ∃!i,a (v i)=true := by
  have positive : CNF.eval a [List.ofFn (fun i => (v i,true))]=true ↔ ∃i,a (v i)=true := by
    simp [CNF.eval,CNF.Clause.eval,List.any_eq_true,List.mem_ofFn]
  simp only [one,CNF.eval_append,Bool.and_eq_true,positive,LocalCNF.eval_each,require_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hit⟩,unique⟩
    exact ⟨i,hit,fun j hj => unique j i hj hit⟩
  · rintro ⟨i,hit,unique⟩
    exact ⟨⟨i,hit⟩,fun j k hj hk => (unique j hj).trans (unique k hk).symm⟩

def formula (A : Board n) : CNF (Position n) :=
  each (fun t => one (site t)) ++ each (fun v => one (fun t => site t v)) ++
  each (fun t => each (fun v => each (fun w => require (A v w) (site t v) (site (finRotate n t) w))))

/-- A tour order needs a last-to-first edge even on a one-vertex input. -/
def Follows (A : Board n) (o : Equiv.Perm (Fin n)) : Prop :=
  ∀t,A (o t) (o (finRotate n t))=true

def marks (o : Equiv.Perm (Fin n)) (i : Position n) : Bool :=
  let tv := finProdFinEquiv.symm i
  decide (o tv.1=tv.2)

@[simp] theorem marks_site (o : Equiv.Perm (Fin n)) (t v : Fin n) :
    marks o (site t v)=true ↔ o t=v := by simp [marks,site]

private theorem tests (A : Board n) (a : Position n → Bool) :
    (formula A).eval a=true ↔
      ((∀t,∃!v,a (site t v)=true) ∧ (∀v,∃!t,a (site t v)=true)) ∧
      ∀t v w,a (site t v)=true → a (site (finRotate n t) w)=true → A v w=true := by
  simp only [formula,CNF.eval_append,Bool.and_eq_true,LocalCNF.eval_each,one_iff,require_iff]

theorem marks_iff (A : Board n) (o : Equiv.Perm (Fin n)) :
    (formula A).eval (marks o)=true ↔ Follows A o := by
  rw [tests]
  simp only [marks_site]
  constructor
  · intro h t
    exact h.2 t _ _ rfl rfl
  · intro edges
    refine ⟨⟨fun t => ⟨o t,rfl,fun j h => h.symm⟩,?_⟩,?_⟩
    · intro v
      exact ⟨o.symm v,o.apply_symm_apply _,fun t h => o.injective (h.trans (o.apply_symm_apply _).symm)⟩
    · rintro t _ _ rfl rfl
      exact edges t

theorem recover_order (A : Board n) (a : Position n → Bool) (sat : (formula A).eval a=true) :
    ∃o : Equiv.Perm (Fin n),a=marks o ∧ Follows A o := by
  classical
  obtain ⟨⟨rows,cols⟩,edges⟩ := (tests A a).mp sat
  choose v hv unique using rows
  choose t ht invUnique using cols
  let o : Equiv.Perm (Fin n) := ⟨v,t,fun i => (invUnique (v i) i (hv i)).symm,
    fun j => (unique (t j) j (ht j)).symm⟩
  refine ⟨o,?_,fun i => edges i _ _ (hv i) (hv _)⟩
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  apply Bool.eq_iff_iff.mpr
  rw [←show site i j=finProdFinEquiv (i,j) from rfl,marks_site]
  exact ⟨fun h => (unique i j h).symm,fun h => h ▸ hv i⟩

def file (A : Board n) : Word := HistoryCNF.serialize (formula A)

theorem satisfiable_iff (A : Board n) :
    HistoryCNF.BinarySAT (file A) ↔ ∃o : Equiv.Perm (Fin n),Follows A o := by
  rw [file,HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨a,sat⟩ => (recover_order A a sat).imp (fun _ h => h.2),
    fun ⟨o,edges⟩ => ⟨marks o,(marks_iff A o).mpr edges⟩⟩

def named (o : Equiv.Perm (Fin n)) (k : ℕ) : Bool :=
  if h : k<n*n then marks o ⟨k,h⟩ else false

def mask (A : Board n) (o : Equiv.Perm (Fin n)) : Word :=
  VerifierMaskRigidity.fullMask (file A) (named o)

theorem mask_accepts (A : Board n) (o : Equiv.Perm (Fin n)) (edges : Follows A o) :
    BinarySATVerifier.accepts (file A) (mask A o)=true := by
  apply VerifierMaskRigidity.fullMask_accepts _ _ (HistoryCNF.parse_serialize _) _
  simpa [Function.comp_def,named] using (marks_iff A o).mpr edges

private theorem require_size (b : Bool) (i j : Fin d) : records (require b i j)≤3 := by
  cases b <;> simp [require,records]

private theorem one_size (v : Fin n → Fin d) : records (one v)≤1+n+n*(n*3) := by
  rw [one,LocalCNF.records_append]
  apply Nat.add_le_add
  · simp [records]
  · apply LocalCNF.records_each
    intro i
    apply LocalCNF.records_each
    intro j
    exact require_size _ _ _

theorem record_bound (A : Board n) :
    records (formula A) ≤ 2*(n*(1+n+n*(n*3))) + n*(n*(n*3)) := by
  rw [formula,LocalCNF.records_append,LocalCNF.records_append,two_mul]
  apply Nat.add_le_add
  · exact Nat.add_le_add (LocalCNF.records_each _ _ (fun _ => one_size _))
      (LocalCNF.records_each _ _ (fun _ => one_size _))
  · apply LocalCNF.records_each
    intro t
    apply LocalCNF.records_each
    intro v
    apply LocalCNF.records_each
    intro w
    exact require_size _ _ _

theorem bit_bound (A : Board n) :
    (file A).length ≤ 1 + (2*(n*n).size+3) * (2*(n*(1+n+n*(n*3))) + n*(n*(n*3))) :=
  (HistoryCNF.serialize_length (formula A)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (record_bound A)) _)

end PhysicalPnp.TourSwitchSAT
