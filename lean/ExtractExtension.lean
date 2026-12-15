import ExtractClauses

/-! A fixed collection of proper local checks for any CNF table.
In particular each branch of a conditional copy has just three distinct names. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Source

variable {n K : ℕ}

abbrev Rule (n K : ℕ) :=
  Unit ⊕ Fin n ⊕ (Fin n × Fin n) ⊕ Fin n ⊕
    (Slots K × Fin (D K)) ⊕ (Slots K × Fin n × Fin (D K) × Bit) ⊕ (Slots K × Fin n)

def gate (M : CNF n) : Rule n K → Gate (Site n K)
  | .inl _ =>
    ⟨pad 0, pad 1, pad 2, fun x y z => x=0 ∧ y=0 ∧ z=0⟩
  | .inr (.inl j) =>
    ⟨pad 0, pad 1, cell j 0, fun _ _ z => z=0⟩
  | .inr (.inr (.inl (j,i))) =>
    ⟨cell j i.castSucc, original i, cell j i.succ,
      fun a b z => z = mark (a=1 ∨ M j i b = true)⟩
  | .inr (.inr (.inr (.inl j))) =>
    ⟨pad 0, pad 1, cell j (Fin.last n), fun _ _ z => z=1⟩
  | .inr (.inr (.inr (.inr (.inl (d,c))))) =>
    ⟨pad 0, pad 1, stage d 0 c, fun _ _ z => z=mark (c.val % modulus d = d.2.val)⟩
  | .inr (.inr (.inr (.inr (.inr (.inl (d,i,c,b)))))) =>
    ⟨original i, stage d i.castSucc (next d c b), stage d i.succ c, fun x y z => x=b → z=y⟩
  | .inr (.inr (.inr (.inr (.inr (.inr (d,i)))))) =>
    ⟨stage d (Fin.last n) 0, original i, data d i, fun a b z => z=a*b⟩

theorem distinct (M : CNF n) (e : Rule n K) :
    Three (gate M e).x (gate M e).y (gate M e).z := by
  have ne : ∀ i : Fin n, i.castSucc ≠ i.succ := by
    intro i
    exact ne_of_lt (Fin.castSucc_lt_succ _)
  rcases e with (_|j|⟨j,i⟩|j|⟨d,c⟩|⟨d,i,c,b⟩|⟨d,i⟩) <;>
    simp [Three,gate,pad,cell,stage,original,data,ne]

theorem passes_all (M : CNF n) (x : Bits n) (hx : verify M x = true) (e : Rule n K) :
    (gate M e).holds (extension M x) := by
  rcases e with (_|j|⟨j,i⟩|j|⟨d,c⟩|⟨d,i,c,b⟩|⟨d,i⟩) <;>
    simp only [Gate.holds,gate,extension,pad,cell,stage,original,data]
  · exact ⟨trivial,trivial,trivial⟩
  · exact sat_start _ _ _
  · exact sat_step _ _ _ _
  · exact (sat_end M x).mp hx j
  · exact passes_start _ _ _
  · rintro rfl
    exact passes_step _ _ _ _

def project (w : Word (Site n K)) : Bits n := fun i => w (original i)

theorem forced_extension (M : CNF n) (w : Word (Site n K))
    (ok : ∀ e, (gate M e).holds w) :
    verify M (project w) = true ∧ w = extension M (project w) := by
  let x := project w
  have ha (j : Fin n) (k : Fin (n+1)) : w (cell j k) = sat M x j k := by
    induction k using Fin.induction with
    | zero => rw [sat_start]; exact ok (.inr (.inl j))
    | succ i ih =>
      have hh : w (cell j i.succ) =
          mark (w (cell j i.castSucc) = 1 ∨ M j i (x i) = true) :=
        ok (.inr (.inr (.inl (j,i))))
      rw [hh,ih,sat_step]
  have hb (d : Slots K) (k : Fin (n+1)) (c : Fin (D K)) :
      w (stage d k c) = passes x d k c := by
    induction k using Fin.induction generalizing c with
    | zero =>
      rw [passes_start]
      exact ok (.inr (.inr (.inr (.inr (.inl (d,c))))))
    | succ i ih =>
      have hh : w (stage d i.succ c) = w (stage d i.castSucc (next d c (x i))) :=
        ok (.inr (.inr (.inr (.inr (.inr (.inl (d,i,c,x i))))))) rfl
      rw [hh,ih,passes_step]
  constructor
  · apply (sat_end M x).mpr
    intro j
    rw [← ha]
    exact ok (.inr (.inr (.inr (.inl j))))
  · have hp : w (pad 0)=0 ∧ w (pad 1)=0 ∧ w (pad 2)=0 := ok (.inl ())
    funext i
    rcases i with (p|i|⟨j,k⟩|⟨d,k,c⟩|⟨d,i⟩)
    · fin_cases p
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2
    · rfl
    · exact ha j k
    · exact hb d k c
    · have hh : w (data d i) = w (stage d (Fin.last n) 0) * x i :=
        ok (.inr (.inr (.inr (.inr (.inr (.inr (d,i)))))))
      rw [hb] at hh
      exact hh

def body (M : CNF n) (K : ℕ) : Form (Fin (count n K)) :=
  compile (fun e => (gate M e).map (number n K))

theorem body_proper (M : CNF n) (K : ℕ) : Proper (body M K) := proper_compile _

def liftWord (M : CNF n) (x : Bits n) : Bits (count n K) :=
  extension M x ∘ (number n K).symm

def extract (w : Bits (count n K)) : Bits n :=
  project (w ∘ number n K)

@[simp] theorem extract_lift (M : CNF n) (x : Bits n) :
    extract (K := K) (liftWord M x) = x := by
  funext i
  simp [extract,project,liftWord,extension,original]

theorem models_lift (M : CNF n) {x : Bits n} (good : verify M x = true) :
    Models (body M K) (liftWord M x) := by
  apply (models_map (gate M) (distinct M) (number n K) _).mpr
  have hw : liftWord (K := K) M x ∘ number n K = extension M x := by
    funext i; simp [liftWord]
  rw [hw]
  exact passes_all M x good

theorem models_project (M : CNF n) {w : Bits (count n K)} (good : Models (body M K) w) :
    verify M (extract w) = true ∧ w = liftWord M (extract w) := by
  have hh := forced_extension M _ ((models_map (gate M) (distinct M) (number n K) w).mp good)
  refine ⟨hh.1,?_⟩
  funext i
  have he := congrFun hh.2 ((number n K).symm i)
  simpa [Function.comp_apply,extract,liftWord] using he

#print axioms body_proper
#print axioms models_lift
#print axioms models_project
end Source
end
end PublicExtraction
