import PhysicalPnp.ParityMinimumBudget

/-! Meter the support generator as well as candidate visits. Taking and
skipping a head record contribute one call each when the desired support
length is positive. The emitted supports agree with the executable sparse
search, including its enumeration order. -/
namespace PhysicalPnp.ParityMinimumBudget

open ParityMinimum (Bits Result)

def emit : ℕ→List α→(List α→β)→List β→List β × ℕ
  | 0,_,f,acc => (f []::acc,1)
  | _+1,[],_,acc => (acc,1)
  | j+1,i::l,f,acc =>
    let take := emit j l (f ∘ List.cons i) acc
    let skip := emit (j+1) l f take.1
    (skip.1,1+take.2+skip.2)

def nodes : ℕ→ℕ→ℕ
  | 0,_ | _+1,0 => 1
  | j+1,t+1 => 1+nodes j t+nodes (j+1) t

theorem emit_eq (j : ℕ) (l : List α) (f : List α→β) (acc : List β) :
    emit j l f acc=(List.sublistsLenAux j l f acc,nodes j l.length) := by
  induction l generalizing j f acc with
  | nil => cases j <;> rfl
  | cons i l ih =>
    cases j with
    | zero => rfl
    | succ j => simp [emit,List.sublistsLenAux,nodes,ih]

theorem node_bound (j t : ℕ) : nodes j t+1≤2*(t+1)^j := by
  induction t generalizing j with
  | zero => cases j <;> simp [nodes]
  | succ t ih =>
    cases j with
    | zero => simp [nodes]
    | succ j =>
      have h := Nat.add_le_add (ih j) (ih (j+1))
      change 1+nodes j t+nodes (j+1) t+1≤2*(t+1+1)^(j+1)
      calc
        _ ≤ 2*(t+1)^j+2*(t+1)^(j+1) := by omega
        _ = 2*((t+1)^j*(t+1+1)) := by ring
        _ ≤ 2*((t+1+1)^j*(t+1+1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))
        _ = _ := by rw [pow_succ]

def generate (t B : ℕ) : List (List (Fin t)) × ℕ :=
  let items := List.finRange t
  let rows := List.ofFn (fun j : Fin (min t B+1)=>emit j.val items id [])
  ((rows.map Prod.fst).flatten,(rows.map Prod.snd).sum)

theorem generate_eq (t B : ℕ) :
    generate t B=(candidates t B,∑ j : Fin (min t B+1),nodes j.val t) := by
  simp only [generate,candidates,emit_eq,List.length_finRange,List.map_ofFn,List.sum_ofFn]
  rfl

theorem generation_bound (t B : ℕ) : (generate t B).2≤2*((B+1)*(t+1)^B) := by
  simp only [generate_eq,Prod.snd]
  calc
    _ ≤ ∑ _ : Fin (min t B+1),2*(t+1)^B := by
      apply Finset.sum_le_sum
      intro j _
      exact (Nat.le_succ _).trans <| (node_bound j.val t).trans <| Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (by omega : 0<t+1) (by have := j.isLt; omega))
    _ = (min t B+1)*(2*(t+1)^B) := by simp
    _ ≤ (B+1)*(2*(t+1)^B) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- Include the recursive generator calls and the actual tests in one trace.
The elementary list links materialized within an emitted support are bounded
by its cardinality. The binary input tables add tk column bits. -/
def measured (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (B : ℕ) :
    Option (Result t) × ℕ × ℕ :=
  let C := store c w y
  let lists := generate t B
  let checked := scan (test C B) lists.1
  (checked.1.map (pack (fun i=>C.weights[i.val])),lists.2,checked.2)

theorem measured_eq (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (B : ℕ) :
    (measured c w y B).1=search c w y B ∧ (measured c w y B).2.1=(generate t B).2 ∧
      (measured c w y B).2.2=(report c w y B).2 := by
  simp [measured,search,report,generate_eq]

theorem visits_total (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (B : ℕ) :
    (measured c w y B).2.1+(measured c w y B).2.2≤3*((B+1)*(t+1)^B) := by
  rw [(measured_eq c w y B).2.1,(measured_eq c w y B).2.2]
  have gen := generation_bound t B
  have tests := (visits c w y B).trans (polynomial_bound t B)
  omega

theorem support_storage (t B : ℕ) : (candidates t B).flatten.length≤B*(candidates t B).length := by
  have bound (l : List (List (Fin t))) (h : ∀ s∈l,s.length≤B) : l.flatten.length≤B*l.length := by
    induction l with
    | nil => simp
    | cons s l ih =>
      have head := h s List.mem_cons_self
      have rest := ih (fun x hx=>h x (List.mem_cons_of_mem _ hx))
      rw [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
      omega
  exact bound _ (fun s hs=>((mem_candidates _).mp hs).2)

end PhysicalPnp.ParityMinimumBudget
