import SafeFindEndAround

namespace SafeFind.Strip

def partialName (n k : ℕ) (u : Clause) (i : ℕ) :=
  if i == 0 then u else answer (n+5*k*(i-1)) k

def accumulate (z n k : ℕ) (u : Clause) (rest : List Clause) : Net :=
  (List.range rest.length).flatMap fun i =>
    adder z (n+5*k*i) k (partialName n k u i) (rest.getD i [])

variable {n z k j : ℕ} {w : Word} {u : Clause} {rest : List Clause}

theorem accumulate_size (z n k : ℕ) (u : Clause) (rest : List Clause) :
    (accumulate z n k u rest).length = 5*k*rest.length := by
  simp only [accumulate,List.length_flatMap,adder_size]
  exact (total_const _ (5*k)).trans (Nat.mul_comm _ _)

@[simp] theorem first_sum (n k : ℕ) (u : Clause) : partialName n k u 0 = u := rfl

@[simp] theorem next_sum (n k : ℕ) (u : Clause) (i : ℕ) :
    partialName n k u (i+1) = answer (n+5*k*i) k := by simp [partialName]

theorem partial_width (len : u.length = k) (n j : ℕ) :
    (partialName n k u j).length = k := by cases j <;> simp [len]

theorem partial_below (su : Below n u) (k j : ℕ) :
    Below (n+5*k*j) (partialName n k u j) := by
  cases j with
  | zero => simp [su]
  | succ j =>
    rw [next_sum,Nat.mul_succ,←Nat.add_assoc]
    exact below_answer _ _

theorem wired_accumulate (sz : z<n) (su : Below n u)
    (s : ∀ x∈rest, Below n x) :
    Wired n (accumulate z n k u rest) := by
  unfold accumulate
  let f := fun i => adder z (n+5*k*i) k (partialName n k u i) (rest.getD i [])
  refine (Wired.layers (d:=5*k) (u:=f) rest.length
    (fun _ _ => adder_size ..) ?_).2
  intro j hj
  exact wired_adder (by omega) (partial_below su k j)
    ((s _ (Padding.getD_mem hj _)).extend (by omega))

theorem partial_room (room : number w z u + (rest.map (number w z)).sum < 2^k)
    (j : ℕ) : number w z u + ((rest.take j).map (number w z)).sum < 2^k := by
  have e := congrArg (fun l => (l.map (number w z)).sum) (List.take_append_drop j rest)
  simp only [List.map_append,List.sum_append] at e
  omega

theorem added (one : bit w z = true) (go : Tracks w (accumulate z n k u rest))
    (len : u.length = k) (width : ∀ x∈rest, x.length ≤ k)
    (room : number w z u + (rest.map (number w z)).sum < 2^k)
    (hj : j ≤ rest.length) :
    number w z (partialName n k u j) =
      number w z u + ((rest.take j).map (number w z)).sum := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := tracks_layer (show Tracks w ((List.range rest.length).flatMap
        fun i => adder z (n+5*k*i) k (partialName n k u i) (rest.getD i [])) from go) hj
    have prior := ih (by omega)
    have sm := partial_room room (j+1)
    rw [List.take_succ_eq_append_getElem hj,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,←Nat.add_assoc,←prior] at sm ⊢
    have e : rest.getD j [] = rest[j] :=
      by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]; rfl
    rw [e] at step
    rw [next_sum]
    exact exact_add one step (partial_width len n j).le (width _ (List.getElem_mem hj)) sm

theorem accumulator_exact (one : bit w z = true) (go : Tracks w (accumulate z n k u rest))
    (len : u.length = k) (width : ∀ x∈rest, x.length ≤ k)
    (room : number w z u + (rest.map (number w z)).sum < 2^k) :
    number w z (partialName n k u rest.length) = number w z u + (rest.map (number w z)).sum := by
  simpa only [List.take_length] using added one go len width room le_rfl

theorem partialName.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Clause} {x4 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => partialName (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Clause × ℕ => partialName p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold partialName
  find_prog

theorem accumulate.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Clause} {x5 : X → List Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => accumulate (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × Clause × List Clause => accumulate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 (Prog.pair hx4 hx5))))
  unfold accumulate
  find_prog

end SafeFind.Strip
