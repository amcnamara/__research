import SafeFindAdder

namespace SafeFind.Strip

/-- OR of the first k+1 pins, with k new names. -/
def anyName (z n k : ℕ) (u : Clause) :=
  if k == 0 then pin z u 0 else up (n+(k-1))

def anyNet (z n k : ℕ) (u : Clause) : Net :=
  (List.range k).map fun i => (n+i,false,anyName z n i u,pin z u (i+1))

variable {n z i k : ℕ} {w : Word} {u : Clause}

@[simp] theorem any_size (z n k : ℕ) (u : Clause) : (anyNet z n k u).length = k := by
  simp [anyNet]

@[simp] theorem any_succ : anyName z n (k+1) u = up (n+k) := by simp [anyName]
@[simp] theorem any_first : anyName z n 0 u = pin z u 0 := rfl

theorem any_below (sz : z<n) (su : Below n u) (k : ℕ) :
    (anyName z n k u).1 < n+k := by
  cases k with
  | zero => exact pin_ok su sz _
  | succ k => rw [any_succ]; exact Nat.lt_succ_self _

theorem wired_any (sz : z<n) (su : Below n u) (k : ℕ) :
    Wired n (anyNet z n k u) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [anyNet,List.range_succ,List.map_append,List.map_singleton]
    apply Wired.append ih
    rw [any_size]
    exact ⟨⟨rfl,any_below sz su _,lt_of_lt_of_le (pin_ok su sz _) (by omega)⟩,trivial⟩

theorem any_read (go : Tracks w (anyNet z n k u)) (hi : i ≤ k) :
    read w (anyName z n i u) = false ↔ ∀ j, j < i+1 → sense w z u j = false := by
  induction i with
  | zero => simp [sense]
  | succ i ih =>
    have mem : (n+i,false,anyName z n i u,pin z u (i+1)) ∈ anyNet z n k u :=
      List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
    have gateEq : bit w (n+i) = (read w (anyName z n i u) || sense w z u (i+1)) := go _ mem
    rw [any_succ,up_read,gateEq,Bool.or_eq_false_iff,ih (by omega)]
    constructor
    · rintro ⟨a,b⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
      · exact a j h
      · exact b
    · exact fun h => ⟨fun j hj => h j (by omega),h _ (by omega)⟩

theorem any_window (go : Tracks w (anyNet z n k (window z u i (k+1)))) :
    read w (anyName z n k (window z u i (k+1))) = false ↔
      tally (fun j => sense w z u (i+j)) (k+1) = 0 := by
  rw [any_read go le_rfl,zero_tally]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [sense,pin_window hj]
  rfl

def negative (z k : ℕ) (u : Clause) :=
  (List.range k).map (fun i => neg (pin z u i))

theorem below_negative (b : Below n u) (h : z<n) (k : ℕ) :
    Below n (negative z k u) := below_map _ (fun _ _ => pin_ok b h _)

theorem any_negative (go : Tracks w (anyNet z n k (negative z (k+1) u))) :
    read w (anyName z n k (negative z (k+1) u)) = false ↔
      tally (sense w z u) (k+1) + 1 = 2^(k+1) := by
  rw [any_read go le_rfl,full_tally]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [sense,negative,pin_map hj,neg_read,Bool.not_eq_false']
  rfl

theorem anyName.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => anyName (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × Clause => anyName p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold anyName
  find_prog

theorem anyNet.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => anyNet (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × Clause => anyNet p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold anyNet
  find_prog

theorem negative.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => negative (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Clause => negative p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold negative
  find_prog

end SafeFind.Strip
