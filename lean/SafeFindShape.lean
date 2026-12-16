import SafeFindReader

/-! An arbitrary signed source can be put on the square dimensions of
the paired release print. No promise is used on the smaller input. -/
namespace SafeFind
namespace Padding

def span (p : Source) := p.2.flatten.length + 1
def base (p : Source) := p.1 + p.2.length + span p + 2
def side (t : ℕ) := 16*t
def total (t : ℕ) := 2*(side t * side t)

def row (p : Source) (i : ℕ) : Clause := p.2.getD i []
def lit (l : Clause) (j : ℕ) := l.getD j (0,false)

def loc (p : Source) (i j : ℕ) := p.1 + i * span p + j

variable {p : Source} {i k j r : ℕ}

theorem base_pos (p : Source) : 0<base p := by unfold base; omega

theorem large (t : ℕ) : t + t*t ≤ total t := by
  have one : t ≤ t*t := by
    cases t with
    | zero => exact le_rfl
    | succ n => exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h : t*t ≤ side t * side t :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide : 0<16))
      (Nat.le_mul_of_pos_left _ (by decide : 0<16))
  unfold total
  omega

theorem wide (p : Source) : p.1 ≤ total (base p) :=
  le_trans (show p.1 ≤ base p + base p * base p from
    (show p.1 ≤ base p by unfold base; omega).trans (Nat.le_add_right _ _)) (large _)

theorem getD_mem {A : Type} {l : List A} {j : ℕ} (h : j < l.length) (d : A) :
    l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem at_mem {A : Type} {l : List A} {x : A} (d : A) (h : x ∈ l) :
    ∃ j, j<l.length ∧ l.getD j d = x := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨j,hj,by simp [List.getD_eq_getElem?_getD,hj]⟩

theorem row_mem (hi : i < p.2.length) : row p i ∈ p.2 := getD_mem hi _

theorem lit_mem {l : Clause} (hj : j < l.length) : lit l j ∈ l := getD_mem hj _

theorem span_bound (hi : i < p.2.length) : (row p i).length < span p := by
  have lim (l : Formula) (u : Clause) (hu : u ∈ l) : u.length ≤ l.flatten.length := by
    induction l with
    | nil => simp at hu
    | cons t ts ih =>
      rw [List.flatten_cons,List.length_append]
      rcases List.mem_cons.mp hu with rfl|hu
      · exact Nat.le_add_right _ _
      · exact (ih hu).trans (Nat.le_add_left _ _)
  exact Nat.lt_succ_of_le (lim _ _ (row_mem hi))

theorem loc_side (hi : i < p.2.length) (hj : j ≤ (row p i).length) :
    loc p i j < total (base p) := by
  have w := span_bound hi
  have a : i+1 ≤ base p := by unfold base; omega
  have b : span p ≤ base p := by unfold base; omega
  have c := Nat.mul_le_mul a b
  rw [Nat.succ_mul] at c
  have d := large (base p)
  have le : p.1 ≤ base p := by unfold base; omega
  unfold loc
  omega

theorem loc_unique (hj : j < span p) (hr : r < span p)
    (e : loc p i j = loc p k r) : i=k ∧ j=r := by
  have diff (a b u v : ℕ) (small : u < span p) (lt : a<b) : loc p a u < loc p b v := by
    have q := Nat.mul_le_mul_right (span p) lt
    rw [Nat.succ_mul] at q
    unfold loc
    omega
  rcases lt_trichotomy i k with lt|rfl|lt
  · exact ((diff i k j r hj lt).ne e).elim
  · exact ⟨rfl,Nat.add_left_cancel e⟩
  · exact ((diff k i r j hr lt).ne e.symm).elim

theorem span.program {X : Type} [Wire X]
    {x1 : X → Source}
    (hx1 : Prog x1) :
    Prog (fun a => span (x1 a)) := by
  refine Prog.seq (g:=fun p : Source => span p) ?_ hx1
  unfold span
  find_prog

theorem base.program {X : Type} [Wire X]
    {x1 : X → Source}
    (hx1 : Prog x1) :
    Prog (fun a => base (x1 a)) := by
  refine Prog.seq (g:=fun p : Source => base p) ?_ hx1
  unfold base
  find_prog

theorem side.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => side (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => side p) ?_ hx1
  unfold side
  find_prog

theorem total.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => total (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => total p) ?_ hx1
  unfold total
  find_prog

theorem row.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => row (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Source × ℕ => row p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold row
  find_prog

theorem lit.program {X : Type} [Wire X]
    {x1 : X → Clause} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => lit (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Clause × ℕ => lit p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold lit
  find_prog

theorem loc.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => loc (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : Source × ℕ × ℕ => loc p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold loc
  find_prog

end Padding
end SafeFind
