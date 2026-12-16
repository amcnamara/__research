import SafeFindRegister

/-! Each ripple position emits five gates. Keep the carry after the
last position as well, even though the printed adder drops it. -/
namespace SafeFind.Strip

def cell (n : ℕ) (x y c : Literal) : Net :=
  [(n,true,x,y),(n+1,true,up n,c),(n+2,false,neg x,neg y),
   (n+3,false,down n,neg c),(n+4,false,down (n+2),down (n+3))]

def carry (z n i : ℕ) : Literal := if i == 0 then down z else up (n+5*i-1)

def adder (z n k : ℕ) (x y : Clause) : Net :=
  (List.range k).flatMap fun i =>
    cell (n+5*i) (pin z x i) (pin z y i) (carry z n i)

def answer (n k : ℕ) : Clause := (List.range k).map (fun i => up (n+5*i+1))

variable {w : Word} {u v c : Literal} {x y : Clause} {z n i j k : ℕ}

theorem wired_cell (a : u.1<n) (b : v.1<n) (d : c.1<n) : Wired n (cell n u v c) := by
  simp only [cell,Wired,Next,neg,up,down,and_true,true_and]
  omega

theorem cell_sum (h : Tracks w (cell n u v c)) :
    (bit w (n+1)).toNat + 2 * (bit w (n+4)).toNat =
      (read w u).toNat + (read w v).toNat + (read w c).toNat := by
  simp only [Tracks,cell,List.forall_mem_cons,Correct,value,gate,ite_true,
    Bool.false_eq_true,if_false,neg_read,up_read,down_read] at h
  obtain ⟨b0,b1,b2,b3,b4,_⟩ := h
  rw [b1,b4,b3,b2,b0]
  cases read w u <;> cases read w v <;> cases read w c <;> decide

theorem adder_size (z n k : ℕ) (x y : Clause) :
    (adder z n k x y).length = 5*k := by
  simp only [adder,List.length_flatMap,cell,List.length_cons,List.length_nil,
    List.map_const',List.length_range,List.sum_replicate]
  change k*5 = 5*k
  omega

theorem wired_adder (s : z<n) (a : Below n x) (b : Below n y) :
    Wired n (adder z n k x y) := by
  apply (Wired.layers (d:=5) k (u:=fun i =>
    cell (n+5*i) (pin z x i) (pin z y i) (carry z n i)) (fun _ _ => rfl) ?_).2
  intro i _
  apply wired_cell
  · exact lt_of_lt_of_le (pin_ok a s _) (by omega)
  · exact lt_of_lt_of_le (pin_ok b s _) (by omega)
  · unfold carry
    split
    · exact lt_of_lt_of_le s (by omega)
    · next e =>
      have t : i ≠ 0 := by simpa using e
      simp only [up]
      omega

@[simp] theorem answer_size (n k : ℕ) : (answer n k).length = k := by simp [answer]

theorem below_answer (n k : ℕ) : Below (n+5*k) (answer n k) :=
  below_map _ (fun i hi => by simp only [up]; omega)

theorem ripple (steps : Tracks w (adder z n k x y)) (hi : i<k) :
    (sense w z (answer n k) i).toNat +
      2 * (read w (carry z n (i+1))).toNat =
    (sense w z x i).toNat + (sense w z y i).toNat + (read w (carry z n i)).toNat := by
  unfold adder at steps
  have s := cell_sum (tracks_layer steps hi)
  have next : carry z n (i+1) = up (n+5*i+4) := by
    simp [carry,up]
    omega
  rw [sense,answer,pin_map hi,next,up_read,up_read]
  exact s

theorem ripple_sum (one : bit w z = true)
    (steps : Tracks w (adder z n k x y)) (hj : j≤k) :
    tally (sense w z (answer n k)) j + 2^j * (read w (carry z n j)).toNat =
      tally (sense w z x) j + tally (sense w z y) j := by
  induction j with
  | zero => simp [carry,tally,one]
  | succ j ih =>
    have d := congrArg (fun t => 2^j*t) (ripple steps hj)
    dsimp only at d
    simp only [Nat.mul_add,←Nat.mul_assoc] at d
    have := ih (by omega)
    simp only [tally,Nat.pow_succ]
    omega

theorem exact_add (one : bit w z = true) (steps : Tracks w (adder z n k x y))
    (lx : x.length ≤ k) (ly : y.length ≤ k)
    (room : number w z x + number w z y < 2^k) :
    number w z (answer n k) = number w z x + number w z y := by
  have e := ripple_sum one steps le_rfl
  rw [number_pad one lx,number_pad one ly] at e
  rw [number,answer_size]
  cases h : read w (carry z n k) <;>
    rw [h] at e <;> simp only [Bool.toNat_true,Bool.toNat_false,
      Nat.mul_one,Nat.mul_zero] at e <;> omega

theorem cell.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Literal} {x3 : X → Literal} {x4 : X → Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => cell (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Literal × Literal × Literal => cell p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold cell
  find_prog

theorem carry.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => carry (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ => carry p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold carry
  find_prog

theorem adder.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Clause} {x5 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => adder (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × Clause × Clause => adder p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 (Prog.pair hx4 hx5))))
  unfold adder
  find_prog

theorem answer.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => answer (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => answer p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold answer
  find_prog

#print axioms exact_add
end SafeFind.Strip
