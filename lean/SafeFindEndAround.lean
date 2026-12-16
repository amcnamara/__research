import SafeFindThreshold

namespace SafeFind.Strip

def around (z n b t : ℕ) (u : Clause) :=
  adder z n (b+1) (window z u 0 b) (window z u b t)

/-- n starts the first fold, b−4=k. -/
def inspectSum (z n k : ℕ) (u : Clause) :=
  let b := k+4
  let d := 5*(b+1)
  around z n b 4 u ++ around z (n+d) b 1 (answer n (b+1)) ++
    threshold z (n+d+d) k (answer (n+d) (b+1))

def indicator (n k : ℕ) :=
  let d := 5*(k+5)
  result (n+d+d) k

variable {z n b t k m : ℕ} {u : Clause} {w : Word}

@[simp] theorem around_size (z n b t : ℕ) (u : Clause) :
    (around z n b t u).length = 5*(b+1) := adder_size ..

@[simp] theorem inspect_size (z n k : ℕ) (u : Clause) :
    (inspectSum z n k u).length = 12*k+58 := by
  simp only [inspectSum,List.length_append,around_size,threshold_size]
  omega

theorem indicator_below (n k : ℕ) : (indicator n k).1 < n+(12*k+58) := by
  simp only [indicator,result,up]
  omega

theorem wired_around (sz : z<n) (su : Below n u) :
    Wired n (around z n b t u) :=
  wired_adder sz (below_window su sz _ _) (below_window su sz _ _)

theorem wired_inspect (sz : z<n) (su : Below n u) :
    Wired n (inspectSum z n k u) := by
  unfold inspectSum
  dsimp only
  apply Wired.append
  · apply Wired.append (wired_around sz su)
    rw [around_size]
    exact wired_around (by omega) (below_answer _ _)
  · rw [List.length_append,around_size,around_size,← Nat.add_assoc]
    exact wired_threshold (by omega) (below_answer _ _)

theorem around_value (hm : 9<m) (pow : m+1 = 2^b) (one : bit w z = true)
    (go : Tracks w (around z n b t u)) (len : u.length = b+t)
    (side : t≤b+1) (room : number w z u ≤ 10*m) :
    number w z (answer n (b+1)) = fold m (number w z u) := by
  have eq : number w z (window z u 0 b) + number w z (window z u b t) =
      fold m (number w z u) := by
    rw [low_window len,high_window len,fold,rem,quot,pow]
  unfold around at go
  refine (exact_add one go (by rw [len_window]; omega) (by rw [len_window]; exact side)
    ?_).trans eq
  rw [eq,Nat.pow_succ,← pow]
  have := once_le room
  omega

theorem inspect_value (pow : m+1 = 2^(k+4)) (hm : 9<m) (one : bit w z = true)
    (go : Tracks w (inspectSum z n k u)) (len : u.length = k+4+4)
    (room : number w z u ≤ 10*m) :
    read w (indicator n k) = accept m (number w z u) := by
  have a := around_value hm pow one (tracks_left (tracks_left go)) len (by omega) room
  have j := once_le room
  have b' := around_value hm pow one (tracks_right (tracks_left go)) (answer_size ..)
    (by omega) (by rw [a]; omega)
  rw [a] at b'
  have sm := twice_le hm room
  have h := threshold_ok (tracks_right go) (answer_size ..)
    (by rw [b',←pow]; unfold folded at sm; exact Nat.lt_succ_of_le sm)
  rw [b'] at h
  apply Bool.eq_iff_iff.mpr
  rw [show indicator n k = result (n+5*(k+4+1)+5*(k+4+1)) k from rfl,h,accept,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,folded,←pow]
  omega

theorem around.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → ℕ} {x5 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => around (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × ℕ × Clause => around p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 (Prog.pair hx4 hx5))))
  unfold around
  find_prog

theorem inspectSum.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => inspectSum (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × Clause => inspectSum p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold inspectSum
  find_prog

theorem indicator.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => indicator (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => indicator p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold indicator
  find_prog

#print axioms inspect_value
end SafeFind.Strip
