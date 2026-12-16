import SafeFindSite

/-! Name allocation for all trit indicators followed by the site tests.
Numbering starts at zero, including all aliases. -/
namespace SafeFind.Strip

def mark (a j : ℕ) := constant a+1+3*j

def tritGates (a j : ℕ) : Net :=
  [(mark a j,false,up (2*j),up (2*j+1)),
   (mark a j+1,true,up (2*j),up (2*j+1)),
   (mark a j+2,false,down (2*j),down (2*j+1))]

def heads (a : ℕ) := (List.range (2*sites a)).flatMap (tritGates a)
def origin (a : ℕ) := constant a+1+3*(2*sites a)
def offset (a i : ℕ) := origin a + windowSize a * i
def windowAt (a i : ℕ) := test a (offset a i) i
def tails (a : ℕ) := (List.range (sites a)).flatMap (windowAt a)
def circuit (a : ℕ) := heads a ++ tails a
def names (a : ℕ) := origin a + windowSize a * sites a

variable {a i : ℕ} {w : Word}

theorem constant_bound (a : ℕ) : 5*sites a ≤ constant a := Nat.le_add_right _ _
theorem origin_lt (a : ℕ) : constant a < origin a := by unfold origin; omega
theorem offset_lt (a i : ℕ) : constant a < offset a i := lt_of_lt_of_le
  (origin_lt a) (Nat.le_add_right _ _)
theorem name_limit (a : ℕ) : constant a < names a := lt_of_lt_of_le
  (origin_lt a) (Nat.le_add_right _ _)

theorem wire_heads (a : ℕ) :
    (heads a).length = 3*(2*sites a) ∧ Wired (constant a+1) (heads a) := by
  refine Wired.layers _ (fun _ _ => rfl) ?_
  intro i hi
  have := constant_bound a
  simp only [tritGates,mark,Next,up,down,Wired,and_true,true_and]
  omega

theorem wire_tails (ha : 0<a) :
    (tails a).length = windowSize a * sites a ∧ Wired (origin a) (tails a) := by
  exact Wired.layers _ (fun _ h => test_size ha h _) (fun _ h =>
    wired_test ha h (offset_lt ..))

theorem circuit_size (ha : 0<a) : constant a + 1 + (circuit a).length = names a := by
  rw [circuit,List.length_append,(wire_heads a).1,(wire_tails ha).1,←Nat.add_assoc]
  rfl

theorem wired_circuit (ha : 0<a) : Wired (constant a+1) (circuit a) := by
  apply Wired.append (wire_heads a).2
  rw [(wire_heads a).1]
  exact (wire_tails ha).2

theorem trit_exact (go : Tracks w (circuit a)) (hi : i<2*sites a) :
    (read w (down (mark a i)) = true ↔
      (bit w (2*i)).toNat + (bit w (2*i+1)).toNat = 0) ∧
    (read w (up (mark a i+1)) = true ↔
      (bit w (2*i)).toNat + (bit w (2*i+1)).toNat = 1) ∧
    (read w (down (mark a i+2)) = true ↔
      (bit w (2*i)).toNat + (bit w (2*i+1)).toNat = 2) := by
  have h := tracks_layer (show Tracks w (heads a) from tracks_left go) hi
  simp only [Tracks,tritGates,List.forall_mem_cons,Correct,value,gate,up_read,down_read,
    Bool.false_eq_true,if_false,if_true] at h
  simp only [down_read,up_read,h.1,h.2.1,h.2.2.1]
  cases bit w (2*i) <;> cases bit w (2*i+1) <;> decide

theorem inspect_every (ha : 0<a) (hi : i<sites a)
    (one : bit w (constant a)=true) (go : Tracks w (circuit a)) :
    read w (tell a (offset a i)) = settle a (labels w a) (paid w a) i :=
  test_value ha hi one (tracks_layer (u:=windowAt a) (tracks_right go) hi)

theorem answer_lt (hi : i<sites a) : (tell a (offset a i)).1 < names a := by
  have h := Nat.mul_le_mul_left (windowSize a) hi
  rw [Nat.mul_succ] at h
  refine lt_of_lt_of_le (tell_below ..) ?_
  unfold names offset
  omega

theorem mark.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => mark (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => mark p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold mark
  find_prog

theorem tritGates.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => tritGates (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => tritGates p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold tritGates
  find_prog

theorem heads.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => heads (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => heads p) ?_ hx1
  unfold heads
  find_prog

theorem origin.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => origin (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => origin p) ?_ hx1
  unfold origin
  find_prog

theorem offset.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => offset (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => offset p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold offset
  find_prog

theorem windowAt.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => windowAt (x1 a) (x2 a)) := by
  exact test.program hx1 (offset.program hx1 hx2) hx2

theorem tails.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => tails (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => tails p) ?_ hx1
  unfold tails
  find_prog

theorem circuit.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => circuit (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => circuit p) ?_ hx1
  unfold circuit
  find_prog

theorem names.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => names (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => names p) ?_ hx1
  unfold names
  find_prog

end SafeFind.Strip
