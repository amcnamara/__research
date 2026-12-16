import SafeFindPrinted

/-! j<l removes one release. Choosing j=l supplies the clean lift
of a satisfying target. The seed never reads the source clauses. -/
namespace SafeFind.Strip

def wires (a l j e : ℕ) :=
  if decide (j<l) then flow a (2*j) (here a (quot e 9)) (rem e 9) else 0

def seedBit (a l j : ℕ) (v : Word) (t : ℕ) :=
  if decide (t < 2*sites a) then
    (rem t 2 == 0 && decide (j<l) && awake l j (quot t 2))
  else if decide (t < 4*sites a) then
    (rem t 2 == 0 && bit v (quot t 2 - sites a))
  else if decide (t < 5*sites a) then decide (j<l)
  else if decide (t < constant a) then
    let e := t-5*sites a
    digit (wires a l j (quot e (radix a))) (rem e (radix a))
  else true

def seed (a l j : ℕ) (v : Word) :=
  (List.range (constant a+1)).map (seedBit a l j v)

def lift (a l j : ℕ) (v : Word) := execute (seed a l j v) (circuit a)

variable {a l j i t k : ℕ} {v : Word} {p : Point}

@[simp] theorem seed_size (a l j : ℕ) (v : Word) :
    (seed a l j v).length = constant a+1 := by simp [seed]

theorem lift_size (ha : 0<a) : (lift a l j v).length = names a := by
  rw [lift,exec_size,seed_size,circuit_size ha]

theorem through (ha : 0<a) : Tracks (lift a l j v) (circuit a) := by
  apply exec_correct
  rw [seed_size]
  exact wired_circuit ha

theorem lift_bit (ht : t ≤ constant a) :
    bit (lift a l j v) t = seedBit a l j v t := by
  rw [lift, unchanged (by rw [seed_size]; omega)]
  exact get_range_map (Nat.lt_succ_of_le ht) _ _

theorem lift_one (a l j : ℕ) (v : Word) : bit (lift a l j v) (constant a)=true := by
  have := constant_bound a
  rw [lift_bit le_rfl]
  simp only [seedBit,decide_eq_true_eq]
  split_ifs <;> first | rfl | omega

theorem lift_paid (hi : i < sites a) (l j : ℕ) (v : Word) :
    paid (lift a l j v) a i = decide (j<l) := by
  rw [paid,lift_bit (pay_lt hi).le]
  unfold pay
  simp only [seedBit,decide_eq_true_eq]
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]

theorem lift_guard (hi : i<sites a) :
    off (lift a l j v) i = (decide (j<l) && awake l j i) := by
  have := constant_bound a
  rw [off,lift_bit (by omega),seedBit,if_pos (decide_eq_true (by omega : 2*i<2*sites a))]
  simp [rem,quot,Nat.mul_mod_right,Nat.mul_div_cancel_left]

theorem lift_second (hi : i<2*sites a) :
    bit (lift a l j v) (2*i+1) = false := by
  have := constant_bound a
  rw [lift_bit (by omega)]
  simp only [seedBit,decide_eq_true_eq,rem,Nat.mul_add_mod]
  split
  · rfl
  · rw [if_pos (by omega)]
    rfl

theorem lift_first (hi : i<sites a) :
    bit (lift a l j v) (startT a i) = bit v i := by
  have := target_digit hi
  have := constant_bound a
  rw [lift_bit (by omega)]
  unfold startT
  simp only [seedBit,decide_eq_true_eq]
  rw [if_neg (by omega),if_pos (by omega)]
  simp [rem,quot,Nat.mul_mod_right,Nat.mul_div_cancel_left]

theorem recover_lift (len : v.length=sites a) (l j : ℕ) :
    target a (lift a l j v) = v := by
  refine List.ext_getElem ((target_length ..).trans len.symm) ?_
  intro i u b
  have hi : i<sites a := b.trans_le len.le
  have e : bit (target a (lift a l j v)) i = bit v i := (target_read hi _).trans (lift_first hi)
  simpa only [bit,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem u,
    List.getElem?_eq_getElem b,Option.getD_some] using e

theorem lift_wires (_ha : 0<a) (hp : Inside a p) (hk : k<9) (ht : t<radix a) :
    bit (lift a l j v) (labelName a (edgeAt a p k) t) =
      digit (wires a l j (edgeAt a p k)) t := by
  have hi := name_lt (edge_lt hp hk) ht
  have lo : 5*sites a ≤ labelName a (edgeAt a p k) t := by unfold labelName; omega
  rw [lift_bit hi.le,seedBit,if_neg (by simp; omega),if_neg (by simp; omega),
    if_neg (by simpa using Nat.not_lt_of_ge lo),if_pos (decide_eq_true hi)]
  have pos := Nat.zero_lt_of_lt ht
  simp only [labelName,Nat.add_assoc,Nat.add_sub_cancel_left,quot,rem,
    Nat.mul_add_div pos,Nat.div_eq_of_lt ht,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt ht]

theorem lift_labels (ha : 0<a) (hp : Inside a p) (hk : k<9) :
    labels (lift a l j v) a p k = if j<l then flow a (2*j) p k else 0 := by
  have eq : wires a l j (edgeAt a p k) = if j<l then flow a (2*j) p k else 0 := by
    simp only [wires,edgeAt,quot,rem,decide_eq_true_eq,Nat.mul_add_div (by decide : 0<9),
      Nat.div_eq_of_lt hk,Nat.add_zero,here_site hp,Nat.mul_add_mod,Nat.mod_eq_of_lt hk]
  unfold labels
  rw [tally_eq (y:=digit (wires a l j (edgeAt a p k))) (fun _ h => lift_wires ha hp hk h),
    digit_tally,eq,← (radix_ok a).2,Nat.mod_eq_of_lt]
  split
  · exact Nat.lt_succ_of_le (flow_limit hp ..)
  · exact Nat.succ_pos _

theorem via4 {X Y A1 A2 A3 A4 : Type} [Wire X] [Wire Y]
    [Wire A1] [Wire A2] [Wire A3] [Wire A4] (g : A1 → A2 → A3 → A4 → Y)
    (m : Prog (fun p : A1 × A2 × A3 × A4 => g p.1 p.2.1 p.2.2.1 p.2.2.2))
    {x1 : X → A1} {x2 : X → A2} {x3 : X → A3} {x4 : X → A4}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => g (x1 a) (x2 a) (x3 a) (x4 a)) :=
  Prog.seq m (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))

theorem via5 {X Y A1 A2 A3 A4 A5 : Type} [Wire X] [Wire Y]
    [Wire A1] [Wire A2] [Wire A3] [Wire A4] [Wire A5] (g : A1 → A2 → A3 → A4 → A5 → Y)
    (m : Prog (fun p : A1 × A2 × A3 × A4 × A5 => g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {x1 : X → A1} {x2 : X → A2} {x3 : X → A3} {x4 : X → A4} {x5 : X → A5}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => g (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) :=
  Prog.seq m (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 (Prog.pair hx4 hx5))))

theorem wires.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => wires (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ × ℕ => wires p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold wires
    find_prog
  exact via4 wires localCode hx1 hx2 hx3 hx4

theorem awake.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => awake (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ => awake p.1 p.2.1 p.2.2) := by
    unfold awake
    find_prog
  exact via3 awake localCode hx1 hx2 hx3

theorem seedBit.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Word} {x5 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) (hx5 : Prog x5) :
    Prog (fun a => seedBit (x1 a) (x2 a) (x3 a) (x4 a) (x5 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ × Word × ℕ => seedBit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
    unfold seedBit
    find_prog
  exact via5 seedBit localCode hx1 hx2 hx3 hx4 hx5

theorem seed.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => seed (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ × Word => seed p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold seed
    find_prog
  exact via4 seed localCode hx1 hx2 hx3 hx4

theorem lift.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => lift (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ × Word => lift p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold lift
    find_prog
  exact via4 lift localCode hx1 hx2 hx3 hx4

end SafeFind.Strip
