import SafeFindCyclic

/-! Direct labels for the earlier lifts. In each shear pair the two
edges entering the same right vertex carry complementary amounts. -/
namespace SafeFind.Strip

def rise (a r x y : ℕ) :=
  if x == 0 then 2*a*minus a y r else 0

def flow (a r : ℕ) (p : Point) (k : ℕ) :=
  if k == 0 then modulus a - 1 else
  if k == 1 then modulus a - 2*prev a p.1 else
  if k == 2 then 2*p.1 else
  if k == 5 then modulus a - rise a r p.1 (prev a p.2) else
  if k == 6 then rise a r p.1 p.2 else 0

def sumOut (p : Point) (f : Point → ℕ → ℕ) :=
  ((List.range 9).map (fun k => f p k)).sum

def sumIn (a : ℕ) (p : Point) (f : Point → ℕ → ℕ) :=
  ((List.range 9).map (fun k => modulus a - f (src a p k) k)).sum

variable {a x y r : ℕ} {p : Point}

theorem height_limit (a : ℕ) : sites a < modulus a := by
  have := (radix_ok a).1
  omega

theorem along_limit (hx : x < a) : 2*x ≤ modulus a := by
  have h := Nat.le_mul_of_pos_right a (Nat.zero_lt_of_lt hx)
  have t := height_limit a
  unfold sites area at t
  omega

theorem rise_limit (a r x y : ℕ) : rise a r x y ≤ modulus a := by
  unfold rise
  by_cases h : a=0
  · simp [h]
  have d : minus a y r < a := Nat.mod_lt _ (Nat.pos_of_ne_zero h)
  have w := Nat.mul_le_mul_left (2*a) d.le
  rw [Nat.mul_assoc 2 a a] at w
  split
  · exact w.trans (height_limit _).le
  · exact Nat.zero_le _

theorem flow_limit (hp : Inside a p) (r k : ℕ) : flow a r p k ≤ modulus a := by
  unfold flow
  split_ifs <;> first | exact Nat.sub_le _ _ | exact along_limit hp.1 |
                          exact rise_limit .. | exact Nat.zero_le _

theorem difference (_hx : x<a) (hy : y<a) (hr : r<a) :
    rise a r x y + (if x=0 ∧ y=r then sites a else 0) =
      rise a r x (prev a y) + (if x=0 then 2*a else 0) := by
  by_cases h : x=0
  · have hm : minus a y r < a := Nat.mod_lt _ (Nat.zero_lt_of_lt hy)
    simpa only [rise,h,beq_self_eq_true,ite_true,true_and,prev_minus hy,
      moved_zero hy hr,Nat.mul_assoc,sites,area] using slope hm (2*a)
  · simp [rise,h]

/-- Left outgoing sum. The sole deficit is H at (0,r). -/
theorem sent (hp : Inside a p) (hr : r<a) :
    sumOut p (flow a r) + (if p.1=0 ∧ p.2=r then sites a else 0) =
      3*modulus a + 1 := by
  change modulus a - 1 + (modulus a - 2*prev a p.1 + (2*p.1 +
    (0 + (0 + (modulus a - rise a r p.1 (prev a p.2) + (rise a r p.1 p.2 +
     (0+(0+0)))))))) + _ = _
  have := height_limit a
  have := difference hp.1 hp.2 hr
  have := slope hp.1 2
  have := along_limit (prev_lt hp.1)
  have := rise_limit a r p.1 (prev a p.2)
  omega

/-- The right side uses bitwise complements, also when a label is zero. -/
theorem received (hp : Inside a p) (r : ℕ) :
    sumIn a p (flow a r) = 6*modulus a + 1 := by
  let x := p.1
  let y := p.2
  let m := modulus a
  change m - (m-1) +
    (m - (m - 2*prev a (minus a x (2*y))) +
     (m - 2*minus a x (2*y+1) +
      (m-0 + (m-0 + (m - (m - rise a r x (prev a (minus a y (2*x)))) +
        (m - rise a r x (minus a y (2*x+1)) + (m-0+(m-0+0)))))))) = 6*m+1
  rw [minus_succ hp.1,minus_succ hp.2]
  have hm : 0 < m := Nat.zero_lt_of_lt (height_limit _)
  have lt : minus a x (2*y) < a := Nat.mod_lt _ (Nat.zero_lt_of_lt hp.1)
  have h : 2*prev a (minus a x (2*y)) ≤ m := along_limit (prev_lt lt)
  have q : rise a r x (prev a (minus a y (2*x))) ≤ m := rise_limit ..
  dsimp only [x,y] at h q ⊢
  omega

theorem rise.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ} {x4 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => rise (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ × ℕ => rise p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold rise
  find_prog

theorem flow.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Point} {x4 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => flow (x1 a) (x2 a) (x3 a) (x4 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Point × ℕ => flow p.1 p.2.1 p.2.2.1 p.2.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 (Prog.pair hx3 hx4)))
  unfold flow
  find_prog

#print axioms sent
#print axioms received
end SafeFind.Strip
