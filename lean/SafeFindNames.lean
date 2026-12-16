import SafeFindPorts

/-! Primary names in zero-based order. X and T have two digits per
trit. Every edge, including every parallel edge, has its own register. -/
namespace SafeFind.Strip

def startT (a i : ℕ) := 2*(sites a+i)
def pay (a i : ℕ) := 4*sites a + i
def labelName (a e j : ℕ) := 5*sites a + radix a * e + j
def constant (a : ℕ) := 5*sites a + radix a * (9*area a)

def ribbon (a e : ℕ) (v : Bool) : Clause :=
  (List.range (radix a)).map (fun j => (labelName a e j,v))

def portsAt (a i : ℕ) :=
  (ports a i).map (fun e => ribbon a e (decide (i < area a)))

def initial (a i : ℕ) : Clause :=
  (List.range (radix a + 4)).map (fun j =>
    if j == 0 then down (pay a i) else (constant a,decide (j < radix a)))

def labels (w : Word) (a : ℕ) : Labels :=
  fun p k => tally (fun j => bit w (labelName a (edgeAt a p k) j)) (radix a)

def paid (w : Word) (a i : ℕ) := bit w (pay a i)

variable {a e j i n : ℕ} {v : Bool} {u : Clause}

theorem radix_min (ha : 0<a) : 4 ≤ radix a := by
  have h := big ha
  have g := (radix_ok a).2
  by_contra ht
  have w := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show radix a ≤ 3 by omega)
  omega

theorem pay_lt (hi : i < sites a) : pay a i < constant a := by
  unfold pay constant
  omega

theorem name_lt (he : e < 9*area a) (hj : j < radix a) :
    labelName a e j < constant a := by
  have h := Nat.mul_le_mul_left (radix a) he
  rw [Nat.mul_succ] at h
  unfold labelName constant
  omega

theorem labels_small (w : Word) (a : ℕ) : Small a (labels w a) := by
  intro p _ k _
  unfold labels
  have t := tally_lt (fun j => bit w (labelName a (edgeAt a p k) j)) (radix a)
  rw [← (radix_ok a).2] at t
  exact Nat.le_of_lt_succ t

@[simp] theorem ribbon_size (a e : ℕ) (v : Bool) : (ribbon a e v).length = radix a := by
  simp [ribbon]

theorem below_ribbon (he : e < 9*area a) (hn : constant a<n) :
    Below n (ribbon a e v) :=
  below_map _ fun _ h => lt_trans (name_lt he h) hn

theorem below_ports (hn : constant a<n) (h : u ∈ portsAt a i) : Below n u := by
  obtain ⟨_,he,rfl⟩ := List.mem_map.mp h
  exact below_ribbon (port_small he) hn

theorem width_ports (h : u ∈ portsAt a i) : u.length ≤ radix a+4 := by
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  rw [ribbon_size]
  omega

theorem nine (ha : 0<a) (hi : i<sites a) : (portsAt a i).length = 9 := by
  rw [portsAt,List.length_map,ports_size ha hi]

@[simp] theorem width_initial (a i : ℕ) : (initial a i).length = radix a+4 := by
  simp [initial]

theorem below_initial (hi : i<sites a) (hn : constant a<n) :
    Below n (initial a i) := by
  apply below_map
  intro j _
  split
  · exact lt_trans (pay_lt hi) hn
  · exact hn

theorem startT.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => startT (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => startT p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold startT
  find_prog

theorem pay.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => pay (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => pay p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold pay
  find_prog

theorem labelName.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => labelName (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × ℕ => labelName p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold labelName
  find_prog

theorem constant.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => constant (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => constant p) ?_ hx1
  unfold constant
  find_prog

theorem ribbon.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Bool}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => ribbon (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ × Bool => ribbon p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold ribbon
  find_prog

theorem portsAt.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => portsAt (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => portsAt p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold portsAt
  find_prog

theorem initial.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => initial (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => initial p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold initial
  find_prog

end SafeFind.Strip
