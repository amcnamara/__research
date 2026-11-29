import RobustModules

/-! The 496 signed rows of each AND/NAND gate and its attaining wire section. -/
namespace RobustLift

abbrev LocalBits := Fin 6 → Nat → Twin
abbrev Active := Fin 6 → Bool → Twin
abbrev GateNames := Fin 6 → Nat → Nat

def six (a b c d e f : Bool) (m : Fin 6) : Bool :=
  match m.val with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

def wireSlopes (r x y z : Bool) := six r (r ^^ x) r (r ^^ y) (r ^^ z) (r ^^ z)
def gateError (x y z inv : Bool) := z ^^ (inv ^^ (x && y))
def activeIndex (m : Fin 6) (second : Bool) := 5*(m.val/2)+second.toNat
def attachIndex (m : Fin 6) := 5*((m.val/2+1)%3)+4
def active (w : LocalBits) : Active := fun m t => w m (activeIndex m t)

def crossCharge (f : Active) (inv : Bool) :=
  cost (.odd true inv) (f 0 false,f 2 false,f 4 false) +
  cost (.odd false false) (f 0 true,f 3 false,f 5 false) +
  cost (.odd false false) (f 1 false,f 2 true,f 5 true) +
  cost (.odd false false) (f 1 true,f 3 true,f 4 true)

def gateCharge (w : LocalBits) (inv : Bool) :=
  total (fun m => cleanCharge 5 (w m)) (List.finRange 6) + crossCharge (active w) inv

def crossGroups (n : GateNames) (inv : Bool) : List Group :=
  let p := fun m t => n m (activeIndex m t)
  [⟨(p 0 false,p 2 false,p 4 false),.odd true inv⟩,
   ⟨(p 0 true,p 3 false,p 5 false),.odd false false⟩,
   ⟨(p 1 false,p 2 true,p 5 true),.odd false false⟩,
   ⟨(p 1 true,p 3 true,p 4 true),.odd false false⟩]

def cleanGroups (q : Nat) (n : Nat → Nat) : List Group :=
  (cleanScopes q).map fun s => ⟨triple n s,.clean⟩

def gateGroups (n : GateNames) (inv : Bool) : List Group :=
  (List.finRange 6).flatMap (fun m => cleanGroups 5 (n m)) ++ crossGroups n inv

theorem total_flatMap (f : β → Nat) (g : α → List β) (xs : List α) :
    total f (xs.flatMap g) = total (fun x => total f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,total_append,ih]

theorem clean_group_cost (w : Nat → Bool) (q : Nat) (n : Nat → Nat) :
    total (groupCost w) (cleanGroups q n) = cleanCharge q (fun i => readPair w (n i)) := by
  rw [cleanGroups,total_map]; rfl

theorem gate_group_cost (w : Nat → Bool) (n : GateNames) (inv : Bool) :
    total (groupCost w) (gateGroups n inv) = gateCharge (fun m i => readPair w (n m i)) inv := by
  rw [gateGroups,total_append,total_flatMap]
  simp only [clean_group_cost,gateCharge]
  congr 1
  simp [crossGroups,crossCharge,total,groupCost,triple,active,Nat.add_assoc]

theorem gate_size (n : GateNames) (inv : Bool) : (gateGroups n inv).length = 124 := by
  simp [gateGroups,crossGroups,cleanGroups,List.length_flatMap,List.finRange,List.ofFn]
  decide

theorem total_gap (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0 ∨ 2 ≤ f x) : total f xs=0 ∨ 2≤total f xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (by simp [hy]))
    simp only [total]; omega

theorem clean_gap (w : Nat → Twin) (q : Nat) : cleanCharge q w=0 ∨ 2≤cleanCharge q w := by
  apply total_gap
  intro s _
  have h := (clean_cost (triple w s)).1
  omega

theorem cross_lower (w : Active) (inv : Bool) : 4 ≤ crossCharge w inv := by
  unfold crossCharge
  have a := odd_cost (w 0 false,w 2 false,w 4 false) true inv
  have b := odd_cost (w 0 true,w 3 false,w 5 false) false false
  have c := odd_cost (w 1 false,w 2 true,w 5 true) false false
  have d := odd_cost (w 1 true,w 3 true,w 4 true) false false
  omega

theorem gate_baseline (w : LocalBits) (inv : Bool) : 4 ≤ gateCharge w inv := by
  unfold gateCharge; have := cross_lower (active w) inv; omega

private theorem reconstruct (p : Twin) : pair p.1 (slope p)=p := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

private theorem active_uniform (w : LocalBits) (d : Fin 6 → Bool) (m : Fin 6) (t : Bool)
    (hc : cleanCharge 5 (w m)=0) (hd : slope (w m (attachIndex m))=d m) :
    active w m t=pair (w m (5*(m.val/2))).1 (d m) := by
  have geom : ∀ (j : Fin 6) (t : Bool), activeIndex j t < 15 ∧
      attachIndex j < 15 ∧ activeIndex j t / 5 = j.val/2 := by decide
  obtain ⟨ha,hb,hdiv⟩ := geom m t
  have low := clean_five_base (w m) hc ⟨activeIndex m t,ha⟩
  have sl := clean_five_slope (w m) hc ⟨activeIndex m t,ha⟩
  have pin := clean_five_slope (w m) hc ⟨attachIndex m,hb⟩
  change (w m (activeIndex m t)).1 = (w m (5*(activeIndex m t / 5))).1 at low
  rw [hdiv] at low
  exact (reconstruct _).symm.trans ((congrArg (fun a => pair a _) low).trans
    (congrArg (pair _) (sl.trans (pin.symm.trans hd))))

def normal (high d : Fin 6 → Bool) : Active := fun m _ => pair (high m) (d m)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem gateTable : ∀ (r x y z inv a b c d e f : Bool),
    4+2*(gateError x y z inv).toNat ≤
      crossCharge (normal (six a b c d e f) (wireSlopes r x y z)) inv := by decide

private theorem recoverSix (f : Fin 6 → Bool) : six (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) = f := by
  funext i
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 := by
    rcases i with ⟨i,hi⟩
    simp [Fin.ext_iff]; omega
  rcases e with h|h|h|h|h|h <;> subst i <;> rfl

/-- If its attachment slopes agree with the decoded wires, a wrong gate costs two extra rows. -/
theorem gate_lower (w : LocalBits) (r x y z inv : Bool)
    (agree : ∀ m, slope (w m (attachIndex m)) = wireSlopes r x y z m) :
    4+2*(gateError x y z inv).toNat ≤ gateCharge w inv := by
  let clean := total (fun m => cleanCharge 5 (w m)) (List.finRange 6)
  have cases' := total_gap (List.finRange 6) (fun m => cleanCharge 5 (w m)) (fun m _ => clean_gap _ _)
  change clean=0 ∨ 2≤clean at cases'
  change _ ≤ clean+crossCharge (active w) inv
  rcases cases' with h | h
  · let high := fun (m : Fin 6) => (w m (5*(m.val/2))).1
    have am : active w=normal high (wireSlopes r x y z) := by
      funext m t
      apply active_uniform _ _ _ _ _ (agree m)
      have mem : m ∈ List.finRange 6 := List.mem_ofFn.mpr ⟨m,rfl⟩
      have sub := term_le (List.finRange 6) (fun m => cleanCharge 5 (w m)) m mem
      change cleanCharge 5 (w m) ≤ clean at sub
      omega
    rw [h,Nat.zero_add,am]
    have ok := gateTable r x y z inv (high 0) (high 1) (high 2) (high 3) (high 4) (high 5)
    rwa [recoverSix] at ok
  · have lb := cross_lower (active w) inv
    have bit : ∀ b : Bool, b.toNat ≤ 1 := by decide
    have limited := bit (gateError x y z inv)
    omega

def preferHigh (d : Fin 6 → Bool) (i j k : Fin 6) (kind : Kind) :=
  decide (2 < cost kind (pair false (d i),pair false (d j),pair false (d k)))

/-- Highest-pivot elimination on the first three crossings, with free variables zero. -/
def exportHigh (d : Fin 6 → Bool) (inv : Bool) :=
  let a := preferHigh d 0 2 4 (.odd true inv)
  let b := preferHigh d 0 3 5 (.odd false false)
  let c := preferHigh d 1 2 5 (.odd false false)
  six false false false (b ^^ c) a c

def moduleSection (m : Fin 6) (high d : Bool) (i : Nat) : Twin :=
  pair (if i/5 = (m.val/2+1)%3 then false else high) d

def gateSection (r x y z inv : Bool) : LocalBits := fun m =>
  let d := wireSlopes r x y z
  moduleSection m (exportHigh d inv m) (d m)

private theorem section_clean : ∀ (m : Fin 6) (a d : Bool),
    cleanCharge 5 (moduleSection m a d) = 0 := by decide

private theorem section_active : ∀ (m : Fin 6) (t a d : Bool),
    moduleSection m a d (activeIndex m t) = pair a d := by decide

theorem section_attach : ∀ (m : Fin 6) (a d : Bool),
    moduleSection m a d (attachIndex m) = pair false d := by decide

private theorem section_table : ∀ r x y z inv : Bool,
    let d := wireSlopes r x y z
    crossCharge (normal (exportHigh d inv) d) inv = 4+2*(gateError x y z inv).toNat := by decide

theorem total_zero (xs : List α) (f : α → Nat) (h : ∀ x ∈ xs, f x = 0) : total f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

theorem gate_attain (r x y z inv : Bool) :
    gateCharge (gateSection r x y z inv) inv = 4+2*(gateError x y z inv).toNat := by
  let d := wireSlopes r x y z
  have ac : active (gateSection r x y z inv) = normal (exportHigh d inv) d := by
    funext m t; exact section_active m t _ _
  unfold gateCharge
  have zero : total (fun m => cleanCharge 5 (gateSection r x y z inv m)) (List.finRange 6) = 0 :=
    total_zero _ _ (fun m _ => section_clean m _ _)
  rw [zero,Nat.zero_add,ac]
  exact section_table r x y z inv

end RobustLift
