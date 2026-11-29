import RobustQuartet

/-! The literal clean modules used inside the six-occurrence gate and its wire hubs. -/
namespace RobustLift

def cleanScopes (q : Nat) : List (Triple Nat) :=
  (List.range q).flatMap fun a => ((List.range q).filter (fun b => a != b)).map fun b =>
    (a, q+b, 2*q+(2*b+q-a)%q)

def cleanCharge (q : Nat) (w : Nat → Twin) :=
  total (fun s => cost .clean (triple w s)) (cleanScopes q)

def rawIDs (s : Triple Nat) (t : Nat) : List Nat :=
  [2*s.1+(t.testBit 0).toNat,2*s.2.1+(t.testBit 1).toNat,2*s.2.2+(t.testBit 2).toNat]

def cleanIDs (q : Nat) := (cleanScopes q).flatMap fun s => even.map (rawIDs s)

def rawBit (w : Nat → Twin) (i : Nat) := atBit (w (i/2)) (i%2 == 1)

theorem raw_bit_at (w : Nat → Twin) (i : Nat) (b : Bool) :
    rawBit w (2*i+b.toNat) = atBit (w i) b := by
  unfold rawBit
  rw [Nat.mul_add_div (by decide : 0 < 2),Nat.mul_add_mod]
  cases b <;> simp [atBit]

def dotB (val : Nat → Bool) : List Nat → Bool
  | [] => false
  | i::rest => val i ^^ dotB val rest

theorem dot_ids (w : Nat → Twin) (s : Triple Nat) (t : Nat) :
    dotB (rawBit w) (rawIDs s t) = atAddress (triple w s) t := by
  simp [dotB,rawIDs,raw_bit_at,atAddress,triple,parity,Bool.xor_assoc]

theorem zero_row (w : Nat → Twin) (q : Nat) (h : cleanCharge q w = 0) :
    ∀ row ∈ cleanIDs q, dotB (rawBit w) row = false := by
  intro row hr
  obtain ⟨s,hs,hm⟩ := List.mem_flatMap.mp hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hm
  have gs := term_le (cleanScopes q) (fun s => cost .clean (triple w s)) s hs
  have rs := term_le even (fun t => (atAddress (triple w s) t ^^ Kind.clean.rhs t).toNat) t ht
  change cost .clean (triple w s) ≤ cleanCharge q w at gs
  change _ ≤ cost .clean (triple w s) at rs
  rw [h] at gs
  rw [dot_ids]
  apply Bool.toNat_eq_zero.mp
  simp only [Kind.rhs,Bool.xor_false] at rs
  omega

private def toggle (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j::rest => if i=j then rest else j::toggle i rest

private def addMask (xs ys : List Nat) := xs.foldr toggle ys

private def mixedMask (rows : List (List Nat)) := rows.foldr addMask []

private theorem cancel (a b : Bool) : a ^^ (a ^^ b) = b := by cases a <;> cases b <;> decide

private theorem dot_toggle (v : Nat → Bool) (i : Nat) (xs : List Nat) :
    dotB v (toggle i xs) = (v i ^^ dotB v xs) := by
  induction xs with
  | nil => simp [toggle,dotB]
  | cons j rest ih =>
    by_cases h : i=j
    · subst j; simp [toggle,dotB,cancel]
    · simp [toggle,h,dotB,ih,Bool.xor_left_comm]

private theorem dot_add (v : Nat → Bool) (xs ys : List Nat) :
    dotB v (addMask xs ys) = (dotB v xs ^^ dotB v ys) := by
  induction xs with
  | nil => simp [addMask,dotB]
  | cons i rest ih =>
    change dotB v (toggle i (addMask rest ys)) = _
    rw [dot_toggle,ih]; simp [dotB,Bool.xor_assoc]

private theorem dot_mixed (v : Nat → Bool) (rows : List (List Nat))
    (h : ∀ r ∈ rows, dotB v r=false) : dotB v (mixedMask rows)=false := by
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    change dotB v (addMask a (mixedMask rest)) = false
    rw [dot_add,h a (by simp),ih (fun r hr => h r (by simp [hr]))]; rfl

private def valid (indices target : List Nat) : Bool :=
  let rows := indices.map fun i => (cleanIDs 5)[i]!
  rows.all (fun r => (cleanIDs 5).contains r) &&
    (addMask target (mixedMask rows) == [])

private theorem certificate (w : Nat → Twin) (h : cleanCharge 5 w=0) (ids target : List Nat)
    (ok : valid ids target=true) : dotB (rawBit w) target=false := by
  let rows := ids.map fun i => (cleanIDs 5)[i]!
  obtain ⟨hrows,heq⟩ := Bool.and_eq_true_iff.mp ok
  have hm : dotB (rawBit w) (mixedMask rows)=false := dot_mixed _ _ (fun r hr =>
    zero_row _ _ h r (List.contains_iff_mem.mp (List.all_eq_true.mp hrows r hr)))
  have eq : addMask target (mixedMask rows) = [] := beq_iff_eq.mp heq
  have ends := congrArg (dotB (rawBit w)) eq
  rw [dot_add,hm] at ends
  simpa [dotB] using ends

private def baseWitness : List (List Nat) :=
  [[],
   [0,4,12,20,24,28,36,40],
   [4,16,20,32],
   [0,16,24,36,40,48],
   [0,8,12,24,28,32,36,64],
   [],
   [16,24,36,40],
   [0,12,16,20,24,28,36,40],
   [0,12,24,28,32,36],
   [4,12,16,20],
   [],
   [0,4,8,12,20,28,36,40],
   [0,4,16,20,32,36],
   [16,24,32,40],
   [0,12,16,28,32,36]]

private def slopeWitness : List (List Nat) :=
  [[],
   [4,6,16,18],
   [4,6,17,18,32,33],
   [4,6,17,18,48,49],
   [4,6,17,18,64,65],
   [4,6,17,18],
   [0,1],
   [4,5],
   [8,9],
   [12,13],
   [4,6,16,18,24,26],
   [8,10],
   [0,2],
   [12,14],
   [4,6]]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem base_certificates : ∀ i : Fin 15,
    valid baseWitness[i.val]! [2*i.val,2*(5*(i.val/5))]=true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem slope_certificates : ∀ i : Fin 15,
    valid slopeWitness[i.val]! [2*i.val,2*i.val+1,0,1]=true := by decide

private theorem two_zero (a b : Bool) (h : (a ^^ b)=false) : a=b := by
  revert h; cases a <;> cases b <;> decide

private theorem four_zero (a b c d : Bool) (h : (a ^^ (b ^^ (c ^^ d)))=false) :
    (a ^^ b)=(c ^^ d) := by
  revert h; cases a <;> cases b <;> cases c <;> cases d <;> decide

@[simp] theorem raw_even (w : Nat → Twin) (i : Nat) : rawBit w (2*i) = (w i).1 := by
  simpa [atBit] using raw_bit_at w i false

@[simp] theorem raw_odd (w : Nat → Twin) (i : Nat) : rawBit w (2*i+1) = (w i).2 := by
  simpa [atBit] using raw_bit_at w i true

theorem clean_five_base (w : Nat → Twin) (h : cleanCharge 5 w=0) (i : Fin 15) :
    (w i.val).1 = (w (5*(i.val/5))).1 := by
  apply two_zero
  have a := certificate w h _ _ (base_certificates i)
  simpa [dotB] using a

theorem clean_five_slope (w : Nat → Twin) (h : cleanCharge 5 w=0) (i : Fin 15) :
    slope (w i.val) = slope (w 0) := by
  apply four_zero
  have a := certificate w h _ _ (slope_certificates i)
  simpa [dotB,rawBit,atBit,Nat.mul_add_div (by decide : 0 < 2),Nat.mul_add_mod] using a

end RobustLift
