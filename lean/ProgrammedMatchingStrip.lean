import TwoIndependentStripReadings

/- A Boolean variable travels through all the rows. A second bit in
   a horizontal pair records whether this clause can already be met. -/
open TwoIndependentStripReadings

namespace ProgrammedMatchingStrip

local instance : Neg F := ⟨fun x => 0-x⟩

def rail (b : Bool) : F := if b then 2 else 1
def code (s enabled : Bool) : F := if s == enabled then 1 else 2
def flag (s x : Bool) : State := atState (rail s * rail x)

def entry (s : Bool) : Column := if s then empty 0 1 0 else empty 1 0 0
def finish (s : Bool) : Column := if s then empty 1 0 1 else empty 0 1 1

def emit (c : F) : List Column := [O, (0,0,2,0,c), (1,1,2,0,-c)]
def wire (a : F) : List Column := [empty a (-a) 0, O, O, empty a (-a) 0]
def left (s e t : Bool) : List Column :=
  let a := rail s
  let c := code s e
  [O, (0,0,2*a,c,0), (0,a,0,-c,0)] ++ wire a ++ [(0,0,0,0,rail t)]
def middle (r t : Bool) : Column := (0,0,0,rail r,rail t)
def right (s r : Bool) : List Column :=
  let a := rail s
  [(0,0,2*a,rail r-a,0), empty 0 (2*a) 0, O, empty a a 0, empty 0 a 0] ++ wire a

def test (s e r t : Bool) : List Column :=
  left s e t ++ [middle r t] ++ right s r

set_option maxHeartbeats 12000000

theorem boundary : (∀ i j : F,
  (pass A [empty 1 1 1] (i,j) ↔ (i,j) = A) ∧ (pass (i,j) [empty 1 1 1] A ↔ (i,j) = A)) ∧
    (∀ s e : Bool, paths A (emit (code s e)) = [A]) ∧
    (∀ (s : Bool) (i j : F),
      (pass A [entry s] (i,j) ↔ (i,j) = flag s false) ∧
      (pass (i,j) [finish s] A ↔ (i,j) = flag s true)) := by
  unfold pass
  decide

def check (s e x r t : Bool) : Bool :=
  let L := paths (flag s x) (test s e r t)
  let expected := x || (e && r == s)
  L.all (fun p => p == flag s false || p == flag s true) &&
    (L.contains (flag s false) == (r == t)) &&
    (L.contains (flag s true) == (r == t && expected))

theorem allExits : ∀ s e x r t : Bool, check s e x r t = true := by
  decide

def observed (u v : Bool) : List F :=
  let start := flag true u
  (paths start (left true false v)).flatMap fun x =>
    (transfer x (middle v v)).filterMap fun y =>
      if (paths y (right true v)).contains start then
        some (1 - (x.1 + rail v - y.1))
      else none

theorem exactObservation : ∀ (u v : Bool) (z : F),
    (observed u v).contains z = true ↔ z = (if u then 1 else 0) + (if v then 1 else 0) := by
  decide

theorem physical (s e x r t : Bool) (z : State) :
    pass (flag s x) (test s e r t) z ↔
      r = t ∧ (z = flag s false ∨ (z = flag s true ∧ (x = true ∨ e = true ∧ r = s))) := by
  have h := allExits s e x r t
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨good,off⟩,on⟩ := h
  rw [Bool.eq_iff_iff] at off on
  simp only [List.contains_iff_mem, beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true] at off on
  rw [pass, List.contains_iff_mem]
  constructor
  · intro h
    rcases good z h with hz|hz
    · subst z
      exact ⟨off.mp h, Or.inl rfl⟩
    · subst z
      exact ⟨(on.mp h).1, Or.inr ⟨rfl,(on.mp h).2⟩⟩
  · rintro ⟨heq, hz|⟨hz,hx⟩⟩
    · subst z
      exact off.mpr heq
    · subst z
      exact on.mpr ⟨heq,hx⟩

structure Visit where
  enabled : Bool
  before : Bool
  after : Bool

def reads (s : Bool) (u : Visit) := u.enabled && u.before == s

def connected (s : Bool) : State → List Visit → State → Prop
  | x, [], y => y = x
  | x, h::rest, y => ∃ m, pass x (test s h.enabled h.before h.after) m ∧ connected s m rest y

theorem clause (s x : Bool) (l : List Visit) :
    connected s (flag s x) l (flag s true) ↔
    (∀ v ∈ l, v.before = v.after) ∧ (x = true ∨ l.any (reads s) = true) := by
  induction l generalizing x with
  | nil => cases s <;> cases x <;> simp [connected] <;> decide
  | cons v tail ih =>
    simp only [connected,physical,List.forall_mem_cons,List.any_cons,
               Bool.or_eq_true,reads,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨m,⟨eq,h|⟨h,hx⟩⟩,rest⟩
      · subst m
        have r := (ih false).mp rest
        exact ⟨⟨eq,r.1⟩,Or.inr (Or.inr (r.2.resolve_left (by decide)))⟩
      · subst m
        exact ⟨⟨eq,((ih true).mp rest).1⟩, hx.imp_right Or.inl⟩
    · rintro ⟨⟨eq,h⟩,hx|hv|hr⟩
      · exact ⟨_,⟨eq, Or.inr ⟨rfl, Or.inl hx⟩⟩,(ih true).mpr ⟨h,Or.inl rfl⟩⟩
      · exact ⟨_,⟨eq, Or.inr ⟨rfl, Or.inr hv⟩⟩,(ih true).mpr ⟨h,Or.inl rfl⟩⟩
      · exact ⟨_,⟨eq, Or.inl rfl⟩,(ih false).mpr ⟨h, Or.inr hr⟩⟩

-- A single positive row with exactly two enabled complementary bits.
-- Whenever the row accepts, the flag at every cut between them is u.
theorem between (u a b c d : Bool)
    (first : (a = true → u = true)) (idle : (b = true → a = true))
    (more : (c = true → b = true))
    (last : (d = true → c = true ∨ (!u) = true))
    (ok : d = true) :
    a = u ∧ b = u ∧ c = u := by
  cases u <;> simp_all

-- Displacement from the split to the observation.
theorem probeIndex (k i j : Nat) :
    ((3*i+1)*k + 5 + 18*j + 8) = (3*i*k + 5 + 18*j + 8) + k := by
  rw [Nat.add_mul, Nat.one_mul]
  omega

#print axioms between
#print axioms probeIndex
#print axioms physical
#print axioms clause
#print axioms exactObservation
#print axioms boundary
#print axioms allExits
end ProgrammedMatchingStrip
