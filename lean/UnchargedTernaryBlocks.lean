import Std

namespace UnchargedBlocks

abbrev F := Fin 3

def words : List (List F) :=
  [[1,1], [1,0,1,2,0,2,2], [1,1,0,1,2,0,2], [1,2,2,0,2,1,0,1,1],
   [1,0,1,2,0,2,1,0,1,1], [1,0,1,2,2,0,2,1,0,1,1]]

def charge : List F → List F → F
  | x::xs, y::ys => x*y + charge xs ys
  | _, _ => 0

def rejects (x : List F) : Bool :=
  words.all (fun w => decide (x.length < w.length) || charge x w != 0)

def avoiding : List F → Prop
  | [] => True
  | a :: l => rejects (a :: l) = true ∧ avoiding l

def candidates : Nat → List (List F)
  | 0 => [[]]
  | n+1 => (candidates n).flatMap fun x =>
      [[0]++x, [1]++x, [2]++x].filter rejects

theorem kept (xs : List F) (h : avoiding xs) : xs ∈ candidates xs.length := by
  induction xs with
  | nil => simp [candidates]
  | cons a l ih =>
    change rejects (a::l) = true ∧ avoiding l at h
    rw [List.length_cons, candidates]
    refine List.mem_flatMap.mpr ⟨l, ih h.2, List.mem_filter.mpr ⟨?_,h.1⟩⟩
    have e : a=0 ∨ a=1 ∨ a=2 := (show ∀ i : F, i=0 ∨ i=1 ∨ i=2 by decide) _
    rcases e with h0|h0|h0 <;> simp [h0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem exhausted : candidates 11 = [] := by decide

theorem eleven (xs : List F) (n : xs.length=11) : ¬ avoiding xs := by
  intro h
  have e := kept xs h
  rw [n, exhausted] at e
  exact List.not_mem_nil e

-- The two four-term charges and the adjacent tests force a sign change.
theorem change : ∀ a b c d : F,
    a+b ≠ 0 → b+c ≠ 0 → c+d ≠ 0 →
    a+b-c+d ≠ 0 → a-b+c+d ≠ 0 → b = 0 → a+c = 0 := by decide

-- The six entries sampled from a sign change at the first negative position.
theorem six : ∀ a : F, a+a-0+(0-a)-(0-a)-(0-a)=0 := by decide

-- Rank repair. The new earlier row isolates the later slack. Then the
-- second new row kills the original block amplitude.
theorem repair : ∀ a b x y u v w : F, a ≠ 0 → b ≠ 0 → u ≠ 0 →
    a*x=0 → b*y+w*x=0 → u*v+y=0 → x=0 ∧ y=0 ∧ v=0 := by decide

#print axioms eleven
#print axioms change
#print axioms six
#print axioms repair
end UnchargedBlocks
