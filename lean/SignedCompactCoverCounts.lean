import Std.Tactic

/-! Count the true literal losses changed by one permuted socket, and the shared
incidences among arbitrary selected copies of whole exterior components. -/
namespace SignedCompactCoverCounts

structure Socket where
  active : Bool
  original : Bool
  rerouted : Bool

private theorem changes (xs : List Socket) :
    xs.countP Socket.original + xs.countP (fun e => !e.original && e.rerouted) =
      xs.countP Socket.rerouted + xs.countP (fun e => e.original && !e.rerouted) ∧
    xs.countP (fun e => !e.original && e.rerouted) +
      xs.countP (fun e => e.original && !e.rerouted) ≤ xs.length ∧
    xs.countP (fun e => e.active && e.original) ≤
      xs.countP (fun e => e.active && e.rerouted) + xs.countP (fun e => e.original && !e.rerouted) ∧
    xs.countP (fun e => e.active && e.rerouted) ≤
      xs.countP (fun e => e.active && e.original) + xs.countP (fun e => !e.original && e.rerouted) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> simp [List.countP_cons] <;> omega

/-- A rerouting preserves the number of copies having both exterior literals false.
At most half the sheets' ordinary losses can change in either direction. -/
theorem oneSocket (xs : List Socket)
    (permutation : xs.countP Socket.original = xs.countP Socket.rerouted) :
    xs.countP (fun e => e.active && e.original) ≤
      xs.countP (fun e => e.active && e.rerouted) + xs.length / 2 ∧
    xs.countP (fun e => e.active && e.rerouted) ≤
      xs.countP (fun e => e.active && e.original) + xs.length / 2 := by
  have hh := changes xs
  omega

def shared (n : Nat) := if 2 ≤ n then n else 0

private theorem sheetSum (sheets : List (Nat × Nat))
    (single : ∀ x ∈ sheets, x.1 ≤ 1) :
    (sheets.map (fun x => shared (x.1+x.2))).sum ≤ 2*(sheets.map Prod.snd).sum := by
  induction sheets with
  | nil => decide
  | cons x xs ih =>
    have one := single x (List.mem_cons_self ..)
    have head : shared (x.1+x.2) ≤ 2*x.2 := by unfold shared; split <;> omega
    have rest := ih (fun t ht => single t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    omega

/-- Designate the most frequent component at this pivot. A sheet includes it at
most once. The other incidences have sum at most the number of other slots times
their largest multiplicity; their sum plus that maximum is the level-set charge. -/
theorem coverLayers (sheets : List (Nat × Nat)) (slots maximum : Nat)
    (single : ∀ x ∈ sheets, x.1 ≤ 1)
    (bounded : (sheets.map Prod.snd).sum ≤ slots*maximum) :
    (slots+1)*(sheets.map (fun x => shared (x.1+x.2))).sum ≤
      2*slots*((sheets.map Prod.snd).sum+maximum) := by
  let t := (sheets.map Prod.snd).sum
  have b : 2*t ≤ 2*(slots*maximum) := Nat.mul_le_mul_left 2 bounded
  calc
    _ ≤ (slots+1)*(2*t) := Nat.mul_le_mul_left _ (sheetSum sheets single)
    _ = 2*slots*t + 2*t := by simp [Nat.add_mul, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]
    _ ≤ 2*slots*t + 2*(slots*maximum) := Nat.add_le_add_left b _
    _ = _ := by simp [t, Nat.mul_add, Nat.mul_assoc]

end SignedCompactCoverCounts
