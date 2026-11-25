import PhysicalPnp.AnchoredWordRaw
import PhysicalPnp.AnchoredWordCNFWork

/-! Compute the suffix table with one resident prefix dictionary. Work
counts whole-word equality/suffix comparisons, end-index comparisons,
list cells and transitions. A string comparison examines at most linearly
many bits in the lengths of its operands. -/
namespace PhysicalPnp.AnchoredWord.Work

abbrev Meter := ClauseEnergyPolynomial.Meter
abbrev Dict := List (List Bool)

def seek (ds : Dict) : List Bool → Meter (List Bool)
  | [] => ⟨[], 1⟩
  | b :: w =>
    if b :: w ∈ ds then ⟨b :: w, ds.length+1⟩
    else let rest := seek ds w; ⟨rest.value, rest.work + ds.length+1⟩

theorem seek_value (rs : List Ban) (w : List Bool) : (seek (states rs) w).value = summary rs w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [seek, summary]; split <;> simp_all

theorem seek_work (ds : Dict) (w : List Bool) : (seek ds w).work ≤ (w.length+1)*(ds.length+1) := by
  induction w with
  | nil => simp [seek]
  | cons b w ih =>
    simp only [seek, List.length_cons]
    rw [Nat.succ_mul]
    split <;> dsimp only <;> omega

def edges (ds : Dict) : Dict → Meter Dict
  | [] => ⟨[], 1⟩
  | q :: qs =>
    let l := seek ds (q++[false])
    let r := seek ds (q++[true])
    let tail := edges ds qs
    ⟨l.value :: r.value :: tail.value, l.work+r.work+tail.work+2*q.length+4⟩

theorem edges_value (rs : List Ban) (prev : Dict) : (edges (states rs) prev).value = images rs prev := by
  induction prev with
  | nil => rfl
  | cons q qs ih => simp [edges, images, seek_value, nextState, ih]

theorem images_length (rs : List Ban) (prev : Dict) : (images rs prev).length = 2*prev.length := by
  induction prev with
  | nil => rfl
  | cons q qs ih =>
    simp only [images, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

def edgeFee (d : ℕ) := 2*((d+2)*(d+1))+2*d+4

theorem edges_work (ds prev : Dict) (short : ∀ q ∈ prev, q.length ≤ ds.length) :
    (edges ds prev).work ≤ 1+prev.length*edgeFee ds.length := by
  induction prev with
  | nil => simp [edges]
  | cons q qs ih =>
    have h := short q (by simp)
    have fee (b : Bool) : (seek ds (q++[b])).work ≤ (ds.length+2)*(ds.length+1) :=
      (seek_work ..).trans (Nat.mul_le_mul_right _ (by simp; omega))
    have rest := ih (fun x hx => short x (by simp [hx]))
    simp only [edges, List.length_cons, Nat.succ_mul]
    unfold edgeFee at *
    have l := fee false
    have r := fee true
    omega

private theorem pattern_size (rs : List Ban) (p : Ban) (mem : p ∈ rs) :
    p.pattern.length ≤ (rs.map fun r => r.pattern.length).sum := by
  induction rs with
  | nil => simp at mem
  | cons r rs ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · simp
    · exact (ih h).trans (by simp)

theorem state_size (rs : List Ban) (q : List Bool) (mem : q ∈ states rs) : q.length ≤ (states rs).length := by
  rcases (mem_states ..).mp mem with rfl | ⟨p, hp, prefix_⟩
  · simp
  · exact (prefix_.length_le.trans (pattern_size rs p hp)).trans (by rw [state_count]; omega)

def step (rs : List Ban) (ds : Dict) (i : ℕ) (prev : Dict) : Meter Dict :=
  let next := edges ds prev
  let result := ds.filter fun q => decide (q ∈ next.value ∧ Clear rs i q)
  ⟨result, next.work + ds.length*(next.value.length+2*rs.length+2)+1⟩

def run (rs : List Ban) (ds : Dict) : ℕ → Meter Dict
  | 0 => ⟨if Valid rs [] then [[]] else [], 2*rs.length+1⟩
  | i+1 => let prev := run rs ds i; let s := step rs ds (i+1) prev.value
           ⟨s.value, prev.work+s.work⟩

theorem run_value (rs : List Ban) (i : ℕ) : (run rs (states rs) i).value = reachable rs i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [run, step, ih, edges_value, reachable, layer]

def layerFee (d c : ℕ) := 2+d*edgeFee d+d*(2*d+2*c+2)

theorem run_work (rs : List Ban) (n : ℕ) :
    (run rs (states rs) n).work ≤ 2*rs.length+1+n*layerFee (states rs).length rs.length := by
  induction n with
  | zero => simp [run]
  | succ i ih =>
    have cap := budget rs i
    have small (q : List Bool) (mem : q ∈ reachable rs i) : q.length ≤ (states rs).length := by
      obtain ⟨w, _, _, rfl⟩ := (mem_reachable ..).mp mem
      exact state_size rs _ (summary_spec rs w).1
    have ew := (edges_work (states rs) (reachable rs i) small).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 1)
    have table := Nat.mul_le_mul_left (states rs).length
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 cap) (2*rs.length)) 2)
    simp only [run, step, run_value, edges_value, images_length]
    rw [Nat.succ_mul i (layerFee (states rs).length rs.length)]
    unfold layerFee at *
    omega

end PhysicalPnp.AnchoredWord.Work
