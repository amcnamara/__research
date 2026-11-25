import PhysicalPnp.BalancedCoverRawOccurrences

/-! Doubled and Boolean assignments on the actual numeric board. A label in the
printed directory is decoded by its inverse numbering. All other numbers receive zero. -/

namespace PhysicalPnp.BalancedCoverRaw

open BalancedCoverSource (clauses neg Rows Split)
open WiringSATTriples
open WiringResidue (Wiring move)

theorem rows_map (W : Wiring V) (f : V → U) (z : U → ℤ) :
    Rows (W.map (move f)) z ↔ Rows W (z ∘ f) := by
  simp only [Rows,List.forall_mem_map,move,Function.comp_def]

theorem split_pullback (W : Wiring V) (f : V → U) (y : U → ℤ)
    (s : Split (W.map (move f)) y) : Split W (y ∘ f) := by
  obtain ⟨a,b,ha,hb,total⟩ := s
  exact ⟨a ∘ f,b ∘ f,(check_map ..).mp ha,(check_map ..).mp hb,fun i => total (f i)⟩

private def store (e : V ≃ Fin d) (empty : U) (f : V → U) (i : ℕ) : U :=
  if h : i<d then f (e.symm ⟨i,h⟩) else empty

private theorem store_at (e : V ≃ Fin d) (empty : U) (f : V → U) (v : V) :
    store e empty f (e v).val=f v := by simp [store,(e v).isLt]

private theorem store_recover (e : V ≃ Fin d) (empty : U) (f : V → U) :
    store e empty f ∘ (fun v => (e v).val)=f := by
  funext v
  exact store_at e empty f v

def numSetting (k : ℕ) : ℕ → ℤ :=
  store (numbering (clauses k)) 0 (BalancedCoverSource.setting k)

theorem setting_at (k : ℕ) (v : Site (clauses k)) :
    numSetting k (label k v)=BalancedCoverSource.setting k v := store_at _ _ _ _

theorem setting_rows (k : ℕ) : Rows (board (raw k)) (numSetting k) := by
  have recovers : numSetting k ∘ label k=BalancedCoverSource.setting k :=
    store_recover (numbering (clauses k)) 0 (BalancedCoverSource.setting k)
  have row := (congrArg (Rows (compile (clauses k))) recovers).mpr (BalancedCoverSource.setting_rows k)
  exact (congrArg (fun W => Rows W (numSetting k)) (raw_board k)).mpr
    ((rows_map (compile (clauses k)) (label k) (numSetting k)).mpr row)

theorem setting_range (k i : ℕ) : 0≤numSetting k i ∧ numSetting k i≤2 := by
  unfold numSetting store
  split
  · exact BalancedCoverSource.setting_range k _
  · decide

theorem setting_neg (k : ℕ) : numSetting k (raw_neg k)=1 := setting_at k (neg k)

theorem split_neg (k : ℕ) (y : ℕ → ℤ) (s : Split (board (raw k)) y) : y (raw_neg k)=0 := by
  have numbered := (congrArg (fun W => Split W y) (raw_board k)).mp s
  exact BalancedCoverSource.split_neg k (y ∘ label k)
    (split_pullback (compile (clauses k)) (label k) y numbered)

theorem blocked_start (k : ℕ) : ¬Split (board (raw k)) (numSetting k) := by
  intro s
  have zero := split_neg k _ s
  rw [setting_neg] at zero
  contradiction

def numPositive (k : ℕ) : ℕ → Bool :=
  store (numbering (clauses k)) false (BalancedCoverSource.positive k)

theorem positive_at (k : ℕ) (v : Site (clauses k)) :
    numPositive k (label k v)=BalancedCoverSource.positive k v := store_at _ _ _ _

theorem positive_ok (k : ℕ) : Checks (board (raw k)) (numPositive k) := by
  have recovers : numPositive k ∘ label k=BalancedCoverSource.positive k :=
    store_recover (numbering (clauses k)) false (BalancedCoverSource.positive k)
  have row := (congrArg (Checks (compile (clauses k))) recovers).mpr (BalancedCoverSource.positive_ok k)
  exact (congrArg (fun W => Checks W (numPositive k)) (raw_board k)).mpr
    ((check_map (compile (clauses k)) (label k) (numPositive k)).mpr row)

def numTarget (k i : ℕ) : ℤ := ((numPositive k i).toNat:ℤ)+(numPositive k i).toNat

theorem target_split (k : ℕ) : Split (board (raw k)) (numTarget k) :=
  ⟨numPositive k,numPositive k,positive_ok k,positive_ok k,fun _ => rfl⟩

end PhysicalPnp.BalancedCoverRaw
