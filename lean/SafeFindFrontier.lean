import SafeFindProjection

/-! Completeness of the retained prefixes below the cutoff. -/
namespace SafeFind

/-- May be incomplete only upon supplying enough *distinct* valid words. -/
structure Sample (cap : ℕ) (P : Word → Prop) (l : List Word) : Prop where
  limit : l.length ≤ cap
  unique : l.Nodup
  sound : ∀ w ∈ l, P w
  covers : l.length < cap → ∀ w, P w → w ∈ l

variable {n c : ℕ} {t : Table} {l : List Word}

def children (l : List Word) :=
  l.map (fun w => w++[false]) ++ l.map (fun w => w++[true])

def possible (n : ℕ) (t : Table) (l : List Word) :=
  (children l).filter (check (n+1) t)

def grow (n c : ℕ) (t : Table) (l : List Word) := (possible n t l).take c

theorem all_children {w : Word} (h : w ∈ l) (b : Bool) : w++[b] ∈ children l := by
  unfold children
  cases b
  · exact List.mem_append_left _ (List.mem_map.mpr ⟨w,h,rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨w,h,rfl⟩)

theorem fresh_children (h : l.Nodup) : (children l).Nodup := by
  have each (b : Bool) : (l.map (fun w => w++[b])).Nodup :=
    h.map (fun _ _ eq => List.append_cancel_right eq)
  refine List.nodup_append.mpr ⟨each false,each true,List.disjoint_iff_ne.mpr ?_⟩
  intro a ha b hb e
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  have z := List.append_inj_right' e rfl
  simp at z

theorem count_children (p : Word → Bool)
    (h : ∀ w ∈ l, ∃ b, p (w++[b]) = true) :
    l.length ≤ ((children l).filter p).length := by
  unfold children
  rw [List.filter_append,List.length_append]
  induction l with
  | nil => exact Nat.zero_le _
  | cons w l ih =>
    obtain ⟨b,hb⟩ := h w (by simp)
    have old := ih (by
      intro v hv
      exact h v (List.mem_cons_of_mem _ hv))
    simp only [List.map_cons,List.filter_cons,List.length_cons]
    cases b <;> simp only [hb,↓reduceIte,List.length_cons] <;>
      split <;> (try simp only [List.length_cons]) <;> omega

theorem no_missing (h : Sample c (Joint n (hide n t)) l)
    (small : (possible n t l).length < c) (w : Word) (hw : Joint n (hide n t) w) :
    w ∈ l := by
  by_cases few : l.length < c
  · exact h.covers few w hw
  by_cases pos : 0<n
  · have size : l.length ≤ (possible n t l).length := by
      apply count_children
      intro v hv
      obtain ⟨b,hb⟩ := (h.sound v hv).forth pos
      exact ⟨b,(check_iff ..).mpr hb⟩
    omega
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil l (List.length_pos_iff.mp (by omega))
  have hw' := hw.1
  have hv' := (h.sound v hv).1
  rwa [show w = v from (List.length_eq_zero_iff.mp (by omega)).trans
    (List.length_eq_zero_iff.mp (by omega)).symm]

theorem grow_sample (h : Sample c (Joint n (hide n t)) l) :
    Sample c (Joint (n+1) t) (grow n c t l) := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [grow]
  · exact (fresh_children h.unique).filter _ |>.sublist (List.take_sublist ..)
  · intro w hw
    exact (check_iff ..).mp (List.mem_filter.mp (List.mem_of_mem_take hw)).2
  · intro small w hw
    unfold grow at small ⊢
    rw [List.length_take] at small
    have few : (possible n t l).length < c := by omega
    rw [List.take_of_length_le few.le]
    refine List.mem_filter.mpr ⟨?_,(check_iff ..).mpr hw⟩
    obtain ⟨v,b,rfl,hv⟩ := split_word hw
    exact all_children (no_missing h few v hv) b

theorem root_sample (c : ℕ) (t : Table) :
    Sample c (Joint 0 t) ([[]].take c) := by
  refine ⟨by simp,(show ([[]] : List Word).Nodup by simp).sublist (List.take_sublist ..),
    ?_,?_⟩
  · intro w hw
    have e : w = [] := by simpa using List.mem_of_mem_take hw
    simp [Joint,e]
  · intro small w hw
    have e := List.length_eq_zero_iff.mp hw.1
    rw [List.take_of_length_le (by simp; omega)]
    simp [e]

end SafeFind
