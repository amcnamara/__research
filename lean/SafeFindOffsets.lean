import SafeFindSpool

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def back (n k i : ℕ) := if i<k then (n-k)+i else i-k
theorem back_lt {n k i : ℕ} (le : k≤n) (h : i<n) : back n k i<n := by
  unfold back
  split <;> omega

variable {T : Type} [Inhabited T] {l r : List T} {i k n : ℕ}
def entry (l : List T) (i : ℕ) := l.getD i default

theorem at_entry (lt : i<l.length) : entry l i=l[i] := by
  simp [entry,List.getD_eq_getElem?_getD,lt]

theorem entry_eq {t : T} (h : l[i]?=some t) : entry l i=t := by
  simp [entry,List.getD_eq_getElem?_getD,h]

theorem entry_map {U : Type} [Inhabited U] (f : T → U) (lt : i<l.length) :
    entry (l.map f) i = f (entry l i) := by
  rw [at_entry (by simpa using lt),at_entry lt,List.getElem_map]

theorem tab_entry (f : ℕ → T) (lt : i<n) : entry ((List.range n).map f) i=f i := by
  rw [entry_map _ (by simpa using lt),at_entry (by simpa using lt),List.getElem_range]

theorem ext {l r : List T} (sz : l.length=r.length)
    (eq : ∀ i, i<l.length → entry l i=entry r i) : l=r := by
  refine List.ext_getElem sz ?_
  intro i hl hr
  rw [←at_entry hl,←at_entry hr,eq i hl]

theorem part_left (r : List T) (lt : i<l.length) : entry (l++r) i=entry l i := by
  simp [entry,List.getD_eq_getElem?_getD,List.getElem?_append_left lt]

theorem part_right (r : List T) (le : l.length≤i) : entry (l++r) i=entry r (i-l.length) := by
  simp [entry,List.getD_eq_getElem?_getD,List.getElem?_append_right le]

theorem entry_drop (l : List T) (k i : ℕ) : entry (l.drop k) i=entry l (k+i) := by
  simp [entry,List.getD_eq_getElem?_getD]

theorem turn_out {u : List T} (sm : k≤n) (lu : u.length=k) (pl : l.length=n)
    (eq : l++u=u++r) (lt : i<n) : entry l i=entry r (back n k i) := by
  have q : entry l i=entry (u++r) i := (part_left _ (pl ▸ lt)).symm.trans (by rw [eq])
  rw [q,back]
  split
  · rename_i h
    rw [part_left _ (by omega : i < u.length)]
    have take : entry (l++u) (n+i)=entry (u++r) (n+i) := by rw [eq]
    rw [part_right _ (by omega : l.length≤n+i),
        part_right _ (by omega : u.length≤n+i),pl,lu,
        show n+i-n=i by omega,show n+i-k=n-k+i by omega] at take
    exact take
  · rw [part_right _ (by omega : u.length≤i),lu]

theorem turn_in (le : k≤n) (hl : l.length=n) (hr : r.length=n)
    (h : ∀ i, i<n → entry l i=entry r (back n k i)) :
    ∃ u, u.length=k ∧ l++u=u++r := by
  let u := r.drop (n-k)
  have len : u.length=k := by simp [u,hr]; omega
  refine ⟨u,len,ext (by simp [hl,hr,len,Nat.add_comm]) ?_⟩
  intro i _
  by_cases top : i<n
  · rw [part_left _ (show i<l.length by omega),h i top,back]
    split
    · rw [part_left _ (by omega : i<u.length)]
      exact (entry_drop ..).symm
    · rw [part_right _ (by omega : u.length≤i),len]
  · rw [part_right _ (show l.length≤i by omega),part_right _ (show u.length≤i by omega),
      hl,len,entry_drop,show (n-k)+(i-n)=i-k by omega]

#print axioms turn_in
end SafeFind.Raw
