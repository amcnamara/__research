import SafeFindExhaust

namespace SafeFind.Longest
open Trials Trace

def uniform (n : ℕ) (b : Bool) : Source := (n,(List.range n).map fun i => [(i,b)])
def fill (n : ℕ) (b : Bool) : Word := List.replicate n b

variable {n : ℕ} {v : Bool} {w : Word} {p : Source}

theorem square_shape (t : ℕ) (b : Bool) (ht : 0<t) :
    Padding.Shape (uniform (Padding.total t) b) := by
  refine ⟨⟨_,ht,rfl⟩,by simp [uniform],?_,?_⟩
  · simp [uniform]
  intro l hl u hu
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
  rw [List.mem_singleton.mp hu]
  exact List.mem_range.mp hi

theorem uniform_iff : Good (uniform n v) w ↔ w=fill n v := by
  constructor
  · rintro ⟨len,_,g⟩
    change w.length=n at len
    apply List.ext_getElem (by simp [fill,len])
    intro i small _
    obtain ⟨x,hx,e⟩ := g _ (List.mem_map.mpr ⟨i,List.mem_range.mpr (len ▸ small),rfl⟩)
    rw [List.mem_singleton.mp hx] at e
    simpa [fill,bit,List.getD_eq_getElem?_getD,small] using e
  · rintro rfl
    refine ⟨by simp [fill,uniform],?_,?_⟩
    · intro l hl u hu
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
      rw [List.mem_singleton.mp hu]
      exact List.mem_range.mp hi
    intro l hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    exact ⟨_,List.mem_singleton_self _,by simp [bit,fill,List.getD_eq_getElem?_getD,List.mem_range.mp hi]⟩

theorem through :
    solve S D first p≠[] ↔ Live p (run S D first p (p.1.choose 2)).2.1 := by
  have e := at_index (p:=p) (S:=S) Nat.zero_lt_one D first (p.1.choose 2)
  rw [Current,(carried (p:=p) le_rfl).1,if_pos rfl] at e
  rw [exact_path Nat.zero_lt_one,e]
  exact ⟨fun h => ⟨h.1,fun i _ => h.2 i⟩,fun h =>
    ⟨h.1,fun i a b c req => h.2 i (req.shape Nat.zero_lt_one).1 a b c req⟩⟩

theorem fails_first (big : 2≤n) :
    solve S D first (uniform n true)=[] := by
  let p := uniform n true
  have k : 0<p.1.choose 2 := Nat.choose_pos big
  have one := invariant (p:=p) (S:=S) Nat.zero_lt_one D first 1
  have e := carried (p:=p) (show 1≤p.1.choose 2 from k)
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp
    (show 0<(run S D first p 1).2.1.length by rw [one.current e.1]; decide))
  have valid := one.legal.1 _ ha
  have hi : a.1.2<n := valid.2
  have lo := valid.1.trans hi
  by_contra bad
  obtain ⟨yes,used⟩ := (exact_path (p:=p) (S:=S) Nat.zero_lt_one D first).mp bad
  have now := (at_index (p:=p) (S:=S) Nat.zero_lt_one D first 1).mpr
    ⟨yes,fun i _ => used i⟩
  rw [Current,e.1,if_pos rfl] at now
  obtain ⟨w,hw,hg⟩ := now
  obtain rfl := uniform_iff.mp hg
  apply hw.2 _ ha
  rw [e.2 a ha]
  simp [observe,bit,fill,List.getD_eq_getElem?_getD,lo,hi]

theorem all_paid (n : ℕ) :
    solve S D first (uniform n false)=[fill n false] := by
  let p := uniform n false
  have live : solve S D first p≠[] := by
    refine through.mpr ⟨fill n false,⟨by simp [fill,p,uniform],?_⟩,uniform_iff.mpr rfl⟩
    intro a ha
    rw [(carried (p:=p) le_rfl).2 a ha]
    simp [observe,bit,fill,List.getD_eq_getElem?_getD,List.getElem?_replicate]
    split <;> simp
  obtain ⟨x,rfl',g⟩ := Trace.singleton (verified Nat.zero_lt_one D first) live
  rw [uniform_iff.mp g] at rfl'
  exact rfl'

theorem same_path {p q : Source} (same : p.1=q.1) (i : ℕ) (le : i≤p.1.choose 2) :
    run S D first p i=run S D first q i := by
  induction i with
  | zero => rfl
  | succ j ih =>
    obtain ⟨live,previous⟩ := carried (p:=p) (show j≤p.1.choose 2 by omega)
    have valid := invariant (p:=p) (S:=S) Nat.zero_lt_one D first j
    have size : (run S D first p j).2.1.length < p.1.choose 2 := by
      rw [valid.current live]; exact le
    obtain ⟨⟨e,b⟩,r,eq⟩ := List.exists_cons_of_ne_nil (nonempty previous valid.legal size)
    have firstP := lead (p:=p) valid.legal eq
    have firstQ := lead (p:=q) (h:=(run S D first p j).2.1) (e:=e) (b:=b) (r:=r)
      (same ▸ valid.legal) (same ▸ eq)
    rw [run_succ,run_succ,←ih (by omega),step,step]
    dsimp only
    rw [if_pos live,if_pos live,firstP.2,firstQ.2]

#print axioms same_path
#print axioms fails_first
#print axioms all_paid
end SafeFind.Longest
