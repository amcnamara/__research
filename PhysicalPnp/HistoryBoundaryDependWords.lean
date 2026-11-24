import PhysicalPnp.Machine
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-! Enumerate the possible views of a variable-length certificate on an
explicit set of relevant data positions. A missing position stays blank.
Only the position after the last present relevant bit can be an end mark. -/
namespace PhysicalPnp.HistoryBoundaryDepend

def masks : List ℕ → List (Finset ℕ)
  | [] => [∅]
  | j::js =>
    let tail := masks js
    tail ++ tail.map (insert j)

theorem mask_count (js : List ℕ) : (masks js).length=2^js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => simp [masks,ih,pow_succ,Nat.mul_two]

theorem projected_mem (js : List ℕ) (bit : ℕ → Bool) :
    (js.filter bit).toFinset∈masks js := by
  induction js with
  | nil => simp [masks]
  | cons j js ih =>
    cases h : bit j
    · rw [masks,List.mem_append]
      exact Or.inl (by simpa only [List.filter_cons,h,Bool.false_eq_true,if_false] using ih)
    · rw [masks,List.mem_append]
      exact Or.inr (by simpa [h] using List.mem_map_of_mem (f:=insert j) ih)

def lengths (active : Finset ℕ) : List ℕ := 0 :: (active.sort (·≤·)).map (·+1)

theorem mem_lengths (active : Finset ℕ) (m : ℕ) : m∈lengths active ↔ m=0 ∨ ∃ j∈active,j+1=m := by
  simp [lengths]

theorem canonical_length (active : Finset ℕ) (n : ℕ) :
    ∃ m ∈ lengths active, m≤n ∧ ∀ j∈active, j<m ↔ j<n := by
  let present := active.filter (·<n)
  by_cases nonempty : present.Nonempty
  · obtain ⟨a,ha,maximal⟩ := present.exists_max_image id nonempty
    obtain ⟨has,small⟩ := Finset.mem_filter.mp ha
    refine ⟨a+1,(mem_lengths active _).mpr (Or.inr ⟨a,has,rfl⟩),small,fun j hj => ?_⟩
    exact ⟨fun h => h.trans_le small,fun h => Nat.lt_succ_of_le (maximal j (Finset.mem_filter.mpr ⟨hj,h⟩))⟩
  · refine ⟨0,List.mem_cons_self,Nat.zero_le _,fun j hj => ?_⟩
    exact ⟨fun h => (Nat.not_lt_zero _ h).elim,fun h => (nonempty ⟨j,Finset.mem_filter.mpr ⟨hj,h⟩⟩).elim⟩

def fill (m : ℕ) (positive : Finset ℕ) : Word := List.ofFn (fun j : Fin m => decide (j.val∈positive))

@[simp] theorem fill_length (m : ℕ) (positive : Finset ℕ) : (fill m positive).length=m := by simp [fill]

def bitsAt (active : Finset ℕ) (m : ℕ) := (active.sort (·≤·)).filter (·<m)

def group (active : Finset ℕ) (m : ℕ) := (masks (bitsAt active m)).map (fill m)

def trials (active : Finset ℕ) : List Word := (lengths active).flatMap (group active)

theorem mem_group_length (active : Finset ℕ) (m : ℕ) (z : Word) (hz : z∈group active m) : z.length=m := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hz
  exact fill_length _ _

theorem fixed_representative (active : Finset ℕ) (z : Word) :
    ∃ v ∈ group active z.length, ∀ j∈active, v[j]?=z[j]? := by
  let bit (j : ℕ) := z[j]?.getD false
  let positive := ((bitsAt active z.length).filter bit).toFinset
  refine ⟨fill z.length positive,List.mem_map.mpr ⟨positive,projected_mem _ bit,rfl⟩,?_⟩
  intro j hj
  by_cases present : j<z.length
  · have on : j∈positive ↔ z[j]=true := by
      simp [positive,bitsAt,bit,hj,present,List.getElem?_eq_getElem present]
    simp [fill,List.getElem?_ofFn,present,List.getElem?_eq_getElem present,on]
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt present),
      List.getElem?_eq_none (Nat.le_of_not_gt present)]

theorem trial_bound {active : Finset ℕ} {w : ℕ} (bound : ∀ j∈active,j<w) {z : Word}
    (member : z∈trials active) : z.length≤w := by
  obtain ⟨m,hm,hz⟩ := List.mem_flatMap.mp member
  rw [mem_group_length active m z hz]
  rcases (mem_lengths active m).mp hm with rfl | ⟨j,hj,rfl⟩
  · exact Nat.zero_le _
  · exact bound j hj

/-- Every original word has a trial with the same present, absent and bit
values on all selected slots. Its length never exceeds the original length. -/
theorem representative (active : Finset ℕ) (z : Word) :
    ∃ v ∈ trials active, v.length≤z.length ∧ ∀ j∈active, v[j]?=z[j]? := by
  obtain ⟨m,hm,short,live⟩ := canonical_length active z.length
  let bit (j : ℕ) := z[j]?.getD false
  let positive := ((bitsAt active m).filter bit).toFinset
  refine ⟨fill m positive,List.mem_flatMap.mpr ⟨m,hm,
    List.mem_map.mpr ⟨positive,projected_mem _ bit,rfl⟩⟩,by simpa using short,?_⟩
  intro j hj
  by_cases present : j<m
  · have orig := (live j hj).mp present
    have on : j∈positive ↔ z[j]=true := by
      simp [positive,bitsAt,bit,hj,present,List.getElem?_eq_getElem orig]
    simp [fill,List.getElem?_ofFn,present,List.getElem?_eq_getElem orig,on]
  · have missing := mt (live j hj).mpr present
    rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt present),
      List.getElem?_eq_none (Nat.le_of_not_gt missing)]

theorem group_count (active : Finset ℕ) (m : ℕ) : (group active m).length = 2^(bitsAt active m).length := by
  simp [group,mask_count]

theorem trial_bound_count (active : Finset ℕ) : (trials active).length≤(active.card+1)*2^active.card := by
  have single (m : ℕ) : (group active m).length≤2^active.card := by
    rw [group_count]
    apply Nat.pow_le_pow_right (by decide)
    simpa [bitsAt] using (List.length_filter_le (fun j : ℕ => decide (j<m)) (active.sort (·≤·)))
  have bound (ms : List ℕ) : (ms.flatMap (group active)).length≤ms.length*2^active.card := by
    induction ms with
    | nil => simp
    | cons m ms ih =>
      simpa only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm] using
        Nat.add_le_add (single m) ih
  simpa [trials,lengths] using bound (lengths active)

@[simp] theorem empty_trials : trials ∅=[[]] := by simp [trials,lengths,group,bitsAt,masks,fill]

/-- A successful search stops immediately. The second projection counts
the candidate trajectories actually requested. -/
def scan (test : Word → Bool) : List Word → Option Word × ℕ
  | [] => (none,0)
  | z::zs =>
    if test z then (some z,1) else
      let rest := scan test zs
      (rest.1,rest.2+1)

theorem scan_find (test : Word → Bool) (zs : List Word) : (scan test zs).1=zs.find? test := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases h : test z <;> simp [scan,List.find?,h,ih]

theorem scan_le (test : Word → Bool) (zs : List Word) : (scan test zs).2≤zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih => cases h : test z <;> simp [scan,h,ih]

theorem scan_no (test : Word → Bool) (zs : List Word) (no : ∀ z∈zs, test z=false) :
    scan test zs=(none,zs.length) := by
  induction zs with
  | nil => rfl
  | cons z zs ih => simp [scan,no z List.mem_cons_self,ih (fun q h => no q (List.mem_cons_of_mem _ h))]

end PhysicalPnp.HistoryBoundaryDepend
