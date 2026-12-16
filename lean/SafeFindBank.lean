import SafeFindHistory
import Mathlib.Data.Nat.Choose.Basic

namespace SafeFind

/-- The public caller lists each unordered pair once, smaller name first. -/
def edges (n : ℕ) : List Edge :=
  (List.range n).flatMap fun j => (List.range j).map fun i => (i,j)

@[simp] theorem mem_edges (n : ℕ) (e : Edge) : e ∈ edges n ↔ Valid n e := by
  rcases e with ⟨i,j⟩
  simp [edges,Valid,and_comm]

theorem fresh_edges (n : ℕ) : (edges n).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun j _ => List.nodup_range.map
    (fun _ _ h => congrArg Prod.fst h),?_⟩
  apply List.Pairwise.imp _ List.nodup_range
  intro j k h
  intro e he hk
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
  obtain ⟨_,_,eq⟩ := List.mem_map.mp hk
  exact h (congrArg Prod.snd eq.symm)

theorem number_edges (n : ℕ) : (edges n).length = n.choose 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold edges at ih ⊢
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [Nat.choose_succ_succ n 1,Nat.add_comm]

abbrev Shelf := List (Pattern × List Word)
abbrev Bank := List (Edge × Shelf)
abbrev Batch := Ban × List Word

def inks : List Pattern := [(false,false),(false,true),(true,false),(true,true)]

@[simp] theorem mem_inks (p : Pattern) : p ∈ inks := by
  rcases p with ⟨u,v⟩
  cases u <;> cases v <;> decide

def shelf (n s : ℕ) (h : History) (e : Edge) : Shelf :=
  inks.map fun p => (p,words n s h [(e,p)])

def filled (l : Shelf) := l.all fun r => !r.2.isEmpty

def report (n s : ℕ) (h : History) : Bank :=
  ((edges n).map fun e => (e,shelf n s h e)).filter fun z => filled z.2

def columns (r : Bank) := r.map Prod.fst

def short (s : ℕ) (r : Bank) : List Batch :=
  r.flatMap fun z => (z.2.filter fun r => decide (r.2.length < s)).map
    fun a => ((z.1,a.1),a.2)

variable {n s : ℕ} {h : History} {e : Edge} {p : Pattern}

theorem Sample.found {P : Word → Prop} {l : List Word} (x : Sample s P l)
    (pos : 0<s) : l ≠ [] ↔ ∃ w, P w := by
  constructor
  · intro ne
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨w,x.sound w hw⟩
  · rintro ⟨w,hw⟩ empty
    have hit := x.covers (by simpa [empty] using pos) w hw
    simp [empty] at hit

theorem filled_iff (pos : 0<s) (ok : InRange n h) (he : Valid n e) :
    filled (shelf n s h e) = true ↔ Full n h e := by
  simp only [filled,shelf,List.all_eq_true,List.forall_mem_map,Bool.not_eq_true',
    Bool.eq_false_iff,ne_eq,List.isEmpty_iff,mem_inks,true_implies]
  exact ⟨fun pass => ⟨he,fun p => ((trial_sample ok he p s).found pos).mp (pass p)⟩,
    fun f p => ((trial_sample ok he p s).found pos).mpr (f.2 p)⟩

theorem report_iff {z : Edge × Shelf} (pos : 0<s) (ok : InRange n h) :
    z ∈ report n s h ↔ Full n h z.1 ∧ z.2 = shelf n s h z.1 := by
  constructor
  · intro hz
    obtain ⟨mem,hf⟩ := List.mem_filter.mp hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact ⟨(filled_iff pos ok ((mem_edges ..).mp he)).mp hf,rfl⟩
  · rcases z with ⟨e,a⟩
    rintro ⟨f,eq⟩
    change a = shelf n s h e at eq
    subst a
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨e,(mem_edges ..).mpr f.1,rfl⟩,
      (filled_iff pos ok f.1).mpr f⟩

theorem column_iff (pos : 0<s) (ok : InRange n h) (e : Edge) :
    e ∈ columns (report n s h) ↔ Full n h e := by
  constructor
  · intro hm
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
    exact ((report_iff pos ok).mp hz).1
  · intro f
    exact List.mem_map.mpr ⟨(e,shelf n s h e),(report_iff pos ok).mpr ⟨f,rfl⟩,rfl⟩

theorem columns_fresh (n s : ℕ) (h : History) :
    (columns (report n s h)).Nodup := by
  have allEdges :
      (((edges n).map fun e => (e,shelf n s h e)).map Prod.fst).Nodup := by
    simpa [Function.comp_def] using fresh_edges n
  exact allEdges.sublist ((List.filter_sublist ..).map _)

theorem shelf_iff (n s : ℕ) (h : History) (e : Edge) (a : Pattern × List Word) :
    a ∈ shelf n s h e ↔ a.2 = words n s h [(e,a.1)] := by
  constructor
  · intro ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl
  · intro ha
    exact List.mem_map.mpr ⟨a.1,mem_inks _,Prod.ext rfl ha.symm⟩

theorem short_iff (s : ℕ) (r : Bank) (b : Batch) :
    b ∈ short s r ↔ ∃ z ∈ r, z.1 = b.1.1 ∧ (b.1.2,b.2) ∈ z.2 ∧ b.2.length < s := by
  constructor
  · intro hb
    obtain ⟨z,hz,mem⟩ := List.mem_flatMap.mp hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ha,sz⟩ := List.mem_filter.mp ha
    exact ⟨z,hz,rfl,ha,of_decide_eq_true sz⟩
  · rintro ⟨z,hz,eq,hm,hb⟩
    refine List.mem_flatMap.mpr ⟨z,hz,List.mem_map.mpr ⟨(b.1.2,b.2),
      List.mem_filter.mpr ⟨hm,decide_eq_true hb⟩,?_⟩⟩
    simp [eq]

end SafeFind
