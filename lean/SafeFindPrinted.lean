import SafeFindAliases

namespace SafeFind.Strip

def checkpoint (a i : ℕ) : Clause := [up (2*i),up (2*i+1),tell a (offset a i)]
def sectionAt (a i : ℕ) := (windowAt a i).flatMap gateRows ++ [checkpoint a i]

def printed (a l : ℕ) (p : Source) : Formula :=
  entries a p ++ (heads a).flatMap gateRows ++
    (List.range (sites a)).flatMap (sectionAt a) ++ aliases a l

def netSource (a l : ℕ) (p : Source) : Source := (names a,printed a l p)

variable {a i l : ℕ} {w : Word} {p : Source}

theorem print_exact (a l : ℕ) (p : Source) (w : Word) :
    Holds w (printed a l p) ↔
    Holds w (entries a p) ∧ Tracks w (circuit a) ∧
    (∀ i, i<sites a → Padding.Hit w (checkpoint a i)) ∧ tied w a l := by
  have layer : Holds w ((List.range (sites a)).flatMap (sectionAt a)) ↔
      Tracks w (tails a) ∧ (∀ i, i<sites a → Padding.Hit w (checkpoint a i)) := by
    simp only [tails,Holds,sectionAt,List.forall_mem_flatMap,List.mem_range,List.forall_mem_append,
      List.forall_mem_cons,List.not_mem_nil, IsEmpty.forall_iff,implies_true,and_true,
      Tracks,←gate_law,Holds,forall_and]
  simp only [printed,holds_append,gate_all,layer,aliases_exact,circuit,Tracks,List.forall_mem_append,
    and_assoc]

theorem print_sizes (shape : Padding.Shape p) (dim : p.1=sites a) (ha : 0<a) :
    Short (printed a l p) ∧ Well (netSource a l p) := by
  obtain ⟨s,b⟩ := entry_sizes shape dim
  obtain ⟨s',b'⟩ := alias_sizes a l
  obtain ⟨sg,bg⟩ := all_sizes (wired_circuit ha)
  rw [circuit_size ha,circuit,List.flatMap_append,sized_append] at bg
  rw [circuit,List.flatMap_append,short_append] at sg
  have block (i : ℕ) (hi : i<sites a) : Short (sectionAt a i) ∧ Sized (names a) (sectionAt a i) := by
    have inc : ∀ u ∈ (windowAt a i).flatMap gateRows, u ∈ (tails a).flatMap gateRows := by
      intro u hu
      obtain ⟨g,hg,mem⟩ := List.mem_flatMap.mp hu
      exact List.mem_flatMap.mpr ⟨g,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hg⟩,mem⟩
    rw [sectionAt,short_append,sized_append]
    refine ⟨⟨fun u hu => sg.2 _ (inc u hu),?_⟩,fun u hu => bg.2 _ (inc u hu),?_⟩
    · simp [Short,checkpoint]
    · have := constant_bound a
      have := name_limit a
      simp only [Sized,checkpoint,up,List.forall_mem_cons,List.not_mem_nil,
        IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨by omega,by omega,answer_lt hi⟩
  change Short _ ∧ Sized (names a) (printed a l p)
  simp only [printed,short_append,sized_append]
  refine ⟨⟨⟨⟨s,sg.1⟩,?_⟩,s'⟩,⟨⟨b,bg.1⟩,?_⟩,b'⟩
  · simp only [Short,List.forall_mem_flatMap,List.mem_range]
    exact fun _ h => (block _ h).1
  · simp only [Sized,List.forall_mem_flatMap,List.mem_range]
    exact fun _ h => (block _ h).2

/-- The same criterion works with arbitrary noncanonical digits. -/
theorem whole_law (ha : 0<a) :
    Holds w (printed a l p) ↔ Holds w (entries a p) ∧ Tracks w (circuit a) ∧
      tied w a l ∧ ∀ i, i<sites a → off w i = true ∨
        settle a (labels w a) (paid w a) i = true := by
  rw [print_exact]
  apply and_congr_right
  intro ent
  apply and_congr_right
  intro t
  rw [and_comm]
  apply and_congr_right
  intro pin
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have one := ((entries_exact ..).mp ent).2.2
  simp only [checkpoint,hit_cons,hit_nil,or_false,up_read,pin.1 _ hi,
    Bool.false_eq_true,false_or,off,inspect_every ha hi one t]

theorem recover_true (shape : Padding.Shape p) (dim : p.1=sites a)
    (ha : 0<a) (hl : 0<l) (hit : Holds w (printed a l p)) (req : clear w l) :
    Good p (target a w) ∧ (∀ i, i<sites a → bit w (startT a i+1) = false) := by
  obtain ⟨e,_,t,h⟩ := (whole_law ha).mp hit
  have free : ∀ i, i<sites a → paid w a i = false :=
    fun _ hi => all_unpaid ha (labels_small w a) (fun _ hj =>
      (h _ hj).resolve_left (by rw [all_clear hl t req hj]; decide)) hi
  exact ⟨target_good shape dim e free,fun i hi =>
    (((entries_exact ..).mp e).2.1 _ hi).resolve_left (by rw [free i hi]; decide)⟩

theorem via2 {X Y A1 A2 : Type} [Wire X] [Wire Y]
    [Wire A1] [Wire A2] (g : A1 → A2 → Y)
    (m : Prog (fun p : A1 × A2 => g p.1 p.2))
    {x1 : X → A1} {x2 : X → A2}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => g (x1 a) (x2 a)) :=
  Prog.seq m (Prog.pair hx1 hx2)

theorem via3 {X Y A1 A2 A3 : Type} [Wire X] [Wire Y]
    [Wire A1] [Wire A2] [Wire A3] (g : A1 → A2 → A3 → Y)
    (m : Prog (fun p : A1 × A2 × A3 => g p.1 p.2.1 p.2.2))
    {x1 : X → A1} {x2 : X → A2} {x3 : X → A3}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => g (x1 a) (x2 a) (x3 a)) :=
  Prog.seq m (Prog.pair hx1 (Prog.pair hx2 hx3))

theorem checkpoint.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => checkpoint (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ => checkpoint p.1 p.2) := by
    unfold checkpoint
    find_prog
  exact via2 checkpoint localCode hx1 hx2

theorem sectionAt.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => sectionAt (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ => sectionAt p.1 p.2) := by
    unfold sectionAt
    find_prog
  exact via2 sectionAt localCode hx1 hx2

theorem printed.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => printed (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source => printed p.1 p.2.1 p.2.2) := by
    unfold printed
    find_prog
  exact via3 printed localCode hx1 hx2 hx3

theorem netSource.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => netSource (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source => netSource p.1 p.2.1 p.2.2) := by
    unfold netSource
    find_prog
  exact via3 netSource localCode hx1 hx2 hx3

#print axioms recover_true
end SafeFind.Strip
