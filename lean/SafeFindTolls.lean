import SafeFindCircuit

namespace SafeFind.Strip

def target (a : ℕ) (w : Word) :=
  (List.range (sites a)).map (fun i => bit w (startT a i))

def clauseAt (p : Source) (i : ℕ) : Clause := p.2.getD i [down 0,up 0]
def rename (a : ℕ) (x : Literal) : Literal := (startT a x.1,x.2)

def toll (a : ℕ) (p : Source) (i : ℕ) : Clause :=
  up (pay a i) :: (clauseAt p i).map (rename a)
def binary (a i : ℕ) : Clause := [up (pay a i),down (startT a i+1)]

def entries (a : ℕ) (p : Source) : Formula :=
  (List.range (sites a)).map (toll a p) ++ (List.range (sites a)).map (binary a) ++
    [[up (constant a)]]

variable {a i : ℕ} {w : Word} {p : Source} {c : Clause}

theorem target_read (hi : i<sites a) (w : Word) :
    bit (target a w) i = bit w (startT a i) := get_range_map hi _ _

theorem target_length (a : ℕ) (w : Word) : (target a w).length = sites a :=
  by simp [target]

theorem target_digit (hi : i<sites a) :
    startT a i+1 < 4*sites a := by unfold startT; omega

theorem target_bound (hi : i<sites a) : startT a i+1 < names a := by
  have := target_digit hi
  have := constant_bound a
  have := name_limit a
  omega

theorem source_info (shape : Padding.Shape p) (dim : p.1=sites a) (i : ℕ) :
    (clauseAt p i).length ≤ 3 ∧ Below (sites a) (clauseAt p i) := by
  by_cases h : i<p.2.length
  · have m : clauseAt p i ∈ p.2 := Padding.getD_mem h _
    exact ⟨shape.2.2.1 _ m, dim ▸ show Below p.1 (clauseAt p i) from shape.2.2.2 _ m⟩
  · rw [clauseAt,defaulted (Nat.le_of_not_lt h)]
    have b := square_layout shape
    have z := b.positive
    have := b.fits
    simp only [List.length_cons,List.length_nil,Below,List.forall_mem_cons,down,up,
      List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    omega

theorem entry_sizes (shape : Padding.Shape p) (dim : p.1=sites a) :
    Short (entries a p) ∧ Sized (names a) (entries a p) := by
  have const := name_limit a
  have one (i : ℕ) (hi : i < sites a) :
      (toll a p i).length ≤ 4 ∧ Below (names a) (toll a p i) := by
    obtain ⟨width,bound⟩ := source_info shape dim i
    refine ⟨by simp only [toll,List.length_cons,List.length_map]; omega,?_⟩
    rw [Below,toll,List.forall_mem_cons,List.forall_mem_map]
    exact ⟨(pay_lt hi).trans const, fun x hx => Nat.lt_of_succ_lt (target_bound (bound x hx))⟩
  simp only [entries,Short,Sized,List.forall_mem_append,List.forall_mem_map,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,List.mem_range]
  refine ⟨⟨⟨fun i h => (one i h).1, fun _ _ => show 2≤4 by decide⟩,show 1≤4 by decide⟩,
    ⟨fun i h => (one i h).2,?_⟩,const⟩
  intro i hi
  simp only [binary,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨(pay_lt hi).trans const,target_bound hi⟩

theorem entries_exact (a : ℕ) (w : Word) (p : Source) :
    Holds w (entries a p) ↔
    (∀ i, i<sites a → paid w a i = true ∨ Padding.Hit w ((clauseAt p i).map (rename a))) ∧
    (∀ i, i<sites a → paid w a i = true ∨ bit w (startT a i+1) = false) ∧
    bit w (constant a) = true := by
  simp only [entries,Holds,List.forall_mem_append,List.forall_mem_map,List.mem_range,
    List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,
    toll,binary,hit_cons,hit_nil,or_false,up_read,down_read, Bool.not_eq_true',paid,and_assoc]

theorem hit_target (b : Below (sites a) c) :
    Padding.Hit w (c.map (rename a)) ↔ Padding.Hit (target a w) c := by
  constructor
  · rintro ⟨_,m,h⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact ⟨x,hx,by rw [target_read (b _ hx)]; exact h⟩
  · rintro ⟨x,hx,h⟩
    rw [target_read (b _ hx)] at h
    exact ⟨_,List.mem_map.mpr ⟨_,hx,rfl⟩,h⟩

theorem target_good (shape : Padding.Shape p) (dim : p.1=sites a)
    (obey : Holds w (entries a p)) (free : ∀ i, i<sites a → paid w a i = false) :
    Good p (target a w) := by
  refine ⟨(target_length a w).trans dim.symm,shape.2.2.2,?_⟩
  intro l mem
  obtain ⟨j,hj,e⟩ := Padding.at_mem [down 0,up 0] mem
  have h := hj.trans_le (shape.2.1.trans dim.le)
  have paidOr := ((entries_exact ..).mp obey).1 j h
  rw [free _ h,Bool.false_eq_true,false_or] at paidOr
  rw [←e]
  exact (hit_target (source_info shape dim j).2).mp paidOr

theorem all_answer (shape : Padding.Shape p) (dim : p.1=sites a)
    (yes : Good p (target a w)) (i : ℕ) :
    Padding.Hit w ((clauseAt p i).map (rename a)) := by
  apply (hit_target (source_info shape dim i).2).mpr
  by_cases h : i<p.2.length
  · exact yes.2.2 _ (Padding.getD_mem h _)
  · rw [clauseAt,defaulted (Nat.le_of_not_lt h),hit_cons,hit_single,up_read,
      down_read,Bool.not_eq_true']
    cases bit (target a w) 0 <;> simp

theorem target.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Word}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => target (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Word => target p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold target
  find_prog

theorem clauseAt.program {X : Type} [Wire X]
    {x1 : X → Source} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => clauseAt (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : Source × ℕ => clauseAt p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold clauseAt
  find_prog

theorem rename.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => rename (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Literal => rename p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold rename
  find_prog

theorem toll.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Source} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => toll (x1 a) (x2 a) (x3 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Source × ℕ => toll p.1 p.2.1 p.2.2) ?_ (Prog.pair hx1 (Prog.pair hx2 hx3))
  unfold toll
  find_prog

theorem binary.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => binary (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × ℕ => binary p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold binary
  find_prog

theorem entries.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => entries (x1 a) (x2 a)) := by
  refine Prog.seq (g:=fun p : ℕ × Source => entries p.1 p.2) ?_ (Prog.pair hx1 hx2)
  unfold entries
  find_prog

end SafeFind.Strip
