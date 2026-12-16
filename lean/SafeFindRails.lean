import SafeFindAdmission
import ProgrammedMatchingStrip

/-! The primary rails occur first, then all complementary rails.
Preserve empty rows and allow repeated literals. -/
namespace SafeFind.Strip

abbrev Row := Bool × List ℕ
abbrev Matrix := List Row

def rail (n : ℕ) (v : Literal) := if v.2 then v.1 else n+v.1
def sourceRow (n : ℕ) (c : Clause) : Row := (true,c.map (rail n))
def dual (n i : ℕ) (s : Bool) : Row := (s,[i,n+i])
def frame (n : ℕ) (p : Formula) :=
  p.map (sourceRow n) ++ (List.range n).map (fun i => dual n i true) ++
    (List.range n).map (fun i => dual n i false)

def rails (w : Word) := w ++ w.map Bool.not
def OnRow (v : Word) (r : Row) := ∃ i ∈ r.2, bit v i = r.1
def Covers (n : ℕ) (rs : Matrix) (v : Word) :=
  v.length = 2*n ∧ ∀ r∈rs, OnRow v r
def Narrow (b : ℕ) (rs : Matrix) := ∀ r∈rs, ∀ i ∈ r.2, i < b

variable {n i : ℕ} {p : Formula} {v w : Word}

theorem frame_width (bound : Sized n p) : Narrow (2*n) (frame n p) := by
  have d (s : Bool) (j : ℕ) (hj : j<n) : ∀ i∈(dual n j s).2, i<2*n := by
    simp only [dual,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
      implies_true,and_true]
    omega
  simp only [Narrow,frame,List.forall_mem_append,List.forall_mem_map,List.mem_range]
  refine ⟨⟨?_,d true⟩,d false⟩
  intro l hl i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  have e := bound _ hl _ hx
  unfold rail
  split <;> omega

theorem frame_length (n : ℕ) (p : Formula) : (frame n p).length = p.length+n+n := by
  simp [frame,Nat.add_assoc]

theorem first_pos (h : i<w.length) : bit (rails w) i = bit w i := before h

theorem dual_read (h : i<w.length) : bit (rails w) (w.length+i) = !bit w i := by
  rw [bit,bit,rails,List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

theorem rails_len (w : Word) : (rails w).length = 2*w.length := by simp [rails,Nat.two_mul]

theorem signed_rail (w : Word) (v : Literal) (h : v.1 < w.length) :
    bit (rails w) (rail w.length v) = read w v := by
  unfold rail read
  cases v.2 <;> simp [first_pos h,dual_read h]

theorem dual_on (s : Bool) (hi : i<w.length) : OnRow (rails w) (dual w.length i s) := by
  simp only [OnRow,dual,List.mem_cons,List.not_mem_nil,or_false]
  cases e : bit w i <;> cases s
  · exact ⟨i,Or.inl rfl,(first_pos hi).trans e⟩
  · exact ⟨_,Or.inr rfl,by rw [dual_read hi,e]; rfl⟩
  · exact ⟨_,Or.inr rfl,by rw [dual_read hi,e]; rfl⟩
  · exact ⟨i,Or.inl rfl,(first_pos hi).trans e⟩

theorem on_source (b : Sized w.length p) :
    (∀ r∈p.map (sourceRow w.length), OnRow (rails w) r) ↔ Holds w p := by
  rw [List.forall_mem_map]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro h
  rw [hit_iff]
  constructor
  · rintro ⟨_,m,y⟩
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
    exact ⟨x,u, (signed_rail w _ (b _ h _ u)).symm.trans y⟩
  · rintro ⟨x,u,y⟩
    exact ⟨_,List.mem_map.mpr ⟨_,u,rfl⟩, (signed_rail w _ (b _ h _ u)).trans y⟩

theorem along_frame (h : w.length=n) (b : Sized n p) :
    Covers n (frame n p) (rails w) ↔ Holds w p := by
  subst n
  rw [Covers,frame,List.forall_mem_append,List.forall_mem_append,on_source b]
  exact ⟨fun t => t.2.1.1,fun hit =>
    ⟨rails_len _,⟨hit,List.forall_mem_map.mpr fun _ hi => dual_on _ (List.mem_range.mp hi)⟩,
      List.forall_mem_map.mpr fun _ hi => dual_on _ (List.mem_range.mp hi)⟩⟩

theorem forced_complement (ok : Covers n (frame n p) v) (hi : i<n) :
    bit v (n+i) = !bit v i := by
  have both (s : Bool) : bit v i = s ∨ bit v (n+i) = s := by
    have h : dual n i s ∈ frame n p := by
      unfold frame
      cases s
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩)
      · exact List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩))
    simpa only [OnRow,dual,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
      exists_or,exists_eq_left] using ok.2 _ h
  have f := both false
  have t := both true
  cases e : bit v i <;> simp [e] at f t ⊢ <;> assumption

theorem rail.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Literal}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => rail (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × Literal => rail p.1 p.2) := by
    unfold rail
    find_prog
  exact via2 rail localCode hx1 hx2

theorem sourceRow.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Clause}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => sourceRow (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × Clause => sourceRow p.1 p.2) := by
    unfold sourceRow
    find_prog
  exact via2 sourceRow localCode hx1 hx2

theorem dual.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Bool}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => dual (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Bool => dual p.1 p.2.1 p.2.2) := by
    unfold dual
    find_prog
  exact via3 dual localCode hx1 hx2 hx3

theorem frame.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Formula}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => frame (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : ℕ × Formula => frame p.1 p.2) := by
    unfold frame
    find_prog
  exact via2 frame localCode hx1 hx2

theorem rails.program {X : Type} [Wire X]
    {x1 : X → Word}
    (hx1 : Prog x1) :
    Prog (fun a => rails (x1 a)) := by
  refine Prog.seq (g:=fun p : Word => rails p) ?_ hx1
  unfold rails
  find_prog

end SafeFind.Strip
