import SafeFindRowWires

/-! A raw assignment to upper edges may use all three trits at free
positions. Recover the five free lists before applying any Boolean law. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

theorem spread {T : Type} [Inhabited T] {I : ℕ → Lineup} {read : ℕ → T → Levels}
    (test : ∀ i v, Palette (I i) v → ∃ x, v=read i x) {q : Levels} {b : ℕ}
    (ok : Palette ((List.range b).flatMap I) q) :
    ∃ arr : ℕ → T, q=(List.range b).flatMap (fun i => read i (arr i)) := by
  induction b generalizing q with
  | zero => cases ok; exact ⟨fun _ => default,rfl⟩
  | succ b ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton] at ok
    obtain ⟨v,w,rfl,h,j⟩ := Palette.split ok
    obtain ⟨u,rfl⟩ := ih h
    obtain ⟨x,rfl⟩ := test b w j
    let f := fun i => if i=b then x else u i
    refine ⟨f,?_⟩
    have eq : (List.range b).flatMap (fun i => read i (u i)) =
        (List.range b).flatMap (fun i => read i (f i)) := by
      apply List.flatMap_congr
      intro i hi
      simp [f,(List.mem_range.mp hi).ne]
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,eq]
    simp [f]

variable {k b : ℕ} {r : Row} {f : Bool} {p q : Levels}
theorem pickCross (h : Palette (planA k b r f) p) (j : Palette (planB k b r) q) :
    ∃ x, p=lineA k b r x ∧ q=lineB k b x := by
  obtain ⟨u,t,rfl,a,d⟩ := Palette.split h
  obtain ⟨u,v,rfl,head,one⟩ := Palette.split a
  obtain ⟨u',t',rfl,a',d'⟩ := Palette.split j
  obtain ⟨u',v',rfl,head',two⟩ := Palette.split a'
  obtain ⟨e,k',rfl,hk,hk'⟩ := Palette.split d'
  obtain ⟨x,rfl⟩ := spread (read:=fun i => qA r.1 (enabled r i)) (fun _ _ => sample_a) one
  obtain ⟨y,rfl⟩ := spread (read:=fun _ => qB) (fun _ _ => sample_b) two
  refine ⟨fun i => both (x i) (y i),?_,?_⟩
  · rw [Palette.rigid head (fullHeader f).palette,quiet_exact d]; rfl
  · rw [Palette.rigid head' (fullEnter r.1).palette,Palette.rigid hk (fullLeave r.1).palette,
      quiet_exact hk']; rfl

theorem pickLine (h : Palette (planC k b) p) : ∃ t, p=lineC k b t := by
  obtain ⟨u,t,rfl,a,d⟩ := Palette.split h
  obtain ⟨u,v,rfl,head,one⟩ := Palette.split a
  obtain ⟨x,rfl⟩ := spread (read:=fun _ => qC) (fun _ _ => sample_c) one
  rw [quiet_exact head,quiet_exact d]
  exact ⟨x,rfl⟩

def one (k b : ℕ) (r : Row) (f : Bool) :=
  planA k b r f ++ planB k b r ++ planC k b

def rows (k b : ℕ) : Bool → Matrix → Lineup
  | _,[] => []
  | f,r::rs => one k b r f ++ rows k b false rs

theorem widths (sp : 18*b+10 ≤ k) (r : Row) (f : Bool) :
    (planA k b r f).length=k ∧ (planB k b r).length=k ∧ (planC k b).length=k := by
  let z : Line := fun _ => 0
  let x := loops z
  have a := (segmentA (k:=k) (b:=b) (r:=r) (f:=f) (u:=z) (x:=x)).length
  have c := (segmentC (x:=x) (v:=z) sp).length
  have d := (segmentB (x:=x) (r:=r) sp).length
  rw [widthC sp] at a c
  exact ⟨a.1.symm,d.1.symm.trans (a.2.1.trans a.1.symm),c.2.1.symm⟩

theorem row_length (sp : 18*b+10 ≤ k) (rs : Matrix) (f : Bool) :
    (rows k b f rs).length=3*k*rs.length := by
  induction rs generalizing f with
  | nil => simp [rows]
  | cons r rs ih =>
    obtain ⟨a,d,c⟩ := widths sp r f
    simp only [rows,one,List.length_append,a,d,c,ih,List.length_cons,Nat.mul_succ]
    omega

#print axioms pickCross
#print axioms pickLine
end SafeFind.Raw
