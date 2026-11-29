import DistantStarAffineMarginal

/-! Visible coordinate projection and products of disjoint affine blocks. -/
namespace AffineProjection
open ShortParity Classical

def join : {v : Nat} → Mask v → Mask h → Mask (h+v)
  | 0, _, y => y
  | _+1, x, y => cons (x 0) (join (tailMask x) y)

def front : {v : Nat} → Mask (h+v) → Mask v
  | 0, _ => emptyMask
  | _+1, x => cons (x 0) (front (tailMask x))

def back : {v : Nat} → Mask (h+v) → Mask h
  | 0, x => x
  | _+1, x => back (tailMask x)

theorem join_eta {h v} (x : Mask (h+v)) : join (front x : Mask v) (back x : Mask h) = x := by
  induction v with
  | zero => rfl
  | succ v ih => simp [join,front,back,ih,cons_eta]

theorem dot_blocks (a c : Mask v) (b d : Mask h) :
    dot (join a b) (join c d) = (dot a c ^^ dot b d) := by
  induction v with
  | zero => simp [join, dot]
  | succ v ih => simp [join, dot, ih, Bool.xor_assoc]

theorem adjoint_front (a : Mask v) (x : Mask (h+v)) :
    dot (join a (emptyMask : Mask h)) x = dot a (front x) := by
  calc
    _ = dot (join a (emptyMask : Mask h)) (join (front x : Mask v) (back x : Mask h)) := by
      rw [join_eta]
    _ = _ := by simp [dot_blocks]

/-- In visible coordinates an affine fiber is the reference law exactly when
the full rows supported in those coordinates are precisely the reference span. -/
theorem projected_fiber_iff (rows : List (Mask (h+v))) (localRows : List (Mask v))
    (base : Mask (h+v)) :
    (∀ z, projected (atom rows base) (front (h:=h) (v:=v)) z *
        cube (atom localRows (front base)) =
      atom localRows (front base) z * cube (atom rows base)) ↔
    (∀ a, Spanned rows (join a (emptyMask : Mask h)) ↔ Spanned localRows a) := by
  have idCount (z : Mask v) : projected (atom localRows (front base)) id z =
      atom localRows (front base) z := cube_spike _ _
  simpa only [idCount, id_eq] using normalized_iff_duals rows localRows base (front base)
    (front (h:=h) (v:=v)) id (fun a => join a (emptyMask : Mask h)) id
    adjoint_front (fun _ _ => rfl) rfl

theorem cube_blocks (f : Mask (h+v) → Int) :
    cube f = cube (fun x : Mask v => cube (fun y : Mask h => f (join x y))) := by
  induction v with
  | zero => rfl
  | succ v ih =>
    change cube (fun z => f (cons false z)) + cube (fun z => f (cons true z)) = _
    rw [ih, ih]; rfl

def disjointRows (left : List (Mask v)) (right : List (Mask h)) : List (Mask (h+v)) :=
  left.map (fun p => join p (emptyMask : Mask h)) ++ right.map (join (emptyMask : Mask v))

theorem block_atom (left : List (Mask v)) (right : List (Mask h)) (a x : Mask v) (b y : Mask h) :
    atom (disjointRows left right) (join a b) (join x y) = atom left a x * atom right b y := by
  have fits : Fits (disjointRows left right) (join a b) (join x y) ↔
      Fits left a x ∧ Fits right b y := by
    constructor
    · intro all
      constructor
      · intro p hp
        have mem : join p (emptyMask : Mask h) ∈ disjointRows left right := by
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))
        simpa [dot_blocks] using all _ mem
      · intro p hp
        have mem : join (emptyMask : Mask v) p ∈ disjointRows left right := by
          exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨p,hp,rfl⟩))
        simpa [dot_blocks] using all _ mem
    · rintro ⟨l,r⟩ p hp
      rcases List.mem_append.mp hp with hl|hr
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hl
        simpa [dot_blocks] using l q hq
      · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        simpa [dot_blocks] using r q hq
  by_cases l : Fits left a x <;> by_cases r : Fits right b y <;> simp [atom,fits,l,r]

theorem block_normalizer (left : List (Mask v)) (right : List (Mask h)) (a : Mask v) (b : Mask h) :
    cube (atom (disjointRows left right) (join a b)) = cube (atom left a) * cube (atom right b) := by
  rw [cube_blocks (h:=h) (v:=v)]
  calc
    _ = cube (fun x => cube (atom right b)*atom left a x) := by
      congr 1; funext x; rw [←cube_scale]; congr 1; funext y; rw [block_atom,Int.mul_comm]
    _ = _ := by simpa only [Int.mul_comm (cube (atom right b)) (atom left a _)] using
                  cube_scale (atom left a) (cube (atom right b))

#print axioms projected_fiber_iff
#print axioms block_atom
#print axioms block_normalizer
end AffineProjection
