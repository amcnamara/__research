import PhysicalPnp.TourSwitchTranslationChart
import PhysicalPnp.TourSwitchTranslationWork

/-! Each accepted layer-major decomposition is checked against every
adjacency bit. A failed search on such a decomposition rules out every
Hamiltonian cycle of the raw graph. A returned successor table uses actual
row-major vertex numbers. The number of lanes and layers are both inferred. -/
namespace PhysicalPnp.TourSwitchTranslation

open TourSwitchWord (side)
open TourSwitchParse (bytes)

def output (cs : Vector (Layer s) (b+1)) (fs : List Bool) : List ℕ :=
  let bits := fs.toArray
  let p := (numbering b s).permCongr (path cs.get (fun i=>bits[i.val]?.getD false))
  List.ofFn (fun i=>(p i).val)

/-- The outer option records whether the raw file fits a chart. The inner
option records whether its Hamiltonian search found a tour. -/
def atShape (data : Array Bool) (b s : ℕ) : Option (Option (List ℕ)) :=
  let v := size b s
  if data.size≠v*v then none else
    let A := bytes v data
    (discover (board b s A)).map fun cs =>
      ((report (List.ofFn cs.get)).value).map (output cs)

def RawTour (w : Word) := TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (side w.length) w)

def RawWitness (w : Word) (out : List ℕ) : Prop := ∃ p : Equiv.Perm (Fin (side w.length)),
  out=List.ofFn (fun i=>(p i).val) ∧ TourSwitchParse.Cover (TourSwitchParse.matrix (side w.length) w) p ∧
  p.IsCycleOn Set.univ

def Certified (w : Word) : Option (List ℕ) → Prop
  | none => ¬RawTour w
  | some out => RawWitness w out

theorem atShape_sound (w : Word) (b s : ℕ) (value : Option (List ℕ))
    (found : atShape w.toArray b s=some value) : Certified w value := by
  by_cases shape : w.length=size b s*size b s
  · have sides : side w.length=size b s := by rw [shape,TourSwitchWord.side_square]
    let A := TourSwitchParse.matrix (size b s) w
    simp only [atShape,List.size_toArray,shape,ne_eq,not_true_eq_false,if_false] at found
    change (discover (board b s A)).map _ = some value at found
    cases eq : discover (board b s A) with
    | none => simp [eq] at found
    | some cs =>
      have spec := discover_sound _ _ eq
      have rep (u v : Vertex b s) : A (numbering b s u) (numbering b s v)=edge cs.get u v :=
        congrFun (congrFun spec.2 u) v
      rw [eq] at found
      have result := Option.some.inj found
      change ((report (List.ofFn cs.get)).value.map (output cs))=value at result
      rw [report_value] at result
      cases hit : solve (List.ofFn cs.get) with
      | none =>
        have no : ¬Tour cs.get := by
          rw [←graph_iff _ spec.1,hit]
          decide
        rw [hit] at result
        subst value
        change ¬TourSwitchRawBranch.Hamiltonian (TourSwitchParse.matrix (side w.length) w)
        rw [sides]
        exact fun tour => no ((hamiltonian_iff (numbering b s) rep).1 tour)
      | some fs =>
        obtain ⟨legal,tour⟩ := graph_sound _ _ hit
        rw [hit] at result
        subst value
        change RawWitness w (output cs fs)
        unfold RawWitness
        rw [sides]
        exact ⟨_,rfl,(transfer _ rep _).2 legal,(TourSwitchPresentation.conjugate_tour _ _).2 tour⟩
  · simp [atShape,shape] at found

theorem atShape_complete (cs : Fin (b+1)→Layer s) (good : ∀i,linked (cs i)=true) :
    (atShape (word cs).toArray b s).isSome=true := by
  have present : board b s (bytes (size b s) (word cs).toArray) = edge cs := by
    change board b s (TourSwitchParse.matrix _ (TourSwitchWord.encode _))=_
    rw [TourSwitchWord.matrix_encode,board_eq]
  have shape : (word cs).toArray.size=size b s*size b s := by simp [word]
  rw [atShape,if_neg (not_not_intro shape)]
  dsimp only
  rw [present]
  obtain ⟨table,hit⟩ := Option.isSome_iff_exists.mp (discover_complete cs good)
  rw [hit]
  rfl

def scan (data : Array Bool) (v : ℕ) : List ℕ → Option (Option (List ℕ))
  | [] => none
  | b::tail => (atShape data b (v/(b+1)-1)).orElse (fun _=>scan data v tail)

def read (w : Word) : Option (Option (List ℕ)) :=
  let data := w.toArray
  let v := side data.size
  scan data v (List.range v)

private theorem scan_from (data : Array Bool) (v : ℕ) (bs : List ℕ) (r : Option (List ℕ))
    (hit : scan data v bs=some r) : ∃ b∈bs, atShape data b (v/(b+1)-1)=some r := by
  induction bs with
  | nil => contradiction
  | cons u bs ih =>
    cases eq : atShape data u (v/(u+1)-1) with
    | some k =>
      have val : k=r := Option.some.inj (by simpa [scan,eq] using hit)
      subst k; exact ⟨u,List.mem_cons_self,eq⟩
    | none =>
      obtain ⟨b,mem,ok⟩ := ih (by simpa [scan,eq] using hit)
      exact ⟨b,List.mem_cons_of_mem _ mem,ok⟩

private theorem scan_finds (data : Array Bool) (v : ℕ) (bs : List ℕ) (b : ℕ) (mem : b∈bs)
    (works : (atShape data b (v/(b+1)-1)).isSome=true) : (scan data v bs).isSome=true := by
  induction bs with
  | nil => simp at mem
  | cons u bs ih =>
    cases eq : atShape data u (v/(u+1)-1) with
    | some _ => simp [scan,eq]
    | none =>
      rcases List.mem_cons.mp mem with h|h
      · subst u; simp [eq] at works
      · simpa [scan,eq] using ih h

theorem read_sound (w : Word) (out : Option (List ℕ)) (hit : read w=some out) : Certified w out := by
  obtain ⟨b,_,found⟩ := scan_from _ _ _ _ hit
  exact atShape_sound w b _ out found

theorem read_complete (cs : Fin (b+1)→Layer s) (good : ∀i,linked (cs i)=true) :
    (read (word cs)).isSome=true := by
  have v : side (word cs).toArray.size = size b s := by simp [word]
  have divides : size b s/(b+1)-1=s := by simp [size]
  unfold read
  dsimp only
  rw [v]
  apply scan_finds _ _ _ b
  · apply List.mem_range.mpr
    have ineq : b+1≤(b+1)*(s+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.lt_succ_self _).trans_le ineq
  · rw [divides]
    exact atShape_complete cs good

theorem word_tour (cs : Fin (b+1)→Layer s) : RawTour (word cs) ↔ Tour cs := by
  unfold RawTour word
  rw [TourSwitchWord.encode_length,TourSwitchWord.side_square,TourSwitchWord.matrix_encode]
  exact hamiltonian_iff (numbering b s) (fun u v=>by simp [matrix])

theorem read_no_iff (cs : Fin (b+1)→Layer s) (good : ∀i,linked (cs i)=true) :
    read (word cs)=some none ↔ ¬Tour cs := by
  constructor
  · intro h
    have no : ¬RawTour (word cs) := read_sound _ _ h
    exact fun exists_=>no ((word_tour cs).2 exists_)
  · intro no
    obtain ⟨r,hit⟩ := Option.isSome_iff_exists.mp (read_complete cs good)
    cases r with
    | none => exact hit
    | some out =>
      obtain ⟨p,_,legal,tour⟩ := (show RawWitness _ _ from read_sound _ _ hit)
      exact False.elim (no ((word_tour cs).1 ⟨p,legal,tour⟩))

end PhysicalPnp.TourSwitchTranslation
