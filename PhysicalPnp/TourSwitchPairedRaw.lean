import PhysicalPnp.TourSwitchPaired
import PhysicalPnp.TourSwitchThreeRegular
import PhysicalPnp.TourSwitchParseCount

/-! Count all covers and all tours in the paired-switch graph and place
each individual successor on its ordinary row-major adjacency word. -/
namespace PhysicalPnp.TourSwitchPaired

open Equiv Equiv.Perm
open TourSwitchLaneIndex (Block Bits)
open TourSwitchLaneDialogue (apart)
open private length_two from PhysicalPnp.TourSwitchThreeRegular

def marks (a : Block m → Option Bool) : Pattern m :=
  (fun i => decide (a i=some false),fun i => decide (a i=some true))

def label (x : Pattern m) (i : Block m) : Option Bool :=
  if x.1 i then some false else if x.2 i then some true else none

private theorem apart_marks (a : Block m → Option Bool) : apart (marks a).1 (marks a).2 := by
  intro i hit
  have eq := of_decide_eq_true hit
  simp [marks,eq]

private theorem label_marks (a : Block m → Option Bool) : label (marks a)=a := by
  funext i
  cases eq : a i with
  | none => simp [label,marks,eq]
  | some b => cases b <;> simp [label,marks,eq]

private theorem marks_label (x : Pattern m) (ok : apart x.1 x.2) : marks (label x)=x := by
  apply Prod.ext <;> funext i
  all_goals
    have good := ok i
    cases a : x.1 i <;> cases b : x.2 i <;> simp_all [marks,label]

def tours (m : ℕ) : (Block m → Option Bool) ≃ {p : Perm (Vertex m) // Cover p ∧ p.IsCycleOn Set.univ} where
  toFun a := ⟨step (marks a),step_cover _,(step_tour _).2 (apart_marks _)⟩
  invFun p := label (flags p.val)
  left_inv a := by simp only [flags_step,label_marks]
  right_inv p := by
    have eq := step_flags p.val p.property.1
    have good := (step_tour (flags p.val)).1 (eq.symm ▸ p.property.2)
    exact Subtype.ext ((congrArg step (marks_label _ good)).trans eq)

theorem tour_count (m : ℕ) :
    Nat.card {p : Perm (Vertex m) // Cover p ∧ p.IsCycleOn Set.univ}=3^(m+1) := by
  rw [←Nat.card_congr (tours m),Nat.card_eq_fintype_card]
  simp [Block,Fintype.card_fun]

abbrev Size (m : ℕ) := 2*(3*(m+1))
def number (m : ℕ) : Vertex m ≃ Fin (Size m) :=
  ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv).trans finProdFinEquiv

def matrix (e : Fin n ≃ Vertex m) : TourSwitchParse.Matrix n := fun i j => graph m (e i) (e j)
def word (m : ℕ) : Word := TourSwitchWord.encode (matrix (number m).symm)

theorem transfer (e : Fin n ≃ Vertex m) (q : Perm (Fin n)) :
    TourSwitchParse.Cover (matrix e) q ↔ Cover (e.permCongr q) := by
  constructor
  · intro ok u
    obtain ⟨v,rfl⟩ := e.surjective u
    simpa [matrix,Equiv.permCongr_apply] using ok v
  · intro ok v
    simpa [matrix,Equiv.permCongr_apply] using ok (e v)

theorem raw_counts (e : Fin n ≃ Vertex m) :
    Nat.card {p : Perm (Fin n) // TourSwitchParse.Cover (matrix e) p}=4^(m+1) ∧
    Nat.card {p : Perm (Fin n) // TourSwitchParse.Cover (matrix e) p ∧ p.IsCycleOn Set.univ}=3^(m+1) := by
  refine ⟨(Nat.card_congr (e.permCongr.subtypeEquiv (transfer e))).trans (cover_count m),?_⟩
  exact (Nat.card_congr (e.permCongr.subtypeEquiv (fun q => (transfer e q).and
    (TourSwitchPresentation.conjugate_tour e q).symm))).trans (tour_count m)

def board (e : Fin n ≃ Vertex m) : TourSwitchParse.Board n where
  base := e.symm.permCongr (straight m)
  switch := e.symm.permCongr (turn m)
  moves i hi := turn_moves (e i) (by simpa [Equiv.permCongr_apply] using congrArg e hi)

theorem represents (e : Fin n ≃ Vertex m) : TourSwitchParse.Represents (board e) (matrix e) := by
  intro i j
  simp [board,matrix,graph,Equiv.permCongr_apply,Equiv.eq_symm_apply]

theorem regular (e : Fin n ≃ Vertex m) : TourSwitchParse.Regular (matrix e) := by
  let p := (board e).base
  let q := p*(board e).switch
  have row (i j : Fin n) : matrix e i j=true ↔ j=p i ∨ j=q i := represents e i j
  have dif (i : Fin n) : p i ≠ q i :=
    fun eq => (board e).moves i (p.injective eq).symm
  refine ⟨by have h := (e.symm (0,0,0)).isLt; omega,?_,fun i => length_two _ _ _ (dif i) (row i),?_⟩
  · intro i
    apply decide_eq_false
    rintro (h|h) <;> exact (by decide : ∀ a : Fin 2, a≠finRotate 2 a) (e i).1 (congrArg Prod.fst h)
  · intro j
    have ne : p.symm j≠q.symm j := by
      intro eq
      apply dif (p.symm j)
      calc p (p.symm j)=j := p.apply_symm_apply _
           _ = q (p.symm j) := by rw [eq,q.apply_symm_apply]
    apply length_two _ _ _ ne
    intro i
    rw [row]
    exact or_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) (by rw [Equiv.eq_symm_apply]; exact eq_comm)

def successor (e : Fin n ≃ Vertex m) (x : Pattern m) := e.symm.permCongr (step x)
theorem successor_cycle (e : Fin n ≃ Vertex m) (x : Pattern m) :
    (successor e x).IsCycleOn Set.univ ↔ apart x.1 x.2 :=
  (TourSwitchPresentation.conjugate_tour e.symm (step x)).trans (step_tour x)

theorem successor_cover (e : Fin n ≃ Vertex m) (x : Pattern m) : TourSwitchParse.Cover (matrix e) (successor e x) := by
  have eq : e.permCongr (successor e x)=step x := by
    apply Equiv.ext
    intro u
    simp [successor,Equiv.permCongr_apply]
  exact (transfer e _).2 (eq ▸ step_cover x)

theorem raw_yes (m : ℕ) : (TourSwitchRawBranch.solve (word m)).isSome=true := by
  rw [word,TourSwitchRawBranch.solve_encode]
  let e := (number m).symm
  let x : Pattern m := (zero m,zero m)
  exact ⟨regular e,successor e x,successor_cover e x,(successor_cycle e x).2 (fun _ _ => rfl)⟩

end PhysicalPnp.TourSwitchPaired
