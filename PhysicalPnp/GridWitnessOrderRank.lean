import PhysicalPnp.GridWitnessOrder
import PhysicalPnp.TourSwitchDisjointRank

/-! With all other bits fixed false, the matching endpoints induce exactly
the binary disjointness matrix. Two selection matrices extract it from the
full independence test. Both nonlinear row encodings and arbitrary linear
factors may be chosen separately on each side. -/
namespace PhysicalPnp.GridWitnessOrder
open TourSwitchLaneDialogue (Mask apart)

def Independent (a : Site k→Bool) : Prop := ∀u v,Adj u v → ¬(a u=true ∧ a v=true)

instance (a : Site k→Bool) : Decidable (Independent a) :=
  inferInstanceAs (Decidable (∀u v : Site k,Adj u v → ¬(a u=true ∧ a v=true)))

abbrev Left (s : Finset (Site k)) := (↑s)→Bool
abbrev Right (s : Finset (Site k)) := (↑sᶜ)→Bool

def join (s : Finset (Site k)) (x : Left s) (y : Right s) (v : Site k) : Bool :=
  if h:v∈s then x ⟨v,h⟩ else y ⟨v,Finset.mem_compl.mpr h⟩

def cutMatrix (s : Finset (Site k)) : Matrix (Left s) (Right s) (ZMod 2) :=
  fun x y=> if Independent (join s x y) then 1 else 0

def mark (p : Fin d→Site k) (x : Mask d) (v : Site k) : Bool :=
  (List.finRange d).any (fun i=>decide (p i=v) && x i)

@[simp] theorem mark_iff (p : Fin d→Site k) (x : Mask d) (v : Site k) :
    mark p x v=true ↔ ∃i,p i=v ∧ x i=true := by simp [mark]

def leftInput {s : Finset (Site k)} (m : Crossing s d) (x : Mask d) : Left s :=
  fun u=>mark (fun i=>m.port i false) x u.val

def rightInput {s : Finset (Site k)} (m : Crossing s d) (y : Mask d) : Right s :=
  fun u=>mark (fun i=>m.port i true) y u.val

private theorem active {s : Finset (Site k)} (m : Crossing s d) (x y : Mask d) (v : Site k) :
    join s (leftInput m x) (rightInput m y) v=true ↔
      ∃i b,m.port i b=v ∧ (if b then y i else x i)=true := by
  by_cases inside : v∈s
  · simp only [join,dif_pos inside,leftInput,mark_iff]
    constructor
    · rintro ⟨i,h,b⟩; exact ⟨i,false,h,b⟩
    · rintro ⟨i,b,eq,val⟩
      cases b with
      | false=>exact ⟨i,eq,val⟩
      | true=>exact (m.outside i (eq ▸ inside)).elim
  · simp only [join,dif_neg inside,rightInput,mark_iff]
    constructor
    · rintro ⟨i,h,b⟩; exact ⟨i,true,h,b⟩
    · rintro ⟨i,b,eq,val⟩
      cases b with
      | false=>exact (inside (eq ▸ m.inside i)).elim
      | true=>exact ⟨i,eq,val⟩

theorem induced_iff {s : Finset (Site k)} (m : Crossing s d) (x y : Mask d) :
    Independent (join s (leftInput m x) (rightInput m y)) ↔ apart x y := by
  constructor
  · intro ok i xi
    cases yi:y i with
    | false=>rfl
    | true=>exact (ok _ _ (m.edge i) ⟨(active ..).mpr ⟨i,false,rfl,xi⟩,(active ..).mpr ⟨i,true,rfl,yi⟩⟩).elim
  · intro disj u v near hv
    obtain ⟨i,a,rfl,first⟩:=(active ..).mp hv.1
    obtain ⟨j,b,rfl,second⟩:=(active ..).mp hv.2
    by_cases h : i=j
    · subst j
      cases a <;> cases b <;> simp_all [apart]
    · exact (m.separate i j h a b).2 near

theorem induced_entry {s : Finset (Site k)} (m : Crossing s d) (x y : Mask d) :
    cutMatrix s (leftInput m x) (rightInput m y)=TourSwitchDisjointRank.matrix d x y := by
  simp only [cutMatrix,TourSwitchDisjointRank.entry,induced_iff]

theorem matching_rank {s : Finset (Site k)} (m : Crossing s d) : 2^d≤(cutMatrix s).rank := by
  classical
  let L : Matrix (Mask d) (Left s) (ZMod 2) := fun x a=>if leftInput m x=a then 1 else 0
  let R : Matrix (Right s) (Mask d) (ZMod 2) := fun b y=>if rightInput m y=b then 1 else 0
  have sub : L*cutMatrix s*R=TourSwitchDisjointRank.matrix d := by
    ext x y
    simp [Matrix.mul_apply,L,R,ite_mul,mul_ite,induced_entry]
  rw [←TourSwitchDisjointRank.rank_eq,←sub]
  exact (Matrix.rank_mul_le_left (L*cutMatrix s) R).trans (Matrix.rank_mul_le_right L (cutMatrix s))

theorem balanced_rank (s : Finset (Site k)) (half : s.card=k*k/2) : 2^(k/4)≤(cutMatrix s).rank := by
  obtain ⟨m⟩:=balanced s half
  exact matching_rank m

theorem every_order (order : Fin (k*k) ≃ Site k) : 2^(k/4)≤(cutMatrix (midpoint order)).rank :=
  balanced_rank _ (midpoint_card _)

theorem factor_width (order : Fin (k*k) ≃ Site k) {I : Type*} [Fintype I]
    (a : Left (midpoint order)→I→ZMod 2) (b : I→Right (midpoint order)→ZMod 2)
    (exactly : ∀x y,cutMatrix (midpoint order) x y=∑i,a x i*b i y) : 2^(k/4)≤Fintype.card I := by
  let A : Matrix _ _ _:=a
  let B : Matrix _ _ _:=b
  have fact : cutMatrix (midpoint order)=A*B := Matrix.ext exactly
  have lo:=every_order order
  rw [fact] at lo
  exact lo.trans ((Matrix.rank_mul_le_left A B).trans A.rank_le_card_width)

end PhysicalPnp.GridWitnessOrder
