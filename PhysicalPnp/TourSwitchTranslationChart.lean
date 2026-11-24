import PhysicalPnp.TourSwitchTranslationGraph
import PhysicalPnp.TourSwitchPresentation
import PhysicalPnp.TourSwitchWord
import PhysicalPnp.TourSwitchRawBranchCheck

/-! Recover signed offsets in a supplied pair of dimensions under the
ordinary layer-major numbering. Each layer is tested on every destination,
including destinations outside the proposed next layer. Ordering the two
offsets differently or finding an equivalent orientation is harmless. -/
namespace PhysicalPnp.TourSwitchTranslation

abbrev Adjacency (b s : ℕ) := Vertex b s → Vertex b s → Bool

def candidates (s : ℕ) : List (Layer s) :=
  [false,true].flatMap fun neg => (List.finRange (s+1)).flatMap fun a =>
    (List.finRange (s+1)).map fun k => ⟨neg,a,k⟩

theorem mem_candidates (c : Layer s) : c∈candidates s := by
  obtain ⟨p,a,k⟩ := c
  cases p <;> simp [candidates]

theorem candidate_count (s : ℕ) : (candidates s).length=2*(s+1)^2 := by
  simp [candidates,List.length_flatMap,List.map_const',pow_two]; ring

def cell (i : Fin (b+1)) (c : Layer s) (x : Lane s) (v : Vertex b s) :=
  decide (v.1=finRotate (b+1) i ∧ (v.2=(c.motion false).perm x ∨ v.2=(c.motion true).perm x))

def fitsRow (A : Adjacency b s) (i : Fin (b+1)) (c : Layer s) : Bool :=
  linked c && (List.finRange (s+1)).all fun x => (List.finRange (b+1)).all fun j =>
    (List.finRange (s+1)).all fun y => A (i,x) (j,y) == cell i c x (j,y)

theorem matches_iff (A : Adjacency b s) (i : Fin (b+1)) (c : Layer s) :
    fitsRow A i c=true ↔ linked c=true ∧ ∀x v,A (i,x) v=cell i c x v := by
  simp [fitsRow,List.all_eq_true,Prod.forall]

def discover (A : Adjacency b s) : Option (Vector (Layer s) (b+1)) :=
  let opts := candidates s
  let found := Vector.ofFn fun i => opts.find? (fitsRow A i)
  if (List.finRange (b+1)).all (fun i => (found.get i).isSome)
  then some (found.map (fun o => o.getD ⟨false,0,0⟩)) else none

theorem discover_sound (A : Adjacency b s) (cs : Vector (Layer s) (b+1)) (hit : discover A=some cs) :
    (∀i,linked (cs.get i)=true) ∧ A=edge cs.get := by
  unfold discover at hit
  dsimp only at hit
  split at hit
  · rename_i every
    cases hit
    have at_ (i : Fin (b+1)) : ∃ v, (candidates s).find? (fitsRow A i)=some v := by
      apply Option.isSome_iff_exists.mp
      simpa [Vector.get] using List.all_eq_true.mp every i (List.mem_finRange i)
    have chosen (i : Fin (b+1)) : let c := ((candidates s).find? (fitsRow A i)).getD ⟨false,0,0⟩
        linked c=true ∧ ∀x v,A (i,x) v=cell i c x v := by
      obtain ⟨v,eq⟩ := at_ i
      simpa only [eq,Option.getD_some] using (matches_iff A i v).mp (List.find?_some eq)
    constructor
    · intro i; simpa [Vector.get] using (chosen i).1
    · funext ⟨i,x⟩ v
      simpa [edge,cell,Vector.get] using (chosen i).2 x v
  · contradiction

theorem discover_complete (cs : Fin (b+1)→Layer s) (good : ∀i,linked (cs i)=true) :
    (discover (edge cs)).isSome=true := by
  have yes (i : Fin (b+1)) : fitsRow (edge cs) i (cs i)=true := (matches_iff _ _ _).2 ⟨good i,fun _ _=>rfl⟩
  have exists_ (i : Fin (b+1)) : ((candidates s).find? (fitsRow (edge cs) i)).isSome=true := by
    cases eq : (candidates s).find? (fitsRow (edge cs) i) with
    | none => exact False.elim (List.find?_eq_none.mp eq _ (mem_candidates _) (yes i))
    | some _ => rfl
  simp [discover,Vector.get,List.all_eq_true,exists_]

abbrev size (b s : ℕ) := (b+1)*(s+1)
def numbering (b s : ℕ) : Vertex b s ≃ Fin (size b s) := finProdFinEquiv
def matrix (cs : Fin (b+1)→Layer s) : TourSwitchParse.Matrix (size b s) :=
  fun i j => edge cs ((numbering b s).symm i) ((numbering b s).symm j)
def word (cs : Fin (b+1)→Layer s) : Word := TourSwitchWord.encode (matrix cs)
def board (b s : ℕ) (A : TourSwitchParse.Matrix (size b s)) : Adjacency b s :=
  let e := numbering b s
  fun u v => A (e u) (e v)

theorem board_eq (cs : Fin (b+1)→Layer s) : board b s (matrix cs)=edge cs := by
  funext u v; simp [board,matrix]

theorem transfer {A : TourSwitchParse.Matrix n} {cs : Fin (b+1)→Layer s}
    (e : Vertex b s ≃ Fin n) (rep : ∀u v,A (e u) (e v)=edge cs u v) (p : Equiv.Perm (Vertex b s)) :
    TourSwitchParse.Cover A (e.permCongr p) ↔ Cover cs p := by
  constructor
  · intro cover u
    have h := cover (e u)
    simpa [Equiv.permCongr_apply,rep] using h
  · intro cover i
    obtain ⟨u,rfl⟩ := e.surjective i
    simpa [Equiv.permCongr_apply,rep] using cover u

theorem hamiltonian_iff {A : TourSwitchParse.Matrix n} {cs : Fin (b+1)→Layer s}
    (e : Vertex b s ≃ Fin n) (rep : ∀u v,A (e u) (e v)=edge cs u v) :
    TourSwitchRawBranch.Hamiltonian A ↔ Tour cs := by
  constructor
  · rintro ⟨q,cov,tour⟩
    obtain ⟨p,rfl⟩ := e.permCongr.surjective q
    exact ⟨p,(transfer e rep p).1 cov,(TourSwitchPresentation.conjugate_tour e p).1 tour⟩
  · rintro ⟨p,cov,tour⟩
    exact ⟨_,(transfer e rep p).2 cov,(TourSwitchPresentation.conjugate_tour e p).2 tour⟩

end PhysicalPnp.TourSwitchTranslation
