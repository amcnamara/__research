import PhysicalPnp.TourSwitchExceptionalGraph
import PhysicalPnp.TourSwitchParseCount
import PhysicalPnp.TourSwitchThreeRegular

/-! The two inter-layer matchings are arbitrary. When their relative
permutation visits all source lanes, the alternating cycles of any parsed
matching recover exactly the individual source layers. -/
namespace PhysicalPnp.TourSwitchRingDiscovery
open Equiv Equiv.Perm
open TourSwitchParse (Board Matrix Directory Represents Regular)
open private length_two from PhysicalPnp.TourSwitchThreeRegular

abbrev Vertex (k s : ℕ) := Fin (k+1) × Fin (s+1)
abbrev Arrows (k s : ℕ) := Fin (k+1) → Perm (Fin (s+1))

def Presents (A : Matrix n) (e : Fin n ≃ Vertex k s) (first second : Arrows k s) : Prop :=
  ∀ i j, A i j=true ↔ (e j).1=finRotate (k+1) (e i).1 ∧
    ((e j).2=first (e i).1 (e i).2 ∨ (e j).2=second (e i).1 (e i).2)

def Genuine (first second : Arrows k s) : Prop :=
  ∀ l, ((first l)⁻¹ * second l).IsCycleOn Set.univ

theorem regular {A : Matrix n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}
    (model : Presents A e first second) (genuine : Genuine first second)
    (layers : 0<k) (lanes : 0<s) : Regular A := by
  let p := e.symm.permCongr (TourSwitchLayers.lift first)
  let q := e.symm.permCongr (TourSwitchLayers.lift second)
  have diff (u : Fin n) : p u ≠ q u := by
    intro equal
    let l := (e u).1
    let a := (e u).2
    have d : first l a = second l a := by
      simpa [p,q,l,a,Equiv.permCongr_apply,TourSwitchLayers.lift] using congrArg (fun j => (e j).2) equal
    have two : (Set.univ : Set (Fin (s+1))).Nontrivial :=
      ⟨0,Set.mem_univ _,⟨1,by omega⟩,Set.mem_univ _,fun h => by simpa using congrArg Fin.val h⟩
    have moved := (genuine l).apply_ne two (Set.mem_univ a)
    apply moved
    change (first l).symm (second l a)=a
    rw [←d, Equiv.symm_apply_apply]
  have row (u v : Fin n) : A u v=true ↔ v=p u ∨ v=q u := by
    rw [model]
    simp [p,q,Equiv.permCongr_apply,TourSwitchLayers.lift,Equiv.eq_symm_apply,Prod.mk.injEq,
      Prod.eq_iff_fst_eq_snd_eq,and_or_left]
  refine ⟨(e.symm (0,0)).isLt.trans_le' (Nat.zero_le _),?_,fun i => length_two _ _ _ (diff i) (row i),?_⟩
  · intro i
    apply Bool.eq_false_iff.mpr
    intro loop
    have moved := (TourSwitchSAT.rotation_cycle (k+1)).apply_ne
      (show (Set.univ : Set (Fin (k+1))).Nontrivial from
        ⟨0,Set.mem_univ _,⟨1,by omega⟩,Set.mem_univ _,fun h => by simpa using congrArg Fin.val h⟩)
      (Set.mem_univ (e i).1)
    exact moved ((model i i).mp loop).1.symm
  · intro j
    have ne : p.symm j ≠ q.symm j := fun same => diff (p.symm j)
      ((p.apply_symm_apply j).trans (by rw [same,q.apply_symm_apply]))
    apply length_two _ _ _ ne
    intro i
    rw [row]
    exact or_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm)
      (by rw [Equiv.eq_symm_apply]; exact eq_comm)

variable {B : Board n} (D : Directory B)

def nextRoot (D : Directory B) (r : Fin n) : Fin n := D.root (B.base r)

def order (D : Directory B) (start : Fin n) : List (Fin n) :=
  List.iterate (nextRoot D) (D.root start) D.roots.length

private theorem shared (spec : Represents B A) {i j v : Fin n}
    (a : A i v=true) (b : A j v=true) : D.root i=D.root j := by
  rcases (spec i v).mp a with h|h <;> rcases (spec j v).mp b with g|g
  all_goals simpa only [Directory.root_next] using congrArg D.root (B.base.injective (h.symm.trans g))

variable {A : Matrix n} {e : Fin n ≃ Vertex k s} {first second : Arrows k s}
  (spec : Represents B A) (model : Presents A e first second)

include model spec in
theorem switch_layer (i : Fin n) : (e (B.switch i)).1=(e i).1 := by
  have h := ((model _ _).mp ((spec (B.switch i) (B.base (B.switch i))).mpr (.inl rfl))).1
  have g := ((model _ _).mp ((spec i (B.base (B.switch i))).mpr (.inr rfl))).1
  exact (finRotate _).injective (h.symm.trans g)

include D model spec in
theorem roots_iff (genuine : Genuine first second) (i j : Fin n) :
    D.root i=D.root j ↔ (e i).1=(e j).1 := by
  constructor
  · intro same
    obtain ⟨t,rfl⟩ := ((D.same i j).mpr same).exists_nat_pow_eq
    clear same
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', mul_apply, switch_layer spec model, ←ih]
  · obtain ⟨⟨l,a⟩,rfl⟩ := e.symm.surjective i
    obtain ⟨⟨r,b⟩,rfl⟩ := e.symm.surjective j
    simp only [Equiv.apply_symm_apply]
    rintro rfl
    let shift := (first l)⁻¹ * second l
    have neighbor (v : Fin (s+1)) :
        D.root (e.symm (l,v))=D.root (e.symm (l,shift v)) := by
      apply shared D spec (v:=e.symm (finRotate _ l,second l v))
      · exact (model _ _).mpr (by simp)
      · apply (model _ _).mpr
        simp only [Equiv.apply_symm_apply, true_and]
        exact .inl ((first l).apply_symm_apply _).symm
    obtain ⟨t,rfl⟩ := ((genuine l).2 (Set.mem_univ a) (Set.mem_univ b)).exists_nat_pow_eq
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', mul_apply]; exact ih.trans (neighbor _)

include D model spec in
theorem root_layer (genuine : Genuine first second) (i : Fin n) :
    (e (D.root i)).1=(e i).1 := (roots_iff D spec model genuine _ _).mp (D.root_root i)

def rootNames (genuine : Genuine first second) : D.Root ≃ Fin (k+1) where
  toFun r := (e r.val).1
  invFun l := D.atRoot (e.symm (l,0))
  left_inv r := Subtype.ext (((roots_iff D spec model genuine _ _).mpr (by simp)).trans
    ((D.mem_roots r).mp (List.mem_toFinset.mp r.property)))
  right_inv l := (root_layer D spec model genuine (e.symm (l,0))).trans (by simp)

include D model spec in
theorem root_count (genuine : Genuine first second) : D.roots.length=k+1 := by
  simpa only [Directory.Root,Fintype.card_coe,List.toFinset_card_of_nodup D.roots_nodup,Fintype.card_fin]
    using Fintype.card_congr (rootNames D spec model genuine)

include D model spec in
theorem next_layer (genuine : Genuine first second) (i : Fin n) :
    (e (nextRoot D i)).1=finRotate (k+1) (e i).1 :=
  (root_layer D spec model genuine (B.base i)).trans
    (((model i _).1 ((spec i _).2 (.inl rfl))).1)

include D model spec in
theorem order_geometry (genuine : Genuine first second) (start : Fin n) :
    (order D start).map (fun r => (e r).1) =
      List.iterate (finRotate (k+1)) (e start).1 (k+1) := by
  have walk (t : ℕ) (i : Fin n) :
      (List.iterate (nextRoot D) i t).map (fun r => (e r).1) =
        List.iterate (finRotate (k+1)) (e i).1 t := by
    induction t generalizing i with
    | zero => rfl
    | succ t ih => simp only [List.iterate,List.map_cons,ih,next_layer D spec model genuine]
  rw [order, root_count D spec model genuine, walk, root_layer D spec model genuine]

end PhysicalPnp.TourSwitchRingDiscovery
