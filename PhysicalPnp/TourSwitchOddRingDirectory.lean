import PhysicalPnp.TourSwitchOddRing

/-! For any pair of complementary matchings recovered from the raw ring,
the directory classes are exactly its source layers. Successive lanes in
one layer share a possible target, and every delivered edge advances the
layer index. This works independently of the chosen lane permutations. -/
namespace PhysicalPnp.TourSwitchOddRing

open Equiv Equiv.Perm
open TourSwitchParse (Board Matrix Directory Represents)

private theorem common_root {B : Board n} (D : Directory B) {A : Matrix n} (raw : Represents B A)
    {i j v : Fin n} (left : A i v=true) (right : A j v=true) : D.root i=D.root j := by
  rcases (raw i v).mp left with h|h <;> rcases (raw j v).mp right with g|g
  all_goals simpa only [Directory.root_next] using congrArg D.root (B.base.injective (h.symm.trans g))

variable {B : Board n} (D : Directory B) (e : Fin n ≃ Vertex m) (p : Base m)
  (spec : Represents B (matrix e p))

include D spec

private theorem neighbor_root (l a : Lane m) :
    D.root (e.symm (l,a))=D.root (e.symm (l,rot m a)) := by
  apply common_root D spec (v:=e.symm (rot m l,p l (rot m a))) <;> simp [matrix,edge]

theorem layer_roots (l a b : Lane m) : D.root (e.symm (l,a))=D.root (e.symm (l,b)) := by
  obtain ⟨t,rfl⟩ := ((TourSwitchSAT.rotation_cycle (side m)).2 (Set.mem_univ a) (Set.mem_univ b)).exists_nat_pow_eq
  induction t with
  | zero => rfl
  | succ t ih => rw [pow_succ',mul_apply]; exact ih.trans (neighbor_root D e p spec l _)

omit D in
private theorem switch_layer (i : Fin n) : (e (B.switch i)).1=(e i).1 := by
  have first := (of_decide_eq_true ((spec (B.switch i) (B.base (B.switch i))).mpr (Or.inl rfl))).1
  have second := (of_decide_eq_true ((spec i (B.base (B.switch i))).mpr (Or.inr rfl))).1
  exact (rot m).injective (first.symm.trans second)

theorem roots_iff (i j : Fin n) : D.root i=D.root j ↔ (e i).1=(e j).1 := by
  constructor
  · intro eq
    obtain ⟨t,rfl⟩ := ((D.same i j).mpr eq).exists_nat_pow_eq
    clear eq
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ',mul_apply,switch_layer e p spec,←ih]
  · obtain ⟨⟨l,a⟩,rfl⟩ := e.symm.surjective i
    obtain ⟨⟨k,b⟩,rfl⟩ := e.symm.surjective j
    simp only [Equiv.apply_symm_apply]
    rintro rfl
    exact layer_roots D e p spec l a b

theorem root_layer (i : Fin n) : (e (D.root i)).1=(e i).1 :=
  (roots_iff D e p spec _ _).mp (D.root_root i)

def rootNames : D.Root ≃ Lane m where
  toFun r := (e r.val).1
  invFun l := D.atRoot (e.symm (l,0))
  left_inv r := Subtype.ext (((roots_iff D e p spec _ _).mpr (by simp)).trans
    ((D.mem_roots r).mp (List.mem_toFinset.mp r.property)))
  right_inv l := (root_layer D e p spec (e.symm (l,0))).trans (by simp)

theorem root_count : D.roots.length=side m := by
  simpa only [Directory.Root,Fintype.card_coe,List.toFinset_card_of_nodup D.roots_nodup,Fintype.card_fin] using
    Fintype.card_congr (rootNames D e p spec)

omit D spec

def strip (e : Fin n ≃ Vertex m) (l : Lane m) : Finset (Fin n) :=
  Finset.univ.image (fun a : Lane m => e.symm (l,a))

@[simp] theorem strip_card (e : Fin n ≃ Vertex m) (l : Lane m) : (strip e l).card=side m := by
  have inject : Function.Injective (fun a : Lane m => e.symm (l,a)) :=
    fun _ _ same => congrArg Prod.snd (e.symm.injective same)
  simp [strip,Finset.card_image_of_injective _ inject]

theorem mem_strip (i : Fin n) (l : Lane m) : i∈strip e l ↔ (e i).1=l := by
  constructor
  · rintro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    simp
  · intro h
    apply Finset.mem_image.mpr
    exact ⟨(e i).2,Finset.mem_univ _,e.apply_eq_iff_eq.mp (by simp [←h])⟩

private theorem two_orbit (q : Perm (Fin n)) {i : Fin n} (twice : q (q i)=i) (t : ℕ) :
    (q^t) i=i ∨ (q^t) i=q i := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [pow_succ',mul_apply]
    rcases ih with h|h
    · exact Or.inr (congrArg q h)
    · exact Or.inl ((congrArg q h).trans twice)

include D spec

theorem no_two_step (i : Fin n) : B.switch (B.switch i)≠i := by
  intro twice
  have adjacent : strip e (e i).1 ⊆ {i,B.switch i} := by
    intro j hj
    have eq := (roots_iff D e p spec i j).mpr ((mem_strip e _ _).mp hj).symm
    obtain ⟨t,rfl⟩ := ((D.same ..).mpr eq).exists_nat_pow_eq
    simpa only [Finset.mem_insert,Finset.mem_singleton] using two_orbit B.switch twice t
  have cap := Finset.card_le_card adjacent
  rw [strip_card,Finset.card_pair (Ne.symm (B.moves i))] at cap
  unfold side at cap
  omega

theorem directory_counts : D.large.length=side m ∧ D.small=[] := by
  have noShort (i : Fin n) : TourSwitchParse.short B i=false := decide_eq_false (no_two_step D e p spec i)
  simpa [Directory.large,Directory.small,Directory.longSites,Directory.shortSites,noShort] using root_count D e p spec

theorem total_covers : Nat.card {q : Perm (Fin n) // TourSwitchParse.Cover (matrix e p) q}=2^side m :=
  (D.cover_count spec).trans (by rw [root_count D e p spec])

end PhysicalPnp.TourSwitchOddRing
