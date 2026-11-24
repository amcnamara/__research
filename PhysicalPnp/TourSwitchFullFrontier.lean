import PhysicalPnp.TourSwitchPairedBlocked
import PhysicalPnp.TourSwitchFrontierReaderWork
import PhysicalPnp.TourSwitchThreeRegular

/-! When the raw matrix has exactly two covers, its whole directory is a
single switch. Every order of the generic color transfer then has a full
bag. Circulant graphs realize this at arbitrary size for both verdicts. -/
namespace PhysicalPnp.TourSwitchFullFrontier

open Equiv Equiv.Perm
open TourSwitchParse (Matrix Regular Board Directory Represents Cover)
open TourSwitchFrontier (rootGroup groups width)
open private length_two from PhysicalPnp.TourSwitchThreeRegular

theorem root_count_of_two {B : Board v} (D : Directory B) {A : Matrix v} (spec : Represents B A)
    (two : Nat.card {p : Perm (Fin v) // Cover A p}=2) : D.roots.length=1 :=
  Nat.pow_right_injective (a:=2) (by decide) ((D.cover_count spec).symm.trans two)

theorem full_width {B : Board (n+1)} (D : Directory B) {A : Matrix (n+1)} (spec : Represents B A)
    (two : Nat.card {p : Perm (Fin (n+1)) // Cover A p}=2)
    (order : List (Fin (n+1))) (ord : order.Perm D.roots) : width (groups D order)=n := by
  obtain ⟨r,hrs⟩ := List.length_eq_one_iff.mp (root_count_of_two D spec two)
  obtain rfl := List.perm_singleton.mp (hrs ▸ ord)
  have all_ (i : Fin (n+1)) : D.root i=r := by
    have mem := (D.mem_roots (D.root i)).2 (D.root_root i)
    simpa only [hrs,List.mem_singleton] using mem
  have scope : (rootGroup D r).scope=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro u
    exact (TourSwitchFrontier.Group.scope_iff ..).2
      ⟨_,(TourSwitchFrontier.rootGroup_mem ..).2 ⟨u.succ,all_ _,rfl⟩,Or.inl rfl⟩
  simp [groups,width,TourSwitchFrontier.widthFrom,TourSwitchFrontier.bag,TourSwitchFrontier.live,
    TourSwitchFrontier.fresh,scope]

abbrev count (m : ℕ) := 6*m+5+1
abbrev rotation (m : ℕ) := finRotate (count m)

private theorem period (f : Perm (Fin v)) (h : f.IsCycleOn Set.univ) (i : Fin v) (t : ℕ) :
    (f^t) i=i ↔ v∣t := by
  have h' : f.IsCycleOn (Finset.univ : Finset (Fin v)) := by simpa using h
  simpa only [Finset.card_univ,Fintype.card_fin] using (h'.pow_apply_eq (n:=t) (Finset.mem_univ i))

private theorem moves (i : Fin (count m)) {k : ℕ} (pos : 0<k) (lt : k<count m) : (rotation m^k) i≠i :=
  fun h=>Nat.not_dvd_of_pos_of_lt pos lt ((period _ (TourSwitchSAT.rotation_cycle _) i k).1 h)

def board (m k : ℕ) : Board (count m) where
  base := rotation m^k
  switch := rotation m
  moves i := by simpa only [pow_one] using (moves i (k:=1) (by decide) (by unfold count; omega))

def matrix (m k : ℕ) (i j : Fin (count m)) :=
  decide (j=(rotation m^k) i ∨ j=(rotation m^(k+1)) i)

theorem represents (m k : ℕ) : Represents (board m k) (matrix m k) := by
  intro i j
  simp only [matrix,decide_eq_true_eq,pow_succ,Equiv.Perm.mul_apply,board]

theorem regular (m k : ℕ) (pos : 0<k) (lt : k+1<count m) : Regular (matrix m k) := by
  let B:=board m k
  let p:=B.base
  let q:=p*B.switch
  have row (i j : Fin (count m)) : matrix m k i j=true ↔ j=p i ∨ j=q i := represents m k i j
  have different (i : Fin (count m)) : p i≠q i := fun h=>B.moves i (p.injective h).symm
  refine ⟨Nat.succ_pos _,fun i=>decide_eq_false ?_,fun i=>length_two _ _ _ (different i) (row i),?_⟩
  · rintro (h|h)
    · exact moves i pos (by omega) h.symm
    · exact moves i (by omega) lt h.symm
  · intro j
    have ne : p.symm j≠q.symm j := fun h=>different (p.symm j)
      ((p.apply_symm_apply _).trans (by rw [h,q.apply_symm_apply]))
    apply length_two _ _ _ ne
    intro i
    rw [row]
    exact or_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) (by rw [Equiv.eq_symm_apply]; exact eq_comm)

private theorem one_root (m k : ℕ) (D : Directory (board m k)) (i : Fin (count m)) : D.root i=D.root 0 :=
  (D.same i 0).mp ((TourSwitchSAT.rotation_cycle (count m)).2 (Set.mem_univ i) (Set.mem_univ 0))

theorem covers (m k : ℕ) : Nat.card {p : Perm (Fin (count m)) // Cover (matrix m k) p}=2 := by
  let D := (board m k).directory
  have roots : D.roots.toFinset={D.root 0} := by
    ext i
    simp only [List.mem_toFinset,D.mem_roots,Finset.mem_singleton]
    rw [one_root m k D i,eq_comm]
  have len := congrArg Finset.card roots
  rw [List.toFinset_card_of_nodup D.roots_nodup,Finset.card_singleton] at len
  rw [D.cover_count (represents m k),len,pow_one]

theorem only (m k : ℕ) (p : Perm (Fin (count m))) (legal : Cover (matrix m k) p) :
    p=rotation m^k ∨ p=rotation m^(k+1) := by
  let D := (board m k).directory
  let map_ := (D.coverEquiv (represents m k)).symm
  obtain ⟨use,hit⟩ := map_.surjective ⟨p,legal⟩
  have value (i : Fin (count m)) :
      (rotation m^k) (if use (D.atRoot 0) then rotation m i else i)=p i := by
    have good := congrArg (fun q : {p : Perm (Fin (count m)) // Cover (matrix m k) p}=>q.val i) hit
    have same : D.atRoot i=D.atRoot 0 := Subtype.ext (one_root m k D i)
    change (rotation m^k) (if use (D.atRoot i) then rotation m i else i)=p i at good
    rwa [same] at good
  cases h : use (D.atRoot 0) with
  | false => exact Or.inl (Equiv.ext (fun i=>by simpa only [h,Bool.false_eq_true,if_false] using (value i).symm))
  | true => exact Or.inr (Equiv.ext (fun i=>by
      simpa only [h,if_true,pow_succ,Equiv.Perm.mul_apply] using (value i).symm))

private theorem shorter (k t : ℕ) (pos : 0<t) (lt : t<count m) (size : k*t=count m) :
    ¬(rotation m^k).IsCycleOn Set.univ := by
  intro yes
  have back : ((rotation m^k)^t) 0=0 := by
    rw [←pow_mul,size]
    exact (period _ (TourSwitchSAT.rotation_cycle _) 0 _).2 dvd_rfl
  exact Nat.not_dvd_of_pos_of_lt pos lt ((period _ yes 0 t).1 back)

theorem positive (m : ℕ) : TourSwitchRawBranch.Hamiltonian (matrix m 1) := by
  refine ⟨rotation m,fun i=>decide_eq_true (Or.inl (by rw [pow_one])),TourSwitchSAT.rotation_cycle _⟩

theorem negative (m : ℕ) : ¬TourSwitchRawBranch.Hamiltonian (matrix m 2) := by
  rintro ⟨p,cov,tour⟩
  rcases only m 2 p cov with rfl|rfl
  · exact shorter 2 (3*(m+1)) (by omega) (by unfold count; omega) (by unfold count; omega) tour
  · exact shorter 3 (2*(m+1)) (by omega) (by unfold count; omega) (by unfold count; omega) tour

def word (m : ℕ) (yes : Bool) := TourSwitchWord.encode (matrix m (if yes then 1 else 2))

theorem raw (m : ℕ) (yes : Bool) (hint : Option (List ℕ)) :
    (TourSwitchFrontier.solveWith hint (word m yes)).isSome=yes ∧
    TourSwitchFrontier.widthAt hint (count m) (word m yes)=count m-1 := by
  let k := if yes then 1 else 2
  have regular_ : Regular (matrix m k) := regular m k (by cases yes <;> decide)
    (by cases yes <;> unfold k count <;> simp)
  have parsed := (TourSwitchParse.parse_isSome (count m) (word m yes)).2
    ⟨TourSwitchWord.encode_length _,by simpa only [word,TourSwitchWord.matrix_encode] using regular_⟩
  obtain ⟨B,hit⟩ := Option.isSome_iff_exists.mp parsed
  have spec : Represents B (matrix m k) := by
    simpa only [word,TourSwitchWord.matrix_encode] using TourSwitchParse.parse_spec _ _ _ hit
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [TourSwitchFrontier.solveWith_complete]
    constructor
    · rintro ⟨v,h,_,tour⟩
      have veq : v=count m := by
        have a : (word m yes).length=count m*count m := TourSwitchWord.encode_length _
        nlinarith
      subst v
      rw [word,TourSwitchWord.matrix_encode] at tour
      cases yes <;> simp_all [negative]
    · rintro rfl
      refine ⟨count m,TourSwitchWord.encode_length _,?_⟩
      simpa only [word,TourSwitchWord.matrix_encode] using (And.intro regular_ (positive m))
  · change ((TourSwitchParse.parse (count m) (word m yes)).map _).getD 0=_
    rw [hit]
    exact full_width B.directory spec (covers m k) _ (TourSwitchFrontier.orderFor_perm _ hint)

/-- The branching reader pays for at most two leaves on these identical words. -/
theorem branch_work (m : ℕ) (yes : Bool) :
    let w := word m yes
    let v := TourSwitchWord.side w.length
    (TourSwitchRawBranch.report w).work≤TourSwitchRawBranch.frontBound w.length v+104*(v+1)^2 := by
  let w := word m yes
  let v := TourSwitchWord.side w.length
  let k := if yes then 1 else 2
  have len : w.length=count m*count m := TourSwitchWord.encode_length _
  have side : v=count m := by unfold v; rw [len,TourSwitchWord.side_square]
  have shape : w.length=v*v ∧ Regular (TourSwitchParse.matrix v w) := by
    rw [side]
    refine ⟨len,?_⟩
    simp only [w,word,TourSwitchWord.matrix_encode]
    exact regular m k (by cases yes <;> decide) (by cases yes <;> unfold k count <;> simp)
  obtain ⟨B,hit⟩ := Option.isSome_iff_exists.mp ((TourSwitchParse.parse_isSome v w).mpr shape)
  have two : Nat.card {p : Perm (Fin v) // Cover (TourSwitchParse.matrix v w) p}=2 := by
    rw [side]
    simp only [w,word,TourSwitchWord.matrix_encode]
    exact covers m k
  have sum : B.large.length+B.small.length=1 := Nat.pow_right_injective (a:=2) (by decide)
    ((TourSwitchParse.cover_count (TourSwitchParse.parse_spec v w B hit)).symm.trans two)
  have power : 2^B.large.length ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
  have front := TourSwitchRawBranch.steps_parameter w B hit
  change (TourSwitchRawBranch.report w).work≤TourSwitchRawBranch.frontBound w.length v+
    20*2^B.large.length*(v+1)^2+64*(v+1)^2 at front
  have adjust := Nat.mul_le_mul_right ((v+1)^2) (Nat.mul_le_mul_left 20 power)
  change (TourSwitchRawBranch.report w).work≤TourSwitchRawBranch.frontBound w.length v+104*(v+1)^2
  omega

end PhysicalPnp.TourSwitchFullFrontier
