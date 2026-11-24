import PhysicalPnp.TourSwitchFullFrontier
import PhysicalPnp.TourSwitchLayerCounts

/-! An odd ring with as many lanes as layers. Every source sees the base
matching and that matching after a one-place lane rotation. A legal cover
must use the same choice at every lane of a layer. Its lap therefore has
the same sign as the base lap. -/
namespace PhysicalPnp.TourSwitchOddRing

open Equiv Equiv.Perm TourSwitchLayers
open TourSwitchParse (Board Matrix Represents Regular)
open private length_two from PhysicalPnp.TourSwitchThreeRegular

abbrev side (m : ℕ) := 2*m+3
abbrev Lane (m : ℕ) := Fin (side m)
abbrev Loc (m : ℕ) := Perm (Lane m)
abbrev Vertex (m : ℕ) := Lane m × Lane m
abbrev Base (m : ℕ) := Lane m → Loc m
abbrev rot (m : ℕ) := finRotate (side m)

theorem rot_moves (i : Lane m) : rot m i≠i :=
  mem_support.mp (by rw [support_finRotate_of_le (by unfold side; omega)]; simp)

def edge (p : Base m) (u v : Vertex m) : Bool :=
  decide (v.1=rot m u.1 ∧ (v.2=p u.1 u.2 ∨ v.2=p u.1 (rot m u.2)))

def matrix (e : Fin n ≃ Vertex m) (p : Base m) : Matrix n := fun i j => edge p (e i) (e j)

def change (m : ℕ) : Perm (Vertex m) := (Equiv.refl (Lane m)).prodCongr (rot m)

def board (e : Fin n ≃ Vertex m) (p : Base m) : Board n where
  base := e.symm.permCongr (lift p)
  switch := e.symm.permCongr (change m)
  moves i eq := by
    apply rot_moves (e i).2
    simpa [Equiv.permCongr_apply,change] using congrArg (fun j => (e j).2) eq

theorem represents (e : Fin n ≃ Vertex m) (p : Base m) : Represents (board e p) (matrix e p) := by
  intro i j
  simp only [matrix,edge,decide_eq_true_eq,board,Equiv.permCongr_apply,Equiv.symm_symm,
    Equiv.apply_symm_apply,Equiv.eq_symm_apply,lift,change,Equiv.coe_fn_mk,
    Equiv.prodCongr_apply,Equiv.refl_apply,Prod.eq_iff_fst_eq_snd_eq]
  tauto

theorem regular (e : Fin n ≃ Vertex m) (p : Base m) : Regular (matrix e p) := by
  let B := board e p
  let a := B.base
  let b := a*B.switch
  have row (i j : Fin n) : matrix e p i j=true ↔ j=a i ∨ j=b i := represents e p i j
  have ne (i : Fin n) : a i≠b i := fun h => B.moves i (a.injective h).symm
  refine ⟨by have := (e.symm (0,0)).isLt; omega,?_,fun i => length_two _ _ _ (ne i) (row i),?_⟩
  · intro i
    exact decide_eq_false (fun h => rot_moves (e i).1 h.1.symm)
  · intro j
    have diff : a.symm j≠b.symm j := fun h => ne (a.symm j)
      ((a.apply_symm_apply _).trans (by rw [h,b.apply_symm_apply]))
    apply length_two _ _ _ diff
    intro i
    rw [row]
    exact or_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) (by rw [Equiv.eq_symm_apply]; exact eq_comm)

def LocalChoices (p g : Loc m) := g=p ∨ g=p*rot m

theorem one_choice (p g : Loc m) (allowed : ∀ i, g i=p i ∨ g i=p (rot m i)) : LocalChoices p g := by
  let t := p⁻¹*g
  let B : Board (side m) := ⟨1,rot m,rot_moves⟩
  have choice (i) : t i=i ∨ t i=B.switch i := by
    rcases allowed i with h|h
    · left; change p.symm (g i)=i; rw [h,p.symm_apply_apply]
    · right; change p.symm (g i)=rot m i; rw [h,p.symm_apply_apply]
  have same (i : Lane m) : (t i≠i) ↔ t 0≠0 :=
    TourSwitchParse.moved_same B t choice ((TourSwitchSAT.rotation_cycle _).2 (Set.mem_univ i) (Set.mem_univ 0))
  have back (i) : g i=p (t i) := (p.apply_symm_apply _).symm
  by_cases h : t 0=0
  · left
    exact Equiv.ext fun i => (back i).trans (congrArg p (not_ne_iff.mp (fun ne => (same i).mp ne h)))
  · right
    exact Equiv.ext fun i => (back i).trans (congrArg p ((choice i).resolve_left ((same i).mpr h)))

theorem extract (p : Base m) (q : Perm (Vertex m)) (legal : ∀ u, edge p u (q u)=true) :
    ∃ g : Base m, q=lift g ∧ ∀ i, LocalChoices (p i) (g i) := by
  have evidence (i a : Lane m) := of_decide_eq_true (legal (i,a))
  let g (i : Lane m) : Loc m :=
    let h : Function.Injective (fun a : Lane m => (q (i,a)).2) := fun a b eq =>
      congrArg Prod.snd (q.injective (Prod.ext ((evidence i a).1.trans (evidence i b).1.symm) eq))
    Equiv.ofBijective _ ⟨h,Finite.surjective_of_injective h⟩
  exact ⟨g,Equiv.ext (fun ⟨i,a⟩ => Prod.ext (evidence i a).1 rfl),
    fun i => one_choice (p i) (g i) (fun a => (evidence i a).2)⟩

theorem lift_legal (p g : Base m) (valid : ∀ i, LocalChoices (p i) (g i)) (u : Vertex m) :
    edge p u (lift g u)=true := by
  apply decide_eq_true
  refine ⟨rfl,?_⟩
  rcases valid u.1 with h|h
  · exact Or.inl (Equiv.congr_fun h _)
  · exact Or.inr (Equiv.congr_fun h _)

theorem cycle_even (p : Loc m) (tour : p.IsCycleOn Set.univ) : sign p=1 := by
  have all_ : p.IsCycleOn (Finset.univ : Finset (Lane m)) := by simpa using tour
  have cycle : p^side m=1 := Equiv.ext fun i => by simpa using all_.pow_card_apply (Finset.mem_univ i)
  have h := congrArg sign cycle
  have odd (a : ℤˣ) : a^side m=a := by
    rw [show side m=2*(m+1)+1 by unfold side; omega,
      pow_succ,pow_mul,pow_two,Int.units_mul_self,one_pow,one_mul]
  rw [map_pow,map_one,odd] at h
  exact h

theorem lap_sign (p g : Base m) (legal : ∀ i, LocalChoices (p i) (g i)) :
    sign (lap g)=sign (lap p) := by
  have localSign (i : Lane m) : sign (g i)=sign (p i) := by
    rcases legal i with h|h
    · rw [h]
    · rw [h,map_mul,cycle_even (rot m) (TourSwitchSAT.rotation_cycle _),mul_one]
  have seq (is : List (Lane m)) : sign (runList (is.map g))=sign (runList (is.map p)) := by
    induction is with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,runList,map_mul,ih,localSign]
  simpa only [lap_list,List.ofFn_eq_map] using seq (List.finRange (side m))

theorem transferred (e : Fin n ≃ Vertex m) (p : Base m) (q : Perm (Fin n)) :
    TourSwitchParse.Cover (matrix e p) q ↔ ∀ u, edge p u (e.permCongr q u)=true := by
  constructor
  · intro h u
    obtain ⟨i,rfl⟩ := e.surjective u
    simpa [Equiv.permCongr_apply,matrix] using h i
  · intro h i
    simpa [Equiv.permCongr_apply,matrix] using h (e i)

theorem tour_requires_even (e : Fin n ≃ Vertex m) (p : Base m)
    (yes : TourSwitchRawBranch.Hamiltonian (matrix e p)) : sign (lap p)=1 := by
  obtain ⟨q,edges,tour⟩ := yes
  obtain ⟨g,eq,legal⟩ := extract p (e.permCongr q) ((transferred e p q).mp edges)
  have cycle := (TourSwitchPresentation.conjugate_tour e q).mpr tour
  rw [eq,tour_iff] at cycle
  exact (lap_sign p g legal).symm.trans (cycle_even _ cycle)

def base (m : ℕ) (yes : Bool) : Base m :=
  Fin.cons (if yes then 1 else Equiv.swap (0 : Lane m) 1) (fun _ => 1)

private theorem ones (t : ℕ) : runList (List.replicate t (1 : Loc m))=1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ,runList,ih]

private theorem head_lap (p : Loc m) :
    lap (Fin.cons p (fun _ : Fin (2*m+2) => (1 : Loc m)))=p := by
  simp [lap_list,List.ofFn_succ,runList,ones]

theorem matched (e : Fin n ≃ Vertex m) (yes : Bool) :
    TourSwitchRawBranch.Hamiltonian (matrix e (base m yes)) ↔ yes=true := by
  cases yes with
  | false =>
    simp only [Bool.false_eq_true,iff_false]
    intro h
    have even := tour_requires_even e _ h
    rw [base,if_neg Bool.false_ne_true,head_lap,sign_swap (Fin.zero_ne_one : (0 : Lane m)≠1)] at even
    exact (by decide : (-1 : ℤˣ)≠1) even
  | true =>
    simp only [iff_true]
    let g : Base m := Fin.cons (rot m) (fun _ => 1)
    have legal (i : Lane m) : LocalChoices (base m true i) (g i) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · right; simp [g,base]
      · left; rfl
    let q := e.symm.permCongr (lift g)
    have eq : e.permCongr q=lift g := Equiv.ext fun u => by simp [q,Equiv.permCongr_apply]
    refine ⟨q,(transferred e _ q).mpr (eq.symm ▸ lift_legal (base m true) g legal),?_⟩
    exact (TourSwitchPresentation.conjugate_tour e.symm (lift g)).mpr
      ((tour_iff g).mpr ((head_lap (rot m)).symm ▸ TourSwitchSAT.rotation_cycle (side m)))

abbrev size (m : ℕ) := side m*side m
def number (m : ℕ) : Fin (size m) ≃ Vertex m := finProdFinEquiv.symm
def word (m : ℕ) (yes : Bool) := TourSwitchWord.encode (matrix (number m) (base m yes))

theorem word_length (m : ℕ) (yes : Bool) : (word m yes).length=(side m)^4 := by
  rw [word,TourSwitchWord.encode_length]
  unfold size
  ring

end PhysicalPnp.TourSwitchOddRing
