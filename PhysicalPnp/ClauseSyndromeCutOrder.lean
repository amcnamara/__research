import PhysicalPnp.ClauseSyndromeCut
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Both alternatives are genuine two-coordinate edges. Repeating independent
cells in pairs or in two complete rounds orders exactly the same hardware. -/
namespace PhysicalPnp.ClauseSyndrome.Cut.Order

open scoped symmDiff

private def site (i : Fin m) (j : Fin 4) : Fin (m*4) := finProdFinEquiv (i,j)

@[simp] private theorem site_eq (i j : Fin m) (a b : Fin 4) :
    site i a=site j b ↔ i=j ∧ a=b := by
  simp [site,Equiv.apply_eq_iff_eq]

def cell (i : Fin m) : Cell (m*4) :=
  ⟨{site i 0,site i 1},{site i 2,site i 3}⟩

theorem two_edges (i : Fin m) : (cell i).left.card=2 ∧ (cell i).right.card=2 ∧
    Disjoint (cell i).left (cell i).right := by
  simp [cell,Finset.disjoint_left]

private theorem scope_eq (i : Fin m) :
    scope (cell i)=(Finset.univ : Finset (Fin 4)).image (site i) := by
  have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
  rw [full]
  ext j
  simp [scope,cell]
  tauto

private theorem scope_card (i : Fin m) : (scope (cell i)).card=4 := by
  rw [scope_eq,Finset.card_image_of_injective _ (fun a b h=>(site_eq ..).mp h |>.2)]
  simp

private theorem separate (i j : Fin m) (ne : i≠j) : Disjoint (scope (cell i)) (scope (cell j)) := by
  rw [scope_eq,scope_eq,Finset.disjoint_left]
  intro t ht hs
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨b,_,eq⟩ := Finset.mem_image.mp hs
  exact ne ((site_eq ..).mp eq.symm).1

def batch (m : ℕ) := (List.finRange m).map cell

def pairs : List (Cell r) → List (Cell r)
  | [] => []
  | c::cs => c::c::pairs cs

theorem same_board (cs : List (Cell r)) : (pairs cs).Perm (cs++cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (c::c::pairs cs).Perm (c::(cs++c::cs))
    exact List.Perm.cons _ (((List.Perm.cons _ ih).trans List.perm_middle.symm))

@[simp] private theorem support_pairs (cs : List (Cell r)) : support (pairs cs)=support cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [pairs,support,ih,←Finset.union_assoc]

private theorem batch_support (m : ℕ) : support (batch m)=Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro t
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  have h {r : ℕ} (cs : List (Cell r)) {c : Cell r} (mem : c∈cs) : scope c⊆support cs := by
    induction cs with
    | nil => simp at mem
    | cons a as ih =>
      rcases List.mem_cons.mp mem with rfl|tail
      · exact Finset.subset_union_left
      · exact (ih tail).trans Finset.subset_union_right
  apply h _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩ : cell i∈batch m)
  exact (scope_eq i).symm ▸ Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩

theorem batch_width (m : ℕ) : width (batch m++batch m)=4*m := by
  have lower := width_at (batch m) (batch m)
  have lower' : m*4 ≤ width (batch m++batch m) := by
    simpa [bag,batch_support] using lower
  have upper {r : ℕ} (cs : List (Cell r)) (past : Signal r) : remainingWidth past cs≤r := by
    induction cs generalizing past with
    | nil => simp [remainingWidth]
    | cons c cs ih => exact max_le (by simpa using Finset.card_le_univ (past∩support (c::cs))) (ih _)
  exact Nat.le_antisymm (by simpa [width,Nat.mul_comm] using upper (batch m++batch m) ∅)
    (by simpa [Nat.mul_comm] using lower')

private theorem supports_disjoint {i : Fin m} (ids : List (Fin m)) (hi : i∉ids) :
    Disjoint (scope (cell i)) (support (ids.map cell)) := by
  induction ids with
  | nil => simp [support]
  | cons j js ih =>
    rw [List.map_cons,support,Finset.disjoint_union_right]
    exact ⟨separate i j (fun eq=>hi (by simp [eq])),ih (fun hj=>hi (by simp [hj]))⟩

theorem paired_width (m : ℕ) : width (pairs (batch m))≤4 := by
  have aux (ids : List (Fin m)) (prior : Signal (m*4)) (nd : ids.Nodup)
      (sep : Disjoint prior (support (ids.map cell))) :
      remainingWidth prior (pairs (ids.map cell))≤4 := by
    induction ids generalizing prior with
    | nil => simp [pairs,remainingWidth]
    | cons i is ih =>
      obtain ⟨hi,rest⟩ := List.nodup_cons.mp nd
      have p := Finset.disjoint_union_right.mp sep
      have far := supports_disjoint is hi
      have next := ih (prior∪scope (cell i)) rest (Finset.disjoint_union_left.mpr ⟨p.2,far⟩)
      have first : prior∩(scope (cell i)∪support (is.map cell))=∅ := Finset.disjoint_iff_inter_eq_empty.mp sep
      have second : (prior∪scope (cell i))∩(scope (cell i)∪support (is.map cell))=scope (cell i) := by
        rw [Finset.union_inter_distrib_right,first,Finset.empty_union]
        exact Finset.inter_eq_left.mpr Finset.subset_union_left
      simp only [List.map_cons,pairs,remainingWidth,support,support_pairs,←Finset.union_assoc,
        Finset.union_self,first,second,Finset.card_empty,scope_card,Nat.zero_max]
      exact max_le (by decide) (by simpa [Finset.union_assoc] using next)
  exact aux (List.finRange m) ∅ (List.nodup_finRange _) (by simp)

private def option3 : Fin 3 → Choice := ![.off,.left,.right]

private theorem distinct_options (i : Fin m) :
    Function.Injective (fun k : Fin 3=>(cell i).read (option3 k)) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | (
    simp [option3,Cell.read,cell] at h <;>
      first | exact False.elim (by simpa [site_eq] using Finset.ext_iff.mp h (site i 0)) |
              exact False.elim (by simpa [site_eq] using Finset.ext_iff.mp h (site i 2)))

private theorem recover_part {U S u p : Signal r} (sep : Disjoint U S) (hu : u⊆U) (hp : p⊆S) :
    (u ∆ p)∩U=u := by
  ext i
  by_cases inside:i∈U
  · have no : i∉p := fun h=>Finset.disjoint_left.mp sep inside (hp h)
    simp [Finset.mem_symmDiff,inside,no]
  · have no : i∉u := fun h=>inside (hu h)
    simp [inside,no]

private theorem threefold (i : Fin m) (ids : List (Fin m)) (hi : i∉ids) :
    3*(outputs (ids.map cell)).card≤(outputs ((i::ids).map cell)).card := by
  let c := cell i
  let cs := ids.map cell
  let join (v : Fin 3 × ↥(outputs cs)) : ↥(outputs (c::cs)) :=
    ⟨c.read (option3 v.1) ∆ v.2.val,(mem_cons ..).mpr ⟨option3 v.1,by simp⟩⟩
  have recover (v : Fin 3 × ↥(outputs cs)) :
      (join v).val∩scope c=c.read (option3 v.1) :=
    recover_part (supports_disjoint ids hi) (read_subset ..) (output_subset _ _ v.2.property)
  have inj : Function.Injective join := by
    rintro ⟨a,p⟩ ⟨b,q⟩ eq
    have key := congrArg (fun z : ↥(outputs (c::cs))=>z.val∩scope c) eq
    change (join (a,p)).val∩scope c=(join (b,q)).val∩scope c at key
    rw [recover,recover] at key
    obtain rfl : a=b := distinct_options i key
    have eqv := congrArg (fun z : ↥(outputs (c::cs))=>c.read (option3 a) ∆ z.val) eq
    have pq : p.val=q.val := by simpa [join] using eqv
    exact Prod.ext rfl (Subtype.ext pq)
  simpa [cs,c] using Fintype.card_le_of_injective join inj

private theorem upper (cs : List (Cell r)) : (outputs cs).card≤3^cs.length := by
  induction cs with
  | nil => simp [outputs]
  | cons c cs ih =>
    let S := outputs cs
    have h1 := Finset.card_union_le S (S.image fun v=>c.left ∆ v)
    have h2 := Finset.card_union_le (S∪S.image (fun v=>c.left ∆ v)) (S.image fun v=>c.right ∆ v)
    have h3 := Finset.card_image_le (s:=S) (f:=fun v=>c.left ∆ v)
    have h4 := Finset.card_image_le (s:=S) (f:=fun v=>c.right ∆ v)
    change _ ≤ 3^(cs.length+1)
    rw [pow_succ]
    change S.card≤_ at ih
    change (S∪S.image (fun v=>c.left ∆ v)∪S.image (fun v=>c.right ∆ v)).card≤_
    omega

/-- Every prefix setting in the first round survives the zero target: an
identical choice in the second copy cancels it. -/
theorem repeat_states (cs : List (Cell r)) :
    (atCut cs cs ∅).rows.length=(outputs cs).card := by
  let rows := (atCut cs cs ∅).rows
  have ok := atCut_correct cs cs (∅ : Signal r)
  have eq : (rows.map Entry.key).toFinset=outputs cs := by
    ext p
    constructor
    · intro mem
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
      obtain ⟨v,yes,_,k⟩ := ok.witness a ha
      have hv := (reachable cs v).mpr ⟨_,yes⟩
      simpa [k,Finset.inter_eq_left.mpr (output_subset cs v hv)] using hv
    · intro hp
      have sub := output_subset cs p hp
      have outside : Agrees p ∅ (support cs) := fun i hi=>by simp [show i∉p from fun h=>hi (sub h)]
      obtain ⟨a,ha,hk⟩ := ok.represents p hp outside
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,hk.trans (Finset.inter_eq_left.mpr sub)⟩)
  simpa only [List.toFinset_card_of_nodup ok.distinct,List.length_map,rows] using congrArg Finset.card eq

theorem batch_states (m : ℕ) : (atCut (batch m) (batch m) ∅).rows.length=3^m := by
  rw [repeat_states]
  have lower (ids : List (Fin m)) (nd : ids.Nodup) : 3^ids.length≤(outputs (ids.map cell)).card := by
    induction ids with
    | nil => simp [outputs]
    | cons i ids ih =>
      have ⟨hi,tail⟩ := List.nodup_cons.mp nd
      rw [List.length_cons,pow_succ,Nat.mul_comm]
      exact (Nat.mul_le_mul_left 3 (ih tail)).trans (threefold i ids hi)
  exact Nat.le_antisymm (by simpa [batch] using upper (batch m))
    (by simpa [batch] using lower (List.finRange m) (List.nodup_finRange _))

theorem paired_states (m : ℕ) (pre post : List (Cell (m*4)))
    (order : pre++post=pairs (batch m)) (t : Signal (m*4)) :
    (atCut pre post t).rows.length≤16 := by
  apply (layer_size pre post t).trans
  have w := width_at pre post
  rw [order] at w
  exact Nat.pow_le_pow_right (by decide : 0<2) (w.trans (paired_width m))

end PhysicalPnp.ClauseSyndrome.Cut.Order
