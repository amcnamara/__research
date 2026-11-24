import PhysicalPnp.ClauseFrontierForestControl
import PhysicalPnp.HistoryCNF

/-! Every site of the addressed family occurs in a residual public clause.
The three-site local affine reader learns no equation, although the raw CNF
has polynomial bit length. -/
namespace PhysicalPnp.ClauseFrontierForestControl

open Std.Sat
open ClauseLocalBlocks (scope)
open ClauseFrontierAffine (residual exposed constraints)
open LocalReferenceSpin (Formula)

private theorem addr_injective (n : ℕ) : Function.Injective (addr n) := fun _ _ eq=>
  Fin.castSucc_injective _ (Sum.inl.inj ((numbering n).injective eq))

private theorem gate_except (n : ℕ) (j : Fin 3) : addr n j≠gate n := by
  intro eq
  have test:=congrArg Fin.val (Sum.inl.inj ((numbering n).injective eq))
  have := j.isLt
  change j.val=3 at test
  omega

private theorem data_except (n : ℕ) (i : Fin (n+1)) (j : Fin 3) :
    addr n j≠data i := fun eq=>Sum.noConfusion ((numbering n).injective eq)

private def extra (n : ℕ) : Label n→Fin (width n)
  | .inr _ => gate n
  | .inl (_,i) => data (i.getD 0)

private def whichBank (n : ℕ) : Label n→Bank
  | .inr w => w
  | .inl (w,_) => w

private theorem header_mem (n : ℕ) (l : Label n) (j : Fin 3) :
    (addr n j,!(whichBank n l j))∈row n l := by
  have first (w : Bank) : (addr n j,!w j)∈header n w := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  cases l with
  | inl k=>exact List.mem_append_left _ (first k.1)
  | inr w=>exact List.mem_append_left _ (first w)

private theorem extra_mem (n : ℕ) (l : Label n) : extra n l∈scope (row n l) := by
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  cases l with
  | inr w=>exact ⟨(gate n,true),List.mem_append_right _ (by simp),rfl⟩
  | inl k=>
    obtain ⟨w,_|i⟩:=k
    · refine ⟨(data (0:Fin (n+1)),false),List.mem_append_right _ (List.mem_append_left _ ?_),rfl⟩
      exact List.mem_map.mpr ⟨0,by simp [earlier],rfl⟩
    · exact ⟨(data i,true),List.mem_append_right _ (List.mem_append_right _ (by simp)),rfl⟩

theorem wide (n : ℕ) (l : Label n) : 3<(scope (row n l)).card := by
  let a:=Finset.univ.image (addr n)
  have size : a.card=3 := by simp [a,Finset.card_image_of_injective _ (addr_injective n)]
  have out : extra n l∉a := by
    rintro h
    obtain ⟨i,_,eq⟩:=Finset.mem_image.mp h
    cases l with
    | inl k=>exact (data_except n (k.2.getD 0) i) eq
    | inr w=>exact gate_except n i eq
  have sub : insert (extra n l) a⊆scope (row n l) := by
    intro i mem
    obtain eq|existing:=Finset.mem_insert.mp mem
    · exact eq ▸ extra_mem n l
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp existing
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,header_mem n l j,rfl⟩)
  have enough:=Finset.card_le_card sub
  simpa [Finset.card_insert_of_not_mem out,size] using enough

theorem all_wide (n : ℕ) (yes : Bool) (c : CNF.Clause (Fin (width n))) (hc : c∈formula n yes) :
    3<(scope c).card := by
  obtain ⟨l,_,rfl⟩:=List.mem_map.mp hc
  exact wide n l

theorem residual_all (n : ℕ) (yes : Bool) : residual (formula n yes)=formula n yes := by
  simpa only [List.nil_append] using ClauseFrontierAffine.residual_append [] (formula n yes)
    (by simp [ClauseLocalBlocks.Narrow]) (by simp [ClauseLocalBlocks.ByScopeAffine,ClauseLocalBlocks.fiber,
      ClauseLocalAffine.Closed]) (all_wide n yes)

theorem constraints_empty (n : ℕ) (yes : Bool) : constraints (formula n yes)=[] := by
  have empty : ClauseLocalBlocks.groups (formula n yes)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro B mem
    obtain ⟨s,key,small,_⟩:=(ClauseLocalBlocks.group_mem _ _).mp mem
    obtain ⟨c,hc,rfl⟩:=(ClauseLocalBlocks.key_mem _ _).mp key
    exact (not_lt_of_ge small) (all_wide n yes c hc)
  simp [constraints,empty,ClauseLocalAffine.equations]

theorem all_exposed (n : ℕ) (yes : Bool) (j : Fin (width n)) : j∈exposed (formula n yes) := by
  rw [exposed,residual_all,List.mem_dedup]
  apply List.mem_flatMap.mpr
  obtain ⟨side,rfl⟩:=(numbering n).surjective j
  cases side with
  | inr i=>
    let l : Label n:=.inl (bright,some i)
    refine ⟨row n l,List.mem_map.mpr ⟨l,(mem_ids_leaf yes _).mpr (by simp [allowed]),rfl⟩,?_⟩
    exact List.mem_toFinset.mp (extra_mem n l)
  | inl i=>
    let l : Label n:=.inr bright
    refine ⟨row n l,List.mem_map.mpr ⟨l,mem_ids_hub yes bright,rfl⟩,?_⟩
    refine Fin.lastCases ?_ (fun z=>?_) i
    · exact List.mem_toFinset.mp (extra_mem n l)
    · exact List.mem_map.mpr ⟨_,header_mem n l z,rfl⟩

theorem exposed_size (n : ℕ) (yes : Bool) : (exposed (formula n yes)).length=width n := by
  have nd : (exposed (formula n yes)).Nodup := List.nodup_dedup _
  have all_ : (exposed (formula n yes)).toFinset=Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun j=>List.mem_toFinset.mpr (all_exposed n yes j))
  rw [←List.toFinset_card_of_nodup nd,all_,Finset.card_univ,Fintype.card_fin]

theorem row_length (n : ℕ) (j : Label n) : (row n j).length≤n+5 := by
  cases j with
  | inr => simp [row,header]
  | inl k=>
    obtain ⟨w,i⟩:=k
    have count:=(List.length_filter_le (fun (j : Fin (n+1))=>i.elim true (fun k=>decide (j<k))) (List.finRange (n+1)))
    simp only [List.length_finRange] at count
    have extra : i.toList.length≤1 := by cases i <;> simp
    simp only [row,header,payload,List.length_append,List.length_map,List.length_finRange,earlier]
    omega

theorem rows (n : ℕ) (yes : Bool) : (formula n yes).length≤8*(n+3) := by
  have all_ : (leaves n yes).length≤8*(n+2) := by
    apply List.length_filter_le .. |>.trans
    have product:=List.length_product (Transmission.assignments 3) (codes n)
    change ((Transmission.assignments 3).product (codes n)).length=_ at product
    rw [product]
    simp [codes,Transmission.length_assignments]
  simp only [formula,ids,List.length_map,List.length_append,Transmission.length_assignments]
  omega

theorem records (n : ℕ) (yes : Bool) : LocalCNF.records (formula n yes) ≤ 8*(n+3)*(n+6) := by
  have bound (F : Formula (width n)) (small : ∀c∈F,c.length≤n+5) :
      LocalCNF.records F≤F.length*(n+6) := by
    induction F with
    | nil=>simp [LocalCNF.records]
    | cons c F ih=>
      have one:=small c List.mem_cons_self
      have rest:=ih (fun d hd=>small d (List.mem_cons_of_mem _ hd))
      change 1+c.length+LocalCNF.records F≤(F.length+1)*(n+6)
      rw [Nat.add_one_mul]
      omega
  apply (bound _ ?_).trans (Nat.mul_le_mul_right _ (rows n yes))
  intro c mem
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp mem
  exact row_length n j

/-- Count original serialized bits, including every repeated index and delimiter. -/
theorem file_bound (n : ℕ) (yes : Bool) :
    (HistoryCNF.serialize (formula n yes)).length ≤ 1+(2*(width n).size+3)*(8*(n+3)*(n+6)) :=
  (HistoryCNF.serialize_length _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (records n yes)) 1)

end PhysicalPnp.ClauseFrontierForestControl
