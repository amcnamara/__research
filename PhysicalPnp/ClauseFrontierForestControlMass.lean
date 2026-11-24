import PhysicalPnp.ClauseFrontierForestControlOrder

/-! Exact sum of individual failure volumes for the addressed CNFs. Each
assignment belongs to at most one leaf and one hub, but their overlaps
push this uncorrected sum above the full assignment volume on both files. -/
namespace PhysicalPnp.ClauseFrontierForestControl

open Std.Sat
open LocalReferenceSpin (Formula)
open ClauseFrontierFlatCount (space failureCount)
open ClauseFrontierForest (query_exact actual meet fails)
open scoped BigOperators

def naive (F : Formula m) := (F.map fun c=>failureCount [] [c]).sum

private theorem singleton_volume (c : CNF.Clause (Fin m)) :
    failureCount [] [c]=∑ x : Fin m→Bool,if c.eval x=false then 1 else 0 := by
  rw [query_exact,actual,meet,meet]
  simp [space,fails,Finset.sum_boole]

private theorem exchange (F : Formula m) :
    naive F=∑x : Fin m→Bool,(F.map (fun c=>if c.eval x=false then (1:ℕ) else 0)).sum := by
  induction F with
  | nil=>simp [naive]
  | cons c F ih=>
    change failureCount [] [c]+naive F=_
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,singleton_volume,ih]

private theorem count_once [DecidableEq α] (xs : List α) (nd : xs.Nodup) (key : α) :
    (xs.map (fun k=>if k=key then (1:ℕ) else 0)).sum=if key∈xs then 1 else 0 := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    obtain ⟨out,clean⟩:=List.nodup_cons.mp nd
    by_cases same : x=key
    · subst key; simp [ih clean,out]
    · simp [ih clean,same,Ne.symm same]

private def active (x : Bits n) : Leaf n := (bank x,first (bits x))

private theorem leaf_key (n : ℕ) (l : Leaf n) (x : Bits n) :
    (row n (.inl l)).eval x=false ↔ l=active x := by
  obtain ⟨w,i⟩:=l
  rw [leaf_false]
  change _ ↔ (w,i)=(bank x,first (bits x))
  rw [Prod.mk.injEq]
  exact and_congr eq_comm eq_comm

private theorem multiplicity (n : ℕ) (yes : Bool) (x : Bits n) :
    ((formula n yes).map (fun c=>if c.eval x=false then (1:ℕ) else 0)).sum =
      (if allowed yes (active x) then 1 else 0)+(if x (gate n)=false then 1 else 0) := by
  simp only [formula,ids,List.map_append,List.map_map,Function.comp_def,List.sum_append,leaf_key,hub_false]
  simp only [count_once _ (leaves_nodup ..),mem_leaves]
  by_cases h : x (gate n)=false
  · simp only [h,and_true,if_true]
    congr 1
    have cnt:=count_once (Transmission.assignments 3) banks_nodup (bank x)
    simp only [eq_comm (a:=bank x)]
    simpa only [Transmission.mem_assignments,if_true] using cnt
  · simp [h]

/-- Set the guard freely while keeping all other sites true. These are the
two assignments that avoid every leaf on the YES formula. -/
def shadow (n : ℕ) (b : Bool) : Bits n := Function.update (allOn n) (gate n) b

private theorem shadow_gate (n : ℕ) (b : Bool) : shadow n b (gate n)=b := by simp [shadow]
private theorem shadow_data (i : Fin (n+1)) (b : Bool) : shadow n b (data i)=true := by
  have diff : data i≠gate n := fun h=>Sum.noConfusion ((numbering n).injective h)
  simp [shadow,diff,allOn]
private theorem shadow_bank (n : ℕ) (b : Bool) : bank (shadow n b)=bright := by
  funext i
  have diff : addr n i≠gate n := by
    intro eq
    have test:=congrArg Fin.val (Sum.inl.inj ((numbering n).injective eq))
    change i.val=3 at test
    have := i.isLt
    omega
  simp [bank,shadow,diff,allOn,bright]

private def holes (n : ℕ) : Finset (Bits n) := Finset.univ.image (shadow n)

private theorem holes_card (n : ℕ) : (holes n).card=2 := by
  have inj : Function.Injective (shadow n) := by
    intro a b eq
    simpa only [shadow_gate] using congrFun eq (gate n)
  rw [holes,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_bool]

private theorem omitted (n : ℕ) (yes : Bool) (x : Bits n) :
    allowed yes (active x)=false ↔ yes=true ∧ x∈holes n := by
  simp only [allowed,active,Bool.not_eq_false',Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none,
    first_none,holes,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨⟨on,header⟩,payload⟩
    refine ⟨on,⟨x (gate n),?_⟩⟩
    funext i
    obtain ⟨side,rfl⟩:=(numbering n).surjective i
    cases side with
    | inr i=>exact (shadow_data i _).trans (payload i).symm
    | inl i=>
      refine Fin.lastCases (shadow_gate n _) (fun j=>?_) i
      exact (congrFun (shadow_bank n _) j).trans (congrFun header j).symm
  · rintro ⟨on,b,rfl⟩
    exact ⟨⟨on,shadow_bank n b⟩,fun i=>shadow_data i b⟩

private theorem cube_gate (n : ℕ) :
    (Finset.univ.filter (fun x : Bits n=>x (gate n)=false)).card=2^(n+4) := by
  let free:=Finset.univ.erase (gate n)
  have setEq : Finset.univ.filter (fun x : Bits n=>x (gate n)=false)=
      ClauseFrontier.cube free (fun _=>false) := by
    ext x
    rw [ClauseFrontier.mem_cube]
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro h j fixed
      have same : j=gate n := by
        by_contra other
        exact fixed (by simp [free,other])
      exact same ▸ h
    · intro agree; exact agree (gate n) (by simp [free])
  rw [setEq,ClauseFrontier.cube_card]
  simp [free,Finset.card_erase_of_mem,width]
  omega

private theorem leaf_volume (n : ℕ) (yes : Bool) :
    (∑x : Bits n, if allowed yes (active x) then 1 else 0) +
      (if yes then 2 else 0) = 2^(width n) := by
  let s:=Finset.univ.filter (fun x : Bits n=>allowed yes (active x)=true)
  let missing:=Finset.univ.filter (fun x : Bits n=>allowed yes (active x)=false)
  have add : s.card+missing.card=2^(width n) := by
    have partition:=Finset.filter_card_add_filter_neg_card_eq_card
      (s:=Finset.univ) (fun x : Bits n=>allowed yes (active x)=true)
    simpa [s,missing,Bits,←Bool.eq_false_iff] using partition
  have omittedCount : missing.card=if yes then 2 else 0 := by
    cases yes with
    | true=>
      have eq : missing=holes n := by ext x; simp [missing,omitted]
      rw [eq,holes_card]; rfl
    | false=>
      have eq : missing=∅ := by ext x; simp [missing,omitted]
      simp [eq]
  simpa only [Finset.sum_boole,←omittedCount] using add

/-- On both files the singleton sum counts half of the ambient cube again,
with a two-assignment correction for the unique YES hole. -/
theorem naive_mass (n : ℕ) (yes : Bool) :
    naive (formula n yes) + (if yes then 2 else 0) = 2^(width n)+2^(n+4) := by
  rw [exchange]
  simp_rw [multiplicity]
  rw [Finset.sum_add_distrib]
  have hubs : (∑x : Bits n, if x (gate n)=false then (1:ℕ) else 0)=2^(n+4) := by
    simpa only [Finset.sum_boole] using cube_gate n
  rw [hubs]
  rw [Nat.add_right_comm,leaf_volume]

theorem naive_exceeds_cube (n : ℕ) (yes : Bool) : 2^(width n)<naive (formula n yes) := by
  have mass:=naive_mass n yes
  have extra : 2^4≤2^(n+4) := Nat.pow_le_pow_right (by decide) (by omega)
  cases yes <;> simp at mass <;> omega

end PhysicalPnp.ClauseFrontierForestControl
