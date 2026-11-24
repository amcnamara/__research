import PhysicalPnp.ClauseConditionedProductSpace

/-! Every parity programming has the same unconditioned single and pair
failure counts on the growing same-layout controls. A common unused lane
permits an involution between the two counted sets. -/
namespace PhysicalPnp.ClauseConditioned.Matched

open ClauseLocalAffine (Bits)
open ClauseFrontierAffine (constraints residual)
open ClauseFrontierFlatCount (failureCount failureCount_eq failures mem_failures)
open Family (names data wide)

def lane (i : Fin (b*3)) : Fin 3 := (finProdFinEquiv.symm i : Fin b×Fin 3).2

private theorem spare (is : List (Fin (b*3))) (small : is.length≤2) : ∃j:Fin 3,∀i∈is,lane i≠j := by
  by_contra! all_
  have large : Finset.univ ⊆ (is.map lane).toFinset := by
    intro j _
    obtain ⟨i,hi,hj⟩ := all_ j
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,hj⟩)
  have h := (Finset.card_le_card large).trans (List.toFinset_card_le _)
  simp only [Finset.card_univ,Fintype.card_fin,List.length_map] at h
  omega

def shift (oa ob : Bits b) (j : Fin 3) (v : Vertex b) : Bool :=
  match (names (b*3)).symm v with
  | .inr _ => false
  | .inl i =>
    let ij : Fin b×Fin 3 := finProdFinEquiv.symm i
    (ij.2==j) && (oa ij.1 ^^ ob ij.1)

def move (oa ob : Bits b) (j : Fin 3) (x : Bits (b*3+3)) (v : Vertex b) := x v ^^ shift oa ob j v

private theorem move_port (oa ob : Bits b) (j : Fin 3) (x : Bits (b*3+3)) (i : Fin b) (k : Fin 3) :
    move oa ob j x (port i k) = (x (port i k) ^^ ((k==j) && (oa i ^^ ob i))) := by
  simp [move,shift,port,data,site]

private theorem unchanged (oa ob : Bits b) (j : Fin 3) (x : Bits (b*3+3)) (i : Fin (b*3)) (h : lane i≠j) :
    move oa ob j x (data (names _) i)=x (data (names _) i) := by
  have no : ((finProdFinEquiv.symm i : Fin b×Fin 3).2==j)=false := by simpa [lane] using h
  simp only [move,shift,data,Equiv.symm_apply_apply,no,Bool.false_and,Bool.xor_false]

private theorem move_guard (oa ob : Bits b) (j : Fin 3) (x : Bits (b*3+3)) (k : Fin 3) :
    move oa ob j x (Family.guard (names _) k)=x (Family.guard (names _) k) := by
  simp [move,shift,Family.guard]

private theorem change_iff (oa ob : Bits b) (want : Bits (b*3)) (j : Fin 3) (x : Bits (b*3+3)) :
    ClauseLocalAffine.Satisfies (constraints (Family.formula (names _) (product ob) want)) (move oa ob j x) ↔
      ClauseLocalAffine.Satisfies (constraints (Family.formula (names _) (product oa) want)) x := by
  rw [candidate,candidate]
  simp only [move_guard,move_port]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  have law : ∀ (p q a b c : Bool) (j : Fin 3),
      (((a ^^ ((0==j) && (p ^^ q))) ^^ (b ^^ ((1==j) && (p ^^ q))) ^^
        (c ^^ ((2==j) && (p ^^ q))))=q ↔ (a ^^ b ^^ c)=p) := by decide +kernel
  exact law ..

/-- The counted list may repeat a row. The empty list includes the base size. -/
theorem counts (oa ob : Bits b) (want : Bits (b*3)) (is : List (Fin (b*3))) (small : is.length≤2) :
    let rows := is.map (fun i=>wide (names _) i (want i))
    failureCount (constraints (Family.formula (names _) (product oa) want)) rows =
      failureCount (constraints (Family.formula (names _) (product ob) want)) rows := by
  dsimp only
  obtain ⟨j,hj⟩ := spare is small
  let f := move oa ob j
  have undo (x) : f (f x)=x := by funext v; simp [f,move]
  have inj : Function.Injective f := Function.LeftInverse.injective undo
  let rows := is.map (fun i=>wide (names _) i (want i))
  let fr (o : Bits b) := failures (constraints (Family.formula (names _) (product o) want)) rows
  have mem (x) : f x∈fr ob ↔ x∈fr oa := by
    change _∈failures _ _ ↔ _∈failures _ _
    rw [mem_failures,mem_failures,change_iff]
    apply and_congr_right
    intro _
    have read (c) (hc : c∈rows) : Std.Sat.CNF.Clause.eval (f x) c=c.eval x := by
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
      simp [wide,Std.Sat.CNF.Clause.eval,f,move_guard,unchanged oa ob j x i (hj i hi)]
    exact forall_congr' (fun c=>forall_congr' (fun hc=>by rw [read c hc]))
  have eq : (fr oa).image f=fr ob := by
    ext x
    constructor
    · rintro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
      exact (mem y).mpr hy
    · intro h
      exact Finset.mem_image.mpr ⟨f x,(mem (f x)).mp ((undo x).symm ▸ h),undo x⟩
  simp only [failureCount_eq]
  change (fr oa).card=(fr ob).card
  rw [←eq,Finset.card_image_of_injective _ inj]

/-- All labeled initial intersection queries of order zero, one or two give
the same result, including repeated queries and arbitrary mixed desired signs. -/
theorem initial (oa ob : Bits b) (want : Bits (b*3)) (cs : Std.Sat.CNF (Vertex b))
    (small : cs.length≤2) (used : ∀c∈cs,c∈residual (Family.formula (names _) (product oa) want)) :
    failureCount (constraints (Family.formula (names _) (product oa) want)) cs =
      failureCount (constraints (Family.formula (names _) (product ob) want)) cs := by
  have covered : ∀c∈cs,c∈tail want := fun c h=>extracted_rows oa want ▸ used c h
  let row := fun i=>wide (names _) i (want i)
  have represent (ls : Std.Sat.CNF (Vertex b)) (valid : ∀c∈ls,c∈tail want) :
      ∃is : List (Fin (b*3)),is.map row=ls := by
    induction ls with
    | nil => exact ⟨[],rfl⟩
    | cons c ls ih =>
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp (valid c List.mem_cons_self)
      obtain ⟨is,eq⟩ := ih (fun d hd=>valid _ (List.mem_cons_of_mem _ hd))
      exact ⟨i::is,by simp only [List.map_cons,eq,row]⟩
  obtain ⟨is,rfl⟩ := represent cs covered
  exact counts oa ob want is (by simpa using small)

end PhysicalPnp.ClauseConditioned.Matched
