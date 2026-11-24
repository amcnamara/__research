import PhysicalPnp.ClauseSyndromeQuotientFork

/-! Exact comparison on the two-center family. The coordinate-space writer
materializes exponentially many distinct compatible words for a single target.
The two fixed-rail Gaussian trials both fail on that very target. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Fork

open scoped symmDiff

abbrev Name (n : ℕ) := (Fin n × Bool) ⊕ Bool

def code : Name n→Signal (n+2)
  | .inl (i,b)=>if b then (fork i).right else (fork i).left
  | .inr b=>if b then (high n).right else (low n).left

private theorem has_tip (i j : Fin n) (b : Bool) : tip i∈code (.inl (j,b)) ↔ i=j := by
  have same : tip i=tip j ↔ i=j := by simp [tip]
  cases b <;> simp [code,fork,same]

private theorem has_high (i : Fin n) (b : Bool) : hi n∈code (.inl (i,b)) ↔ b=true := by
  cases b <;> simp [code,fork]

private theorem no_tip (i : Fin n) (b : Bool) : tip i∉code (.inr b) := by
  cases b <;> simp [code,low,high]

private theorem injective (n : ℕ) : Function.Injective (code (n:=n)) := by
  intro x y eq
  rcases x with ⟨i,b⟩|b <;> rcases y with ⟨j,d⟩|d
  · have ij:=(has_tip i j d).mp (eq ▸ (has_tip i i b).mpr rfl)
    have bd:=((has_high i b).symm.trans ((Finset.ext_iff.mp eq (hi n)).trans (has_high j d)))
    rw [ij,Bool.eq_iff_iff.mpr bd]
  · exact (no_tip i d (eq ▸ (has_tip i i b).mpr rfl)).elim
  · exact (no_tip j b (eq.symm ▸ (has_tip j j d).mpr rfl)).elim
  · cases b <;> cases d <;> simp_all [code,low,high]

private theorem nonzero (x : Name n) : code x≠∅ := by
  rcases x with ⟨i,b⟩|b
  · intro e
    have h:=(has_tip i i b).mpr rfl
    simp [e] at h
  · cases b <;> simp [code,low,high]

private theorem present (x : Name n) : code x∈Independent.basis (cells n) := by
  apply (Independent.mem_basis ..).mpr ⟨?_,nonzero x⟩
  change code x∈(low n).left::(low n).right::(high n).left::(high n).right::columns ((List.finRange n).map fork)
  rcases x with ⟨i,b⟩|b
  · apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem; apply List.mem_cons_of_mem
    apply List.mem_flatMap.mpr ⟨fork i,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,?_⟩
    cases b <;> simp [code]
  · cases b <;> simp [code]

private theorem labeled (s : Signal (n+2)) (m : s∈Independent.basis (cells n)) : ∃x : Name n,code x=s := by
  obtain ⟨raw,nz⟩:=(Independent.mem_basis ..).mp m
  change s∈(low n).left::∅::∅::(high n).right::columns ((List.finRange n).map fork) at raw
  simp only [List.mem_cons] at raw
  rcases raw with l|z|z|h|tail
  · exact ⟨.inr false,l.symm⟩
  · exact (nz z).elim
  · exact (nz z).elim
  · exact ⟨.inr true,h.symm⟩
  · obtain ⟨c,hc,side⟩:=List.mem_flatMap.mp tail
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hc
    rcases List.mem_cons.mp side with left|right
    · exact ⟨.inl (i,false),left.symm⟩
    · exact ⟨.inl (i,true),(List.mem_singleton.mp right).symm⟩

theorem label_count (n : ℕ) : (Independent.basis (cells n)).length=2*n+2 := by
  have eq : (Independent.basis (cells n)).toFinset=Finset.univ.image (code (n:=n)) := by
    ext s
    constructor
    · intro h
      obtain ⟨x,eq⟩:=labeled s (List.mem_toFinset.mp h)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_univ _,eq⟩
    · intro h
      obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp h
      exact List.mem_toFinset.mpr (present x)
  have card:=congrArg Finset.card eq
  rw [List.toFinset_card_of_nodup (Independent.basis_nodup _),Finset.card_image_of_injective _ (injective n),
    Finset.card_univ] at card
  simpa [Name,Fintype.card_sum,Fintype.card_prod,two_mul,Nat.mul_two] using card

theorem spans (n : ℕ) (s : Signal (n+2)) : s∈span (Independent.basis (cells n)) := by
  let xs:=Independent.basis (cells n)
  have base (x : Name n) : code x∈span xs:=generator _ _ (present x)
  have atom (j : Fin (n+2)) : {j}∈span xs := by
    refine Fin.cases (base (.inr false)) (fun u=>?_) j
    refine Fin.cases (base (.inr true)) (fun i=>?_) u
    have h:=span_add xs _ _ (base (.inr false)) (base (.inl (i,false)))
    have eq : code (n:=n) (.inr false) ∆ code (.inl (i,false))={i.succ.succ} := by
      ext v
      by_cases l : v=lo n <;> by_cases p : v=tip i <;>
        simp_all [code,fork,low,Finset.mem_symmDiff,←show tip i=i.succ.succ from rfl]
    exact eq ▸ h
  change s∈span xs
  induction s using Finset.induction_on with
  | empty=>exact zero_span _
  | @insert j s fresh ih=>
    have eq : ({j}:Signal (n+2)) ∆ s=insert j s := by
      ext k
      by_cases a : k=j <;> simp_all [Finset.mem_symmDiff]
    exact eq ▸ span_add xs _ _ (atom j) ih

theorem excess (n : ℕ) : Fiber.excess (Independent.basis (cells n))=n := by
  have full:=Finset.eq_univ_iff_forall.mpr (spans n)
  have dim:=Fiber.span_size (Independent.basis (cells n))
  rw [full,Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at dim
  have rank := (pow_right_strictMono₀ (by decide : 1<(2:ℕ))).injective dim
  have count:=Fiber.rank_excess (Independent.basis (cells n))
  rw [label_count] at count
  omega

theorem word_count (n : ℕ) (s : Signal (n+2)) :
    (Fiber.scan (Independent.basis (cells n)) s).value.length=2^n := by
  rw [Fiber.count,if_pos ((gauss_iff ..).mpr (spans n s)),excess]

end PhysicalPnp.ClauseSyndrome.Quotient.Fork
