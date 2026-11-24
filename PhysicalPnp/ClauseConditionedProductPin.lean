import PhysicalPnp.ClauseConditionedProductSpace

/-! On an arbitrary programmed triple, pinning one data bit and observing the
joint failure of its two remaining wide rows reads the hidden parity sign. -/
namespace PhysicalPnp.ClauseConditioned.Matched

open ClauseLocalAffine (Bits Satisfies)
open ClauseFrontierAffine (constraints)
open Family (names wide)

def inspect (odd : Bits b) (want : Bits (b*3)) (i : Fin b) : ℕ :=
  count (constraints (Family.formula (names _) (product odd) want))
    [wide (names _) (site i 1) (want (site i 1)),wide (names _) (site i 2) (want (site i 2))]
    (port i 0, !want (site i 0))

theorem inspect_pos (odd : Bits b) (want : Bits (b*3)) (i : Fin b) :
    0 < inspect odd want i ↔
      ((!want (site i 0)) ^^ (!want (site i 1)) ^^ (!want (site i 2)))=odd i := by
  let F := Family.formula (names _) (product odd) want
  have fail (x : Bits (b*3+3)) (hx : Satisfies (constraints F) x) (k : Fin 3) :
      (wide (names _) (site i k) (want (site i k))).eval x=false ↔ x (port i k)= !want (site i k) := by
    rw [Family.wide_eval (names _) (product odd) want x hx]
    change ((x (port i k)==want (site i k))=false) ↔ x (port i k)= !want (site i k)
    cases x (port i k) <;> cases want (site i k) <;> decide
  constructor
  · intro h
    obtain ⟨x,base,h0,rows⟩ := (count_pos ..).mp h
    have h1 := (fail x base 1).mp (rows _ List.mem_cons_self)
    have h2 := (fail x base 2).mp (rows _ (by simp))
    change x (port i 0)= !want (site i 0) at h0
    simpa only [h0,h1,h2] using ((candidate odd want x).mp base).1 i
  · intro yes
    let u (d : Fin (b*3)) : Bool :=
      let ij : Fin b×Fin 3 := finProdFinEquiv.symm d
      if ij.1=i then !want d else (ij.2==0) && odd ij.1
    let x := Family.witness (names _) u
    have value (g : Fin b) (k : Fin 3) : x (port g k)=
        (if g=i then !want (site g k) else (k==0) && odd g) := by
      simp only [x,port,Family.witness_data,u,site,Equiv.symm_apply_apply]
    have base : Satisfies (constraints F) x := by
      apply (candidate odd want x).mpr
      refine ⟨?_,Family.witness_guard _ _⟩
      intro g
      by_cases eq : g=i
      · subst g
        simpa only [value,if_true] using yes
      · simp [value,eq]
    apply (count_pos ..).mpr
    refine ⟨x,base,by simpa using value i 0,?_⟩
    intro c member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl
    · exact (fail x base 1).mpr (by simpa using value i 1)
    · exact (fail x base 2).mpr (by simpa using value i 2)

/-- The queries can be addressed separately. Flipping any individual program
sign changes exactly that bit of the vector of positive-count readings. -/
theorem reads_equal_iff (oa ob : Bits b) (want : Bits (b*3)) :
    (∀ i, (0 < inspect oa want i ↔ 0 < inspect ob want i)) ↔ oa=ob := by
  constructor
  · intro all_
    funext i
    have eq := all_ i
    rw [inspect_pos,inspect_pos] at eq
    have digit : ∀ t a b : Bool, (t=a ↔ t=b) → a=b := by decide
    exact digit _ _ _ eq
  · rintro rfl i
    rfl

end PhysicalPnp.ClauseConditioned.Matched
