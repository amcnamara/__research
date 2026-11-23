import PhysicalPnp.IsingGaugeReadout

/-! One extra ordinary antiferromagnetic bond chooses the accepting sector.
The unpinned ground energy of the signed-pair verifier has a one-unit
decision gap, with a known reference assignment at the upper level. -/

namespace PhysicalPnp.IsingGaugeDecision

open LocalReferenceSpin (Formula)
open IsingGaugeGrid (Vertex State referenceSite GroundAt gauge readAt)

def selector (F : Formula d) : IsingGates.Bond (Vertex F) :=
  ⟨.spin (.inl (IsingGrid.readBit F)) false,.spin (.inr (referenceSite F)) true⟩

def energy (F : Formula d) (x : State F) :=
  IsingGaugeGrid.energy F x + (selector F).cost x

theorem selector_cost (F : Formula d) (x : State F) :
    (selector F).cost x=if readAt F (referenceSite F) x then 0 else 1 := by
  let g := x (.inr (referenceSite F))
  let b := x (.inl (IsingGrid.readBit F))
  change HotChain.mismatch b (!g)=if IsingGaugeGrid.flipBit g b then 0 else 1
  cases g <;> cases b <;> rfl

theorem floor_le (F : Formula d) (x : State F) : IsingGrid.offset F≤energy F x :=
  (IsingGaugeGrid.offset_le F x).trans (Nat.le_add_right _ _)

theorem at_floor (F : Formula d) (x : State F) : energy F x=IsingGrid.offset F ↔
    IsingGaugeGrid.energy F x=IsingGrid.offset F ∧ readAt F (referenceSite F) x=true := by
  have h := IsingGaugeGrid.offset_le F x
  rw [energy,selector_cost]
  cases readAt F (referenceSite F) x <;> simp
  omega

private theorem count_at (F : Formula d) (pin side : Bool) :
    Fintype.card (GroundAt F (referenceSite F) pin side)=Fintype.card (IsingGrid.Ground F side) :=
  Fintype.card_congr (IsingGaugeGrid.local_ground_equiv F pin side)

/-- With no spins fixed there are two gauge choices for each satisfying
assignment. The lower level is occupied precisely for satisfiable inputs. -/
def lowestEquiv (F : Formula d) :
    {x : State F // energy F x=IsingGrid.offset F} ≃
    (Σ pin : Bool,GroundAt F (referenceSite F) pin true) where
  toFun x := ⟨gauge F x.val (referenceSite F),x.val,rfl,((at_floor F _).mp x.property).2,
    ((at_floor F _).mp x.property).1⟩
  invFun x := ⟨x.2.val,(at_floor F _).mpr ⟨x.2.property.2.2,x.2.property.2.1⟩⟩
  left_inv _ := rfl
  right_inv := by rintro ⟨pin,x,h,_,_⟩; subst pin; rfl

theorem lowest_count (F : Formula d) :
    Fintype.card {x : State F // energy F x=IsingGrid.offset F}=
      2*Fintype.card (ParsimoniousCNF.Models F) := by
  rw [Fintype.card_congr (lowestEquiv F),Fintype.card_sigma,Fintype.sum_bool,count_at,count_at,IsingGrid.on_count]
  omega

theorem reference (F : Formula d) : ∃ x : State F,energy F x=IsingGrid.offset F+1 := by
  have one := (count_at F false false).trans (IsingGrid.off_count F)
  obtain ⟨x,hg,off,h⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card (GroundAt F (referenceSite F) false false) by omega)
  exact ⟨x,by rw [energy,h,selector_cost,off]; rfl⟩

def IsMinimum (F : Formula d) (h : ℕ) := (∀x,h≤energy F x) ∧ ∃x,energy F x=h

theorem bands (F : Formula d) : IsMinimum F
    (if 0<Fintype.card (ParsimoniousCNF.Models F) then IsingGrid.offset F else IsingGrid.offset F+1) := by
  have count := lowest_count F
  by_cases yes : 0<Fintype.card (ParsimoniousCNF.Models F)
  · rw [if_pos yes]
    obtain ⟨x,h⟩ := Fintype.card_pos_iff.mp (show 0<Fintype.card {x : State F // energy F x=IsingGrid.offset F} by omega)
    exact ⟨floor_le F,⟨x,h⟩⟩
  · rw [if_neg yes]
    refine ⟨fun x => ?_,reference F⟩
    have lower := floor_le F x
    by_contra! no
    have pos := Fintype.card_pos_iff.mpr (show Nonempty {x : State F // energy F x=IsingGrid.offset F} from
      ⟨x,by omega⟩)
    omega

theorem verifier_minimum (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    IsMinimum F (if 0<Fintype.card (Thermal.AcceptingCertificates V x w t) then
      IsingGrid.offset F else IsingGrid.offset F+1) := by
  dsimp only
  rw [← ParsimoniousCNF.model_count V x w t total]
  exact bands _

def language (V : Machine) (s p : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  decide (∃ a : State F,energy F a=IsingGrid.offset F)

theorem p_equals_np_iff_floor : PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (language V s p) := by
  have same (V : Machine) (s p : Polynomial ℕ) (h : ∀ x,Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      language V s p=IsingGaugeReadout.language V s p := by
    funext x
    let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
    simp only [language,IsingGaugeReadout.language,IsingGaugeReadout.verifier_count V x _ _ (h x)]
    congr 1
    rw [← ParsimoniousCNF.model_count V x _ _ (h x)]
    change (∃ a : State F,energy F a=IsingGrid.offset F)=(0<Fintype.card (ParsimoniousCNF.Models F))
    apply propext
    rw [← Nat.mul_pos_iff_of_pos_left (by decide : 0<2),← lowest_count,Fintype.card_pos_iff]
    exact ⟨fun ⟨a,ha⟩ => ⟨a,ha⟩,fun ⟨a,ha⟩ => ⟨a,ha⟩⟩
  rw [IsingGaugeReadout.p_equals_np_iff_relative_pair]
  exact ⟨fun h V s p total => (same V s p total).symm ▸ h V s p total,
    fun h V s p total => same V s p total ▸ h V s p total⟩

end PhysicalPnp.IsingGaugeDecision
