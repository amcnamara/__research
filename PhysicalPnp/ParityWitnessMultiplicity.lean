import PhysicalPnp.ParityCutRank
import PhysicalPnp.ParityMinimum

/-! Count accepted configurations of affine binary parity checks with an
arbitrary set of allowed error labels. A parsimonious decoder may perform
arbitrary nonlinear work. Its bijection preserves the entire count. -/
namespace PhysicalPnp.ParityWitnessMultiplicity

open ParityCutRank (Space word columnMap)
open Module (finrank)

variable (A : Space h→ₗ[ZMod 2] Space t) (want : Space t)

def fiber (e : Space t) := Finset.univ.filter (fun x : Space h=>A x-want=e)
def accepted (allowed : Finset (Space t)) := Finset.univ.filter (fun x : Space h=>A x-want∈allowed)
def reachable (allowed : Finset (Space t)) := allowed.filter (fun e=>(fiber A want e).Nonempty)

@[simp] theorem mem_fiber (x : Space h) (e : Space t) : x∈fiber A want e ↔ A x-want=e := by simp [fiber]
@[simp] theorem mem_accepted (allowed : Finset (Space t)) (x : Space h) :
    x∈accepted A want allowed ↔ A x-want∈allowed := by simp [accepted]

private def translate (x : Space h) : ↥(fiber A want (A x-want)) ≃ ↥(LinearMap.ker A) where
  toFun y := ⟨y.val-x,by
    change A (y.val-x)=0
    rw [map_sub,sub_eq_zero]
    exact sub_left_inj.mp ((mem_fiber ..).mp y.property)⟩
  invFun d := ⟨d.val+x,by
    rw [mem_fiber,map_add,LinearMap.mem_ker.mp d.property,zero_add]⟩
  left_inv y := Subtype.ext (sub_add_cancel ..)
  right_inv d := Subtype.ext (add_sub_cancel_right ..)

theorem fiber_count (e : Space t) (hit : (fiber A want e).Nonempty) :
    (fiber A want e).card=2^finrank (ZMod 2) (LinearMap.ker A) := by
  classical
  obtain ⟨x,hx⟩ := hit
  obtain rfl := (mem_fiber ..).mp hx
  rw [←Fintype.card_coe,Fintype.card_congr (translate A want x),
    Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]

theorem accepted_count (allowed : Finset (Space t)) :
    (accepted A want allowed).card=(reachable A want allowed).card*2^finrank (ZMod 2) (LinearMap.ker A) := by
  let labels := reachable A want allowed
  have hits (x : Space h) : (fiber A want (A x-want)).Nonempty := ⟨x,(mem_fiber ..).mpr rfl⟩
  have eq : accepted A want allowed=Finset.univ.filter (fun x=>A x-want∈labels) := by
    ext x
    simp [labels,reachable,hits]
  calc
    _ = ∑ e∈labels,(fiber A want e).card := by
      rw [eq]
      exact (Finset.sum_card_fiberwise_eq_card_filter Finset.univ labels (fun x=>A x-want)).symm
    _ = _ := Finset.sum_const_nat (fun e he=>fiber_count A want e (Finset.mem_filter.mp he).2)

/-- For an odd number of witnesses, the kernel has dimension zero and each
reachable accepted label identifies exactly one accepting configuration. -/
theorem odd_factor {W : Type*} [Fintype W] (allowed : Finset (Space t))
    (decode : ↥(accepted A want allowed)→W) (bijective : Function.Bijective decode)
    (odd : Fintype.card W%2=1) :
    finrank (ZMod 2) (LinearMap.ker A)=0 ∧ (reachable A want allowed).card=Fintype.card W := by
  have size : (accepted A want allowed).card=Fintype.card W := by
    rw [←Fintype.card_coe]
    exact Fintype.card_congr (Equiv.ofBijective decode bijective)
  have factor := accepted_count A want allowed
  rw [size] at factor
  cases dim : finrank (ZMod 2) (LinearMap.ker A) with
  | zero => exact ⟨rfl,by simpa [dim] using factor.symm⟩
  | succ d =>
    rw [dim,pow_succ,←Nat.mul_assoc] at factor
    rw [factor,Nat.mul_mod] at odd
    simp at odd

theorem parsimonious_lower {W : Type*} [Fintype W] (allowed : Finset (Space t))
    (decode : ↥(accepted A want allowed)→W) (bijective : Function.Bijective decode)
    (odd : Fintype.card W%2=1) : Fintype.card W≤allowed.card := by
  rw [←(odd_factor A want allowed decode bijective odd).2]
  exact Finset.card_filter_le _ _

/-- Boolean-word and field-linear presentations compute the same labels. -/
theorem check_word (f : ParityMinimum.Bits h→ParityMinimum.Bits t)
    (hz : f (ParityMinimum.zero h)=ParityMinimum.zero t)
    (ha : ∀x y,f (ParityMinimum.add x y)=ParityMinimum.add (f x) (f y)) (x : ParityMinimum.Bits h) :
    word t (f x)=columnMap (fun i=>f (ParityMinimum.unit i)) (word h x) := by
  rw [←ParityCutRank.syndrome_map,ParityMinimum.of_linear f hz ha]

end PhysicalPnp.ParityWitnessMultiplicity
