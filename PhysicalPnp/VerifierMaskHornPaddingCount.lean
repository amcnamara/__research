import PhysicalPnp.VerifierMaskHornPadding
import PhysicalPnp.VerifierMaskHornGraphExcess

/-! For any fixed satisfying assignment, each added tautology has two true
occurrences and therefore three nonempty choices of flags. This argument
also works when some padded names coincide. -/
namespace PhysicalPnp.VerifierMaskHornPadding

open Std.Sat
open VerifierMaskRigidity (truth)
open private numeral from PhysicalPnp.FixedSearchLast
open private product_excess from PhysicalPnp.VerifierMaskHornGraphExcess

theorem block_count (i : ℕ) (a : ℕ→Bool) : (block i).countP (truth a)=2 := by
  cases h : a i <;> simp [block,truth,h]

theorem factors (ns : List ℕ) (a : ℕ→Bool) :
    ((ns.map block).map (fun c=>2^c.countP (truth a)-1)).prod=3^ns.length := by
  induction ns with
  | nil=>rfl
  | cons i ns ih=>
    simp only [List.map_cons,List.prod_cons,block_count,ih,List.length_cons,pow_succ]
    exact Nat.mul_comm 3 _

/-- Allow arbitrary repeated indices in the physical-mask calculation. -/
theorem many_list (ns : List ℕ) (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    3^ns.length≤Nat.card (VerifierProjectionLine.Fiber
      (records (ns.map (fun i=>block i.bits)) ++ x) true) := by
  obtain ⟨F,parsed,a,sat⟩:=(HistoryCNF.binarySATLanguage_correct x).1 yes
  have raw : HistoryCNF.parse (records (ns.map (fun i=>block i.bits)) ++ x)=some (ns.map block ++ F) := by
    simp [parse_records,parsed,BinarySATRaw.meaning,List.map_map,Function.comp_def,block,BinarySATRaw.value,numeral]
  have bound:=VerifierMaskRigidity.product_bound _ _ raw a
  rw [List.map_append,List.prod_append,factors] at bound
  have useful:=product_excess F a sat
  have positive:=Nat.two_pow_pos (VerifierMaskHornGraph.excess F a)
  calc
    3^ns.length=3^ns.length*1 := (Nat.mul_one _).symm
    _≤_ := Nat.mul_le_mul_left _ (by omega)
    _≤_ := bound

theorem many (r : ℕ) (x : Word) (yes : HistoryCNF.binarySATLanguage x=true) :
    3^r≤Nat.card (VerifierProjectionLine.Fiber (pad r x) true) := by
  simpa [pad,prefix_eq,rawRows] using many_list (List.range r) x yes

end PhysicalPnp.VerifierMaskHornPadding
