import PhysicalPnp.FixedSearchClockedDescription

/-! The same unique assignment can be incompressible for any chosen
decoder that lacks the public file and have a logarithmic description
for the fixed clocked guest that receives it. -/
namespace PhysicalPnp.FixedSearch.ClockedDescription

open OracleCantorCode (rank unrank)
open private rank_upper from PhysicalPnp.FixedSearchClockedDescription

/-- Some d-bit word needs at least d bits for any preselected standalone
decoder, even one with unlimited time and no computability requirement. -/
theorem standalone (d : ℕ) (read : Word → Option (Fin d → Bool)) :
    ∃v,∀c,read c=some v → d≤c.length := by
  classical
  by_contra! short
  choose name good small using short
  have positive := Nat.two_pow_pos d
  let label (v : Fin d → Bool) : Fin (2^d-1) :=
    ⟨rank (name v),by
      have low := rank_upper (name v)
      have high := Nat.pow_le_pow_right (by decide : 0<2) (show (name v).length+1≤d by exact small v)
      omega⟩
  have inj : Function.Injective label := by
    intro a b h
    have codes : name a=name b := by
      have ranks : rank (name a)=rank (name b) := congrArg Fin.val h
      simpa only [OracleCantorCode.unrank_rank] using congrArg unrank ranks
    exact Option.some.inj ((good a).symm.trans (codes ▸ good b))
  have impossible := Fintype.card_le_of_injective label inj
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at impossible
  omega

/-- Any clocked description that succeeds on the signed-unit family
returns its unique assignment in the original coordinate order. -/
theorem padded_output (t : ℕ) (a : Fin d) (v : Fin d → Bool) {c w : Word}
    (reported : decode c (Padded.file t a v)=some w) : w=List.ofFn v := by
  let i := (rank c).unpair.1
  let u := (rank c).unpair.2
  change (if i≤u then trial (Program.answer (catalog i) u) (Padded.file t a v) else none)=some w at reported
  split at reported
  next =>
    obtain ⟨p,parsed,len,valid⟩ := sound _ reported
    rw [Padded.parsed] at parsed
    cases parsed
    have dense : (Padded.formula t a v).eval (assignment w ∘ Padded.coordinate)=true := by
      simpa [Padded.dense,Std.Sat.CNF.eval_relabel] using valid
    have fixed := (Padded.forced t a v _).mp dense
    apply List.ext_getElem
    · simpa using len
    · intro j hj hv
      let index : Fin d := ⟨j,by simpa using hv⟩
      have val := congrFun fixed index
      simpa [index,Padded.coordinate,assignment,List.getElem?_eq_getElem hj] using val
  next => contradiction

/-- On one and the same polynomial-length raw file, the standalone lower
bound coexists with a short clocked witness description using the file. -/
theorem same_assignment : ∃ k : ℕ, ∀ d (pos : 0<d) (read : Word → Option (Fin d → Bool)),
    ∃v : Fin d → Bool, let a : Fin d := ⟨0,pos⟩; let x := Padded.file 0 a v
    x.length≤1+(2*d.size+3)*(2*d) ∧ (∀z,(Padded.formula 0 a v).eval z=true ↔ z=v) ∧
    (∀c,read c=some v → d≤c.length) ∧
    ∃c : Word,c.length≤k*(x.length+1).size ∧ decode c x=some (List.ofFn v) := by
  obtain ⟨k,short⟩ := padded_cover
  refine ⟨k,fun d pos read=>?_⟩
  let a : Fin d := ⟨0,pos⟩
  obtain ⟨v,hard⟩ := standalone d read
  obtain ⟨c,small,hit⟩ := short d 0 a v
  refine ⟨v,by simpa using (Padded.file_length 0 a rfl v).2,Padded.forced 0 a v,hard,c,small,?_⟩
  obtain ⟨w,reported⟩ := Option.isSome_iff_exists.mp hit
  rw [reported,padded_output 0 a v reported]

end PhysicalPnp.FixedSearch.ClockedDescription
