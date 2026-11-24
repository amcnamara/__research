import PhysicalPnp.FixedSearchParityWitness
import PhysicalPnp.FixedSearchClockedDescription

/-! A native prediction on all false-pin extensions of the chain lifts to
one program index and one shared polynomial clock for the checked search. -/
namespace PhysicalPnp.FixedSearch.ParityWitness

open Std.Sat
open QuantumRawParity (Bits)
open private eval_grows from PhysicalPnp.BackgroundAdvice

def pinnedQuery (x : Bits n) (i : Fin (n+1)) (prior : List (Fin (n+1) × Bool)) :=
  HistoryCNF.serialize (pin (prior.map (fun l => [l]) ++ core x) i false)

private def packedValue (x : Bits n) (j : Fin (List.range (n+1)).length) : Bool :=
  witness x ⟨j.val,by simpa using j.isLt⟩

private theorem packed_valid (x : Bits n) : (Padded.dense (core x)).eval (packedValue x) = true := by
  rw [Padded.dense,CNF.eval_relabel]
  exact (forced x _).mpr rfl

private theorem packed_spelling (x : Bits n) : List.ofFn (packedValue x) = List.ofFn (witness x) := by
  rw [List.ofFn_eq_map,List.ofFn_eq_map,coordinates,List.map_map]
  rfl

private theorem issued (x : Bits n) (is : List (Fin (n+1))) (prior : List (Fin (n+1) × Bool))
    (z : Word × Bool)
    (used : z ∈ Disagreement.questions (packedValue x)
      (Padded.dense (prior.map (fun l => [l]) ++ core x)) (is.map Padded.coordinate)) :
    ∃i earlier,z = (pinnedQuery x i earlier,!(witness x i)) := by
  induction is generalizing prior with
  | nil => simp [Disagreement.questions] at used
  | cons i is ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact ⟨i,prior,Prod.ext (dense_pin _ _ _) rfl⟩
    · exact ih ((i,witness x i)::prior) later

/-- Lower-level reader specification. The stated reply is only needed
on the family, and earlier pins may be arbitrary. -/
def Predicts (M : Machine) (p : Polynomial ℕ) : Prop :=
  ∀(n : ℕ) (x : Bits n) (i : Fin (n+1)) (prior : List (Fin (n+1) × Bool)),
    let q := pinnedQuery x i prior
    (M.run (M.initial q []) (p.eval q.length)).control = .halt (!(witness x i))

theorem trial_of_predicts (good : Predicts M p) (x : Bits n) (u : ℕ)
    (late : (deadline M p).eval (file x).length ≤ u) :
    trial (Program.answer (Program.source M) u) (file x) = some (List.ofFn (witness x)) := by
  let F := Padded.dense (core x)
  let ids := List.finRange (List.range (n+1)).length
  let ask := Program.answer (Program.source M) u
  let v := packedValue x
  have cap := input_bound _ _ (parsed x)
  rw [deadline_eval] at late
  have agree (z : Word × Bool) (hz : z ∈ Disagreement.questions v F ids) : ask z.1 = z.2 := by
    have size := Disagreement.question_bound v F ids z hz
    have raw : z.1.length ≤ querySize (file x).length := size.trans (by simpa [F,ids] using cap)
    have when_ : p.eval z.1.length ≤ u :=
      (eval_grows p raw).trans ((Nat.le_add_left _ (index M)).trans late)
    have hz' := hz
    change z ∈ Disagreement.questions (packedValue x) (Padded.dense (core x))
      (List.finRange (List.range (n+1)).length) at hz'
    rw [coordinates] at hz'
    obtain ⟨i,prior,rfl⟩ := issued x (List.finRange (n+1)) [] z hz'
    simpa only [ask,Program.decode_spelling] using Program.simulate_halt M _ when_ (good n x i prior)
  have bits := (Disagreement.path_iff ask v F ids).mpr agree
  change (choose ask F ids).bits = (List.finRange (List.range (n+1)).length).map v at bits
  rw [←List.ofFn_eq_map] at bits
  rw [trial,parsed]
  change (if F.eval (assignment (choose ask F ids).bits) then some (choose ask F ids).bits else none) = _
  rw [bits,assignment_full,packed_valid,if_pos rfl,packed_spelling]

/-- At every public cutoff one word, with this single guest index
and its encoded timeout, returns the unique witness for every chain below it. -/
theorem shared_of_predicts (good : Predicts M p) (N : ℕ) :
    let u := (deadline M p).eval N
    let c := ClockedDescription.code (index M) u
    2^c.length ≤ (u+1)^2 ∧ ∀(n : ℕ) (x : Bits n),(file x).length ≤ N →
      ClockedDescription.decode c (file x) = some (List.ofFn (witness x)) := by
  let u := (deadline M p).eval N
  have listed : index M ≤ u := by simp [u,deadline_eval]
  refine ⟨ClockedDescription.cost _ _ listed,fun n x short => ?_⟩
  rw [ClockedDescription.read_code _ _ listed,catalog_index]
  exact trial_of_predicts good x u (eval_grows _ short)

end PhysicalPnp.FixedSearch.ParityWitness
