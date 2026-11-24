import PhysicalPnp.ClauseSyndromeAvoidRecovery

/-! A public list of columns sends a coefficient support to its XOR signal.
Forbidden sets specify exactly which simultaneous selections are disallowed. -/
namespace PhysicalPnp.ClauseSyndrome.Avoid

open scoped symmDiff
open ClauseLocalAffine (Equation Satisfies)
open Independent (mix)

def row (xs : List (Signal r)) (i : Fin r) : Signal xs.length :=
  Finset.univ.filter fun j=>i∈xs.get j

def equations (xs : List (Signal r)) (t : Signal r) : List (Equation xs.length) :=
  List.ofFn fun i : Fin r=>(row xs i,bit t i)

@[simp] theorem equations_length (xs : List (Signal r)) (t : Signal r) :
    (equations xs t).length=r := by simp [equations]

private theorem reading_row (xs : List (Signal r)) (u : Signal xs.length) (i : Fin r) :
    ParityQueries.reply u (row xs i)=bit (mix xs u) i := by
  induction u using Finset.induction_on with
  | empty => simp [bit]
  | @insert j u fresh ih =>
    have toggle : insert j u={j} ∆ u := by simpa [ClauseWalsh.toggle,fresh] using ClauseWalsh.toggle_eq j u
    rw [toggle,Independent.mix_add,Independent.mix_singleton,ParityQueries.reply_symmDiff,ih,
      ParityQueries.reply_comm ({j} : Signal xs.length),ParityQueries.reply_singleton]
    by_cases h : i∈xs.get j <;> by_cases b : i∈mix xs u <;>
      simp [row,bit,Finset.mem_symmDiff,h,b]

theorem equations_iff (xs : List (Signal r)) (t : Signal r) (u : Signal xs.length) :
    Satisfies (equations xs t) (bit u) ↔ mix xs u=t := by
  have coord (i : Fin r) : ClauseWalsh.parity (row xs i) (bit u)=bit (mix xs u) i := by
    rw [ClauseWalsh.parity_reply,ParityQueries.reply_comm]
    change ParityQueries.reply (ones (bit u)) _=_
    rw [ones_bit,reading_row]
  constructor
  · intro h; ext i
    have f := h (row xs i,bit t i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    change ClauseWalsh.parity (row xs i) (bit u)=bit t i at f
    rw [coord] at f
    simpa [bit] using Bool.eq_iff_iff.mp f
  · intro h e he
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
    change ClauseWalsh.parity (row xs i) (bit u)=bit t i
    rw [coord,h]

def Valid (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) (u : Signal xs.length) :=
  mix xs u=t ∧ Avoids bad u

def count (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) : ℕ :=
  (tally (equations xs t) bad ∅).value

def solve (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    Option (Signal xs.length) := (choose (equations xs t) bad).value

theorem count_eq (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    count xs bad t=Nat.card {u : Signal xs.length // Valid xs bad t u} := by
  let source := words (equations xs t) bad ∅
  have ok (x : Fin xs.length→Bool) : x∈source ↔ Valid xs bad t (ones x) := by
    have ev := equations_iff xs t (ones x)
    simp only [source,mem_words,Finset.empty_subset,true_and,bit_ones,Valid,←ev]
  let e : ↥source ≃ {u : Signal xs.length // Valid xs bad t u} :=
    ⟨fun x=>⟨ones x.val,(ok _).mp x.property⟩,
     fun u=>⟨bit u.val,(ok _).mpr (by simpa only [ones_bit] using u.property)⟩,
     fun _=>Subtype.ext (bit_ones _),fun _=>Subtype.ext (ones_bit _)⟩
  exact (tally_value ..).trans ((by simp : source.card=Nat.card ↥source).trans (Nat.card_congr e))

theorem sound (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r)
    (u : Signal xs.length) (hit : solve xs bad t=some u) : Valid xs bad t u := by
  obtain ⟨fit,avoids⟩ := choose_sound (equations xs t) bad u hit
  exact ⟨(equations_iff ..).mp fit,avoids⟩

theorem complete (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    (solve xs bad t).isSome=true ↔ ∃u,Valid xs bad t u := by
  rw [solve,choose_complete]
  constructor
  · rintro ⟨x,ok,safe⟩
    exact ⟨ones x,(equations_iff ..).mp (by simpa only [bit_ones] using ok),safe⟩
  · rintro ⟨u,ok,safe⟩
    exact ⟨bit u,(equations_iff ..).mpr ok,by simpa only [ones_bit] using safe⟩

theorem positive_iff (xs : List (Signal r)) (bad : List (Signal xs.length)) (t : Signal r) :
    0<count xs bad t ↔ (solve xs bad t).isSome=true := by
  rw [solve,choose_complete,←positive]; rfl

end PhysicalPnp.ClauseSyndrome.Avoid
