import PhysicalPnp.ClauseSyndromeAvoidCount

/-! Search to decision for an affine system with forbidden all-ones sets.
A positive count is maintained through one extra conditional count per bit. -/
namespace PhysicalPnp.ClauseSyndrome.Avoid

open ClauseLocalAffine (Bits Equation Satisfies)

structure Job (α : Type) where
  value : α
  fits : ℕ
  work : ℕ

def fix (es : List (Equation k)) (i : Fin k) (b : Bool) : List (Equation k) := ({i},b)::es

@[simp] theorem fix_sat (es : List (Equation k)) (i : Fin k) (b : Bool) (x : Bits k) :
    Satisfies (fix es i b) x ↔ x i=b ∧ Satisfies es x := by
  simp [fix,Satisfies,ClauseLocalAffine.holds]

def mark (u : Signal k) (i : Fin k) (b : Bool) := if b then insert i u else u.erase i

def walk (bad : List (Signal k)) : List (Fin k) → List (Equation k) → Job (Signal k)
  | [],_ => ⟨∅,0,1⟩
  | i::is,es =>
    let no := tally (fix es i false) bad ∅
    let b := no.value==0
    let tail := walk bad is (fix es i b)
    ⟨mark tail.value i b,no.fits+tail.fits,no.work+tail.work+8*(k+1)⟩

private theorem viable (es : List (Equation k)) (bad : List (Signal k)) (i : Fin k)
    (pos : 0<(tally es bad ∅).value) :
    0<(tally (fix es i ((tally (fix es i false) bad ∅).value==0)) bad ∅).value := by
  by_cases low : (tally (fix es i false) bad ∅).value=0
  · simp only [low,beq_self_eq_true,positive]
    obtain ⟨x,ok,hx⟩ := (positive ..).mp pos
    refine ⟨x,(fix_sat ..).mpr ⟨?_,ok⟩,hx⟩
    cases h:x i
    · have can := (positive (fix es i false) bad).mpr ⟨x,(fix_sat ..).mpr ⟨h,ok⟩,hx⟩
      omega
    · rfl
  · have h : ((tally (fix es i false) bad ∅).value==0)=false := Bool.eq_false_iff.mpr (by simpa using low)
    rw [h]; exact Nat.pos_of_ne_zero low

theorem walk_sound (bad : List (Signal k)) (ids : List (Fin k)) (es : List (Equation k))
    (pos : 0<(tally es bad ∅).value) :
    ∃x, Satisfies es x ∧ Avoids bad (ones x) ∧
      ∀i∈ids, (i∈(walk bad ids es).value ↔ x i=true) := by
  induction ids generalizing es with
  | nil =>
    obtain ⟨x,ok,hx⟩ := (positive ..).mp pos
    exact ⟨x,ok,hx,by simp⟩
  | cons i is ih =>
    let b := (tally (fix es i false) bad ∅).value==0
    obtain ⟨x,hx,avoids,agree⟩ := ih (fix es i b) (viable es bad i pos)
    obtain ⟨at_i,ok⟩ := (fix_sat ..).mp hx
    refine ⟨x,ok,avoids,?_⟩
    intro j mem
    change j∈mark (walk bad is (fix es i b)).value i b ↔ x j=true
    by_cases same : j=i
    · subst j; cases h:b <;> simp [mark,h,at_i]
    · have later := List.mem_of_ne_of_mem same mem
      cases h:b <;> simpa [mark,h,same] using (agree j later)

def choose (es : List (Equation k)) (bad : List (Signal k)) : Job (Option (Signal k)) :=
  let test := tally es bad ∅
  if test.value=0 then ⟨none,test.fits,test.work+k+2⟩ else
    let tail := walk bad (List.finRange k) es
    ⟨some tail.value,test.fits+tail.fits,test.work+tail.work+4*(k+1)⟩

theorem choose_sound (es : List (Equation k)) (bad : List (Signal k)) (u : Signal k)
    (hit : (choose es bad).value=some u) : Satisfies es (bit u) ∧ Avoids bad u := by
  unfold choose at hit
  dsimp only at hit
  split at hit
  · contradiction
  · rename_i good
    obtain rfl := (Option.some.inj hit).symm
    obtain ⟨x,sat,legal,agree⟩ := walk_sound bad (List.finRange k) es (Nat.pos_of_ne_zero good)
    have same : (walk bad (List.finRange k) es).value=ones x :=
      Finset.ext fun i=>(agree i (List.mem_finRange _)).trans (mem_ones ..).symm
    simpa [same] using And.intro sat legal

theorem choose_complete (es : List (Equation k)) (bad : List (Signal k)) :
    (choose es bad).value.isSome=true ↔ ∃x,Satisfies es x ∧ Avoids bad (ones x) := by
  rw [←positive]
  unfold choose
  dsimp only
  split <;> simp_all [Nat.pos_iff_ne_zero]

theorem walk_fits (bad : List (Signal k)) (ids : List (Fin k)) (es : List (Equation k)) :
    (walk bad ids es).fits=ids.length*2^bad.length := by
  induction ids generalizing es with
  | nil => simp [walk]
  | cons i is ih => simp [walk,tally_fits,ih,Nat.add_mul,Nat.add_comm]

theorem choose_fits (es : List (Equation k)) (bad : List (Signal k)) :
    (choose es bad).fits≤(k+1)*2^bad.length := by
  unfold choose
  dsimp only
  split <;> simp [tally_fits,walk_fits,Nat.add_mul]
  omega

end PhysicalPnp.ClauseSyndrome.Avoid
