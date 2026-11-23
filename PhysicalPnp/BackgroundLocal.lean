import PhysicalPnp.BackgroundTravel

/-! The traveling observer's next finite instruction depends on one physical cell. -/

namespace PhysicalPnp.BackgroundAdvice.Travel

open ConeLoader (Instr foldedMove foldPos)

inductive Pulse (Q W : Type) where
  | walk (physical : Direction) (stage : Stage)
  | work (physical : Direction) (z : Instr Q W)
  | advice (physical virtual : Direction) (observed : Tag) (next : Q ⊕ Bool)

def workHere (s : Site W) : Option (Bool × W) := do
  let west ← s.workMarker
  let both ← s.payload
  return (west,if west then both.2 else both.1)

private theorem work_here (a : Medium) (c : Frame Q W) (j : ℤ) :
    workHere (site a c j) = if j=foldPos c.pos then some (decide (c.pos<0),c.tape c.pos) else none := by
  by_cases h : j=foldPos c.pos
  · subst j
    by_cases west : c.pos<0
    · have right : ¬ -c.pos<0 := by omega
      simp [workHere,site,foldPos,west,right,show ¬0<c.pos by omega]
    · simp [workHere,site,foldPos,west]
  · simp [workHere,site,h]

private def auxDir (first : Bool) (z : Tag) : Direction → Direction
  | .stay => .stay
  | .left => if first || decide (z=.start) then .stay else .right
  | .right => if z=.stop then .stay else .left

private theorem aux_move (i : ℕ) (z : Tag) (d : Direction) :
    auxPos i + (auxDir (decide (i=0)) z d).offset = auxPos (advance i z d) := by
  cases i <;> cases z <;> cases d <;> simp [auxDir,auxPos,advance,Direction.offset,sub_eq_add_neg] <;> omega

/-- Finite control. Its arguments contain the two finite control registers and the
single physical cell under the service head. -/
def issue (P : Program Q W) (stage : Stage) (ctrl : Q ⊕ Bool) (s : Site W) : Pulse Q W :=
  match stage with
  | .ready => .walk .stay ((side P ctrl).map Stage.seek |>.getD .ready)
  | .back b =>
    if s.origin then .walk .stay .ready else .walk (if b then .right else .left) (.back b)
  | .seek b =>
    let walk := Pulse.walk (if b then .left else .right) (.seek b)
    match ctrl with
    | .inr _ => walk
    | .inl q => match P.code q with
      | .work f =>
        if b then walk else match workHere s with
          | none => walk
          | some (west,v) =>
            let z := f s.origin v
            .work (foldedMove west s.origin z.move) z
      | .advice f =>
        if b && s.auxMarker then
          let z := f s.tag
          .advice (auxDir s.firstAux s.tag z.1) z.1 s.tag z.2
        else walk

theorem finite_instruction_range [Fintype Q] [Fintype W] (P : Program Q W) :
    (Set.range (fun data : Stage × (Q ⊕ Bool) × Site W => issue P data.1 data.2.1 data.2.2)).Finite :=
  Set.finite_range _

/-- A pulse moves the head by its single elementary direction. A work write also
moves the work marker. An auxiliary pulse moves its marker and preserves the medium. -/
def enact (f : Flight Q W) : Pulse Q W → Flight Q W
  | .walk d s => ⟨f.head+d.offset,s,f.frame⟩
  | .work d z => ⟨f.head+d.offset,.back false,
      ⟨f.frame.pos+z.move.offset,f.frame.cursor,z.next,Function.update f.frame.tape f.frame.pos z.write⟩⟩
  | .advice d v token next => ⟨f.head+d.offset,.back true,
      {f.frame with cursor := advance f.frame.cursor token v,ctrl := next}⟩

/-- A physical tick factors through a fixed finite table reading only its present site.
The integer coordinates in the execution record locate the markers in the specification. -/
theorem tick_from_one_site (P : Program Q W) (a : Medium) (f : Flight Q W) :
    tick P a f = enact f (issue P f.stage f.frame.ctrl (site a f.frame f.head)) := by
  rcases f with ⟨j,stage,c⟩
  cases stage with
  | ready =>
    cases h : side P c.ctrl <;> simp [tick,issue,enact,h,Direction.offset,sub_eq_add_neg]
  | back b =>
    cases b <;> by_cases eq : j=0 <;> simp [tick,issue,enact,site,eq,Direction.offset,sub_eq_add_neg]
  | seek b =>
    cases hc : c.ctrl with
    | inr z =>
      cases b <;> simp [tick,issue,enact,side,hc,Direction.offset,sub_eq_add_neg]
    | inl q =>
      cases hg : P.code q with
      | work op =>
        cases b
        · by_cases atHead : j=foldPos c.pos
          · subst j
            have d := (ConeLoader.folded_move c.pos (decide (c.pos<0)) (fun _ => rfl)
              (op (decide (c.pos=0)) (c.tape c.pos)).move).1
            simp [tick,issue,enact,work_here,side,hc,hg,marked,show ∀ a (c : Frame Q W) j, (site a c j).origin = decide (j=0) from fun _ _ _ => rfl,ConeLoader.zero_flag,
              Program.step,Program.stepWith,d]
          · simp [tick,issue,enact,work_here,side,hc,hg,marked,atHead,Direction.offset,sub_eq_add_neg]
        · simp [tick,issue,enact,side,hc,hg,Direction.offset,sub_eq_add_neg]
      | advice op =>
        cases b
        · simp [tick,issue,enact,side,hc,hg,Direction.offset,sub_eq_add_neg]
        · by_cases atHead : j=auxPos c.cursor
          · subst j
            have neg : auxPos c.cursor < 0 := by dsimp [auxPos]; omega
            have addr : (-auxPos c.cursor-1).toNat = c.cursor := by dsimp [auxPos]; omega
            have first : (auxPos c.cursor= -1) = (c.cursor=0) := propext (by dsimp [auxPos]; omega)
            simp [tick,issue,enact,side,hc,hg,marked,site,neg,addr,first,Program.step,Program.stepWith,aux_move]
          · simp [tick,issue,enact,side,hc,hg,marked,site,atHead,Direction.offset,sub_eq_add_neg]

theorem unit_speed (P : Program Q W) (a : Medium) (f : Flight Q W) :
    f.head-1 ≤ (tick P a f).head ∧ (tick P a f).head ≤ f.head+1 := by
  rw [tick_from_one_site]
  generalize issue _ _ _ _ = z
  have offset (d : Direction) : -1 ≤ d.offset ∧ d.offset ≤ 1 := by cases d <;> decide
  cases z with
  | walk d s | work d _ | advice d _ _ _ =>
    have := offset d
    change f.head-1 ≤ f.head+d.offset ∧ f.head+d.offset ≤ f.head+1
    omega

/-- A mutable payload or cursor mark away from the head and its two neighbors is
unchanged. Together with finite control and the speed bound this rules out remote writes. -/
theorem distant_unchanged (P : Program Q W) (a : Medium) (f : Flight Q W) (j : ℤ)
    (far : j < f.head-1 ∨ f.head+1 < j) : site a (tick P a f).frame j = site a f.frame j := by
  have speed := unit_speed P a f
  rcases f with ⟨p,stage,c⟩
  change j < p-1 ∨ p+1 < j at far
  cases stage with
  | ready => cases h : side P c.ctrl <;> simp [tick,h]
  | back b => by_cases h : p=0 <;> simp [tick,h]
  | seek b =>
    by_cases hit : side P c.ctrl = some b ∧ p=marked b c
    · have nextPos : (tick P a ⟨p,.seek b,c⟩).head = marked b (P.step a c) := by simp [tick,hit]
      rw [nextPos] at speed
      have old : j ≠ marked b c := by rw [← hit.2]; omega
      have new : j ≠ marked b (P.step a c) := by
        change p-1 ≤ _ ∧ _ ≤ p+1 at speed
        omega
      simp only [tick,hit,if_true]
      cases hc : c.ctrl with
      | inr done => simp [Program.step,Program.stepWith,hc]
      | inl q =>
        cases hg : P.code q with
        | work op =>
          obtain rfl : false=b := Option.some.inj ((show side P c.ctrl = some false by simp [side,hc,hg]).symm.trans hit.1)
          change j ≠ foldPos c.pos at old
          simp only [marked,if_false,Bool.false_eq_true,Program.step,Program.stepWith,hc,hg] at new
          by_cases neg : j<0
          · simp [site,Program.step,Program.stepWith,hc,hg,old,new,neg]
          · have east : j≠c.pos := by intro eq; apply old; simp [← eq,foldPos,neg]
            have west : -j≠c.pos := by
              intro eq
              apply old
              rw [← eq]
              simp [foldPos]; split_ifs <;> omega
            simp [site,Program.step,Program.stepWith,hc,hg,old,new,Function.update_of_ne east,
              Function.update_of_ne west]
        | advice op =>
          obtain rfl : true=b := Option.some.inj ((show side P c.ctrl = some true by simp [side,hc,hg]).symm.trans hit.1)
          change j ≠ auxPos c.cursor at old
          simp only [marked,if_true,Program.step,Program.stepWith,hc,hg] at new
          simp [site,Program.step,Program.stepWith,hc,hg,old,new]
    · simp [tick,hit]

end PhysicalPnp.BackgroundAdvice.Travel
