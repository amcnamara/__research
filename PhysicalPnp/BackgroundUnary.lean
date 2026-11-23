import PhysicalPnp.BackgroundObserver
import Mathlib.Computability.Halting

/-! One bit per length suffices for the tally version of the ordinary halting problem. -/

namespace PhysicalPnp.BackgroundAdvice

def tally (b : ℕ → Bool) (x : Word) := x.all (!·) && b x.length

inductive TallyState where
  | boot | scan (clean : Bool) | bump (clean : Bool) | answer (clean : Bool)
  deriving Fintype

def tallyReader : Program TallyState Mark where
  start := .boot
  load := id
  code
    | .boot => .advice fun _ => (.right,.inl (.scan true))
    | .scan clean => .work fun _ w => match w with
      | .bit b => ⟨.right,.inl (.bump (clean && !b)),w⟩
      | _ => ⟨.stay,.inl (.answer clean),w⟩
    | .bump clean => .advice fun _ => (.right,.inl (.scan clean))
    | .answer clean => .advice fun tag => (.stay,.inr (clean && match tag with | .bit b => b | _ => false))

private theorem scanned (b : ℕ → Bool) (x : Word) (k : ℕ) (hk : k ≤ x.length) :
    tallyReader.run (fixed b) (tallyReader.initial x) (1+2*k) =
      ⟨k,k+1,.inl (.scan ((x.take k).all (!·))),layout x []⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : k < x.length := by omega
    have cell : layout x [] (k : ℤ) = .bit x[k] := by
      simp [layout,List.getElem?_append_left (show k < (x.map Mark.bit).length by simpa using h),
        List.getElem?_eq_getElem,h]
    rw [show 1+2*(k+1)=(1+2*k)+2 by omega,Program.run_add,ih h.le]
    simp [Program.run,Program.step,Program.stepWith,tallyReader,cell,fixed,advance,Direction.offset,
      Function.update_eq_self]
    rw [List.take_succ_eq_append_getElem h]
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true]

theorem tally_reader_correct (b : ℕ → Bool) (x : Word) :
    (tallyReader.run (fixed b) (tallyReader.initial x) (2*x.length+3)).ctrl = .inr (tally b x) := by
  have endAt : layout x [] (x.length : ℤ) = .delimiter := by
    simp [layout,List.getElem?_append_right (show (x.map Mark.bit).length ≤ x.length by simp)]
  rw [show 2*x.length+3 = (1+2*x.length)+2 by omega,Program.run_add,scanned _ _ _ le_rfl]
  simp [Program.run,Program.step,Program.stepWith,tallyReader,tally,endAt,fixed,advance,Direction.offset]

theorem tally_observable (b : ℕ → Bool) : WithBackground (tally b) :=
  ⟨⟨_,_,tallyReader⟩,b,2*Polynomial.X+3,fun x =>
    ⟨2*x.length+3,by simp,tally_reader_correct b x⟩⟩

private def singletonReader : Program TallyState Mark :=
  {tallyReader with code := fun q => match q with
    | .bump c => .advice fun _ => (.stay,.inl (.scan c))
    | q => tallyReader.code q}

private theorem singleton_scanned (b : Bool) (x : Word) (k : ℕ) (hk : k ≤ x.length) :
    singletonReader.run (finiteWord [b]) (singletonReader.initial x) (1+2*k) =
      ⟨k,1,.inl (.scan ((x.take k).all (!·))),layout x []⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : k < x.length := by omega
    have cell : layout x [] (k : ℤ) = .bit x[k] := by
      simp [layout,List.getElem?_append_left (show k < (x.map Mark.bit).length by simpa using h),
        List.getElem?_eq_getElem,h]
    rw [show 1+2*(k+1)=(1+2*k)+2 by omega,Program.run_add,ih h.le]
    simp [Program.run,Program.step,Program.stepWith,singletonReader,tallyReader,cell,advance,Direction.offset]
    rw [List.take_succ_eq_append_getElem h]
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true]

theorem tally_one_bit_advice (b : ℕ → Bool) :
    ∃ O : Observer, Recognizes O (fun n => finiteWord [b n]) (tally b) := by
  refine ⟨⟨_,_,singletonReader⟩,2*Polynomial.X+3,fun x => ⟨2*x.length+3,by simp,?_⟩⟩
  change (singletonReader.run _ _ _).ctrl = _
  have endAt : layout x [] (x.length : ℤ) = .delimiter := by
    simp [layout,List.getElem?_append_right (show (x.map Mark.bit).length ≤ x.length by simp)]
  rw [show 2*x.length+3 = (1+2*x.length)+2 by omega,Program.run_add,singleton_scanned _ _ _ le_rfl]
  simp [Program.run,Program.step,Program.stepWith,singletonReader,tallyReader,tally,endAt,finiteWord]

/-- The nth bit answers whether program n halts on zero, using Mathlib's ordinary numbering. -/
noncomputable def haltsOnZero (n : ℕ) : Bool := by
  classical exact decide ((Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom)

def unaryCode (c : Nat.Partrec.Code) : Word := (List.range (Encodable.encode c)).map fun _ => false

theorem unaryCode_computable : Computable unaryCode :=
  (Primrec.list_map (Primrec.list_range.comp Primrec.encode) (Primrec.const false).to₂).to_comp

theorem halting_tally_code (c : Nat.Partrec.Code) :
    tally haltsOnZero (unaryCode c) = true ↔ (Nat.Partrec.Code.eval c 0).Dom := by
  simp [tally,haltsOnZero,unaryCode]

theorem halting_tally_undecidable : ¬ ComputablePred (fun x => tally haltsOnZero x = true) := by
  intro h
  obtain ⟨f,hf,eq⟩ := ComputablePred.computable_iff.mp h
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c => f (unaryCode c),hf.comp unaryCode_computable,?_⟩
  funext c
  apply propext
  rw [← halting_tally_code]
  exact Eq.to_iff (congrFun eq (unaryCode c))

theorem undecidable_with_fixed_background :
    WithBackground (tally haltsOnZero) ∧ ¬ ComputablePred (fun x => tally haltsOnZero x = true) :=
  ⟨tally_observable _,halting_tally_undecidable⟩

end PhysicalPnp.BackgroundAdvice
