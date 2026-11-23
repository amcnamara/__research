import PhysicalPnp.BackgroundPacket
import PhysicalPnp.BackgroundLocal
import PhysicalPnp.BackgroundNative
import PhysicalPnp.UnaryClock

/-! Equivalence of a fixed sequential binary background and polynomial per-length advice. -/

namespace PhysicalPnp.BackgroundAdvice

open ConeLoader

inductive Phase (Q : Type) where
  | scan | skip | rewind | run (q : Q)
  deriving Fintype

private def lifted : Q ⊕ Bool → Phase Q ⊕ Bool := Sum.map Phase.run id

private def clamp (t : Tag) (d : Direction) : Direction :=
  match t,d with
  | .start,.left | .stop,.right => .stay
  | _,d => d

private def loader (P : Program Q W) : Program (Phase Q) (Mark × W) where
  start := .scan
  load m := (m,P.load m)
  code
    | .scan => .work fun _ w => match w.1 with
      | .bit _ => ⟨.right,.inl .skip,w⟩
      | _ => ⟨.stay,.inl .rewind,w⟩
    | .skip => .advice fun z => (.right,.inl (if z=.stop then .scan else .skip))
    | .rewind => .work fun home w =>
      if home then ⟨.stay,.inl (.run P.start),w⟩ else ⟨.left,.inl .rewind,w⟩
    | .run q => match P.code q with
      | .work f => .work fun home w => let z := f home w.2; ⟨z.move,lifted z.next,(w.1,z.write)⟩
      | .advice f => .advice fun tag => let z := f tag; (clamp tag z.1,lifted z.2)

private theorem left_safe (P : Program Q W) (a : ℕ → Word) (c : Frame (Phase Q) (Mark × W)) :
    LeftSafe (loader P) (slots a) c := by
  rintro q g _ eq left
  by_contra! zero
  have start : slots a 0 = .start := in_slot a 0 0 (by omega)
  cases q with
  | scan | rewind => contradiction
  | skip => cases eq; contradiction
  | run q =>
    cases h : P.code q <;> simp [loader,h] at eq
    rename_i f
    subst g
    have atZero : c.cursor = 0 := by omega
    simp only [atZero,start] at left
    generalize (f Tag.start).1 = d at left
    cases d <;> contradiction

private theorem binary_run (P : Program Q W) (a : Medium) (c : Frame Q W) (t : ℕ)
    (safe : ∀ v, LeftSafe P a v) :
    ∃ u ≤ 4*t, (binary P).run (fixed (bits a)) (coded c) u = coded (freeRun P a c t) := by
  induction t with
  | zero => exact ⟨0,by simp,rfl⟩
  | succ t ih =>
    obtain ⟨u,hu,eq⟩ := ih
    obtain ⟨k,hk,one⟩ := binary_step P a (freeRun P a c t) (safe _)
    exact ⟨u+k,by omega,by rw [Program.run_add,eq,one,freeRun]⟩

private def prepared (P : Program Q W) (x : Word) (p k : ℕ) (q : Phase Q) :
    Frame (Phase Q) (Mark × W) :=
  ⟨p,k,.inl q,(loader P).load ∘ layout x []⟩

private theorem original_bit (x : Word) (n : ℕ) (h : n < x.length) :
    layout x [] (n : ℤ) = .bit x[n] := by
  simp [layout, List.getElem?_append_left (show n < (x.map Mark.bit).length by simpa using h),
    List.getElem?_eq_getElem,h]

private theorem original_end (x : Word) : layout x [] (x.length : ℤ) = .delimiter := by
  simp [layout,List.getElem?_append_right (show (x.map Mark.bit).length ≤ x.length by simp)]

private theorem packet_skip (P : Program Q W) (x : Word) (a : ℕ → Word) (n p : ℕ)
    (i r : ℕ) (len : i+r = (a n).length+1) :
    freeRun (loader P) (slots a) (prepared P x p (base a n+i) .skip) (r+1) =
      prepared P x p (base a (n+1)) .scan := by
  induction r generalizing i with
  | zero =>
    have endAt : i = (a n).length+1 := by omega
    subst i
    simp [freeRun,Program.stepWith,loader,prepared,in_slot,finiteWord,freeMove,base,Nat.add_assoc]
  | succ r ih =>
    have inside : i < (a n).length+1 := by omega
    have notStop : finiteWord (a n) i ≠ .stop := by
      cases i with
      | zero => intro eq; cases eq
      | succ i => simp [finiteWord,List.getElem?_eq_getElem,show i < (a n).length by omega]
    have one : freeRun (loader P) (slots a) (prepared P x p (base a n+i) .skip) 1 =
        prepared P x p (base a n+(i+1)) .skip := by
      simp [freeRun,Program.stepWith,loader,prepared,in_slot _ _ _ inside.le,notStop,freeMove,Nat.add_assoc]
    rw [show r+1+1 = 1+(r+1) by omega,free_add,one,ih (i+1) (by omega)]

private theorem scan_prefix (P : Program Q W) (x : Word) (a : ℕ → Word) (n : ℕ) (h : n ≤ x.length) :
    freeRun (loader P) (slots a) ((loader P).initial x) (n+base a n) =
      prepared P x n (base a n) .scan := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have bit := original_bit x n (by omega)
    have one : freeRun (loader P) (slots a) (prepared P x n (base a n) .scan) 1 =
        prepared P x (n+1) (base a n) .skip := by
      simp [freeRun,Program.stepWith,prepared,loader,bit,Direction.offset]
    have skips := packet_skip P x a n (n+1) 0 ((a n).length+1) (by omega)
    rw [show n+1+base a (n+1) = (n+base a n) + (1+((a n).length+1+1)) by rw [base]; omega,
      free_add,ih (by omega),free_add,one]
    simpa using skips

private theorem rewind (P : Program Q W) (x : Word) (a : Medium) (k p : ℕ) :
    freeRun (loader P) a (prepared P x p k .rewind) (p+1) =
      prepared P x 0 k (.run P.start) := by
  induction p with
  | zero => simp [freeRun,Program.stepWith,loader,prepared,Direction.offset]
  | succ p ih =>
    rw [show p+1+1 = 1+(p+1) by omega,free_add]
    have one : freeRun (loader P) a (prepared P x (p+1) k .rewind) 1 = prepared P x p k .rewind := by
      have nz : (p:ℤ)+1 ≠ 0 := by omega
      simp [freeRun,Program.stepWith,prepared,loader,Direction.offset,nz]
    rw [one,ih]

private def liveFrame (_P : Program Q W) (x : Word) (s : ℕ) (c : Frame Q W) :
    Frame (Phase Q) (Mark × W) :=
  ⟨c.pos,s+c.cursor,lifted c.ctrl,fun i => (layout x [] i,c.tape i)⟩

private theorem ready (P : Program Q W) (x : Word) (a : ℕ → Word) :
    freeRun (loader P) (slots a) ((loader P).initial x) (2*x.length+2+base a x.length) =
      liveFrame P x (base a x.length) (P.initial x) := by
  let n := x.length
  have endStep : freeRun (loader P) (slots a) (prepared P x n (base a n) .scan) 1 =
      prepared P x n (base a n) .rewind := by
    simp [freeRun,Program.stepWith,prepared,loader,n,original_end,Direction.offset]
  rw [show 2*x.length+2+base a x.length = (n+base a n)+(1+(n+1)) by dsimp [n]; omega,
    free_add,scan_prefix _ _ _ _ (by rfl),free_add,endStep,rewind]
  rfl

private theorem within_word (P : Program Q W) (w x : Word) (t : ℕ) :
    (P.run (finiteWord w) (P.initial x) t).cursor ≤ w.length+1 := by
  induction t with
  | zero => simp [Program.run,Program.initial]
  | succ t ih =>
    rw [Program.run,Program.step,Program.stepWith]
    split
    · exact ih
    · split
      · exact ih
      · dsimp only
        rename_i act h
        generalize (P.run (finiteWord w) (P.initial x) t).cursor = i at *
        generalize (act (finiteWord w i)).1 = d
        by_cases eq : i = w.length+1
        · subst i; cases d <;> simp [advance,finiteWord]
        · cases d <;> simp only [advance] <;> (try split_ifs) <;> omega

private theorem translated (a : ℕ → Word) (n i : ℕ) (hi : i ≤ (a n).length+1) (d : Direction) :
    freeMove (base a n+i) (slots a (base a n+i)) (clamp (slots a (base a n+i)) d) =
      base a n + advance i (finiteWord (a n) i) d := by
  rw [in_slot _ _ _ hi]
  cases i with
  | zero => cases d <;> simp [finiteWord,clamp,freeMove,advance]
  | succ i =>
    cases z : finiteWord (a n) (i+1) <;> cases d <;> simp [clamp,freeMove,advance] <;> omega

private theorem live_step (P : Program Q W) (x : Word) (a : ℕ → Word) (n : ℕ) (c : Frame Q W)
    (hi : c.cursor ≤ (a n).length+1) :
    (loader P).stepWith freeMove (slots a) (liveFrame P x (base a n) c) =
      liveFrame P x (base a n) (P.step (finiteWord (a n)) c) := by
  rcases c with ⟨p,i,k,tape⟩
  cases k with
  | inr b => rfl
  | inl q =>
    cases h : P.code q with
    | work f =>
      simp [Program.step,Program.stepWith,liveFrame,loader,lifted,h]
      funext j
      by_cases eq : j=p
      · subst j; simp
      · simp [eq,Function.update_of_ne]
    | advice f =>
      simp only [Program.step,Program.stepWith,liveFrame,loader,lifted,Sum.map_inl,h]
      rw [show f (slots a (base a n+i)) = f (finiteWord (a n) i) from congrArg f (in_slot _ _ _ hi)]
      rw [translated _ _ _ hi]

private theorem live_run (P : Program Q W) (x : Word) (a : ℕ → Word) (n t : ℕ) :
    freeRun (loader P) (slots a) (liveFrame P x (base a n) (P.initial x)) t =
      liveFrame P x (base a n) (P.run (finiteWord (a n)) (P.initial x) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [freeRun,ih,Program.run,live_step _ _ _ _ _ (within_word _ _ _ _)]

private theorem eval_grows (s : Polynomial ℕ) : Monotone (fun n => s.eval n) := by
  induction s using Polynomial.induction_on' with
  | add p q hp hq => intro n m h; simpa using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro n m h
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h _)

theorem base_bound (a : ℕ → Word) (s : Polynomial ℕ) (bounded : ∀ n, (a n).length ≤ s.eval n) (n : ℕ) :
    base a n ≤ n*(s.eval n+2) := by
  induction n with
  | zero => simp [base]
  | succ n ih =>
    have growth : s.eval n ≤ s.eval (n+1) := eval_grows s (Nat.le_succ n)
    have old : n*(s.eval n+2) ≤ n*(s.eval (n+1)+2) := Nat.mul_le_mul_left n (Nat.add_le_add_right growth 2)
    rw [base,Nat.succ_mul]
    have := bounded n
    omega

def packingObserver (O : Observer) : Observer := by
  letI := O.finiteQ
  letI := O.finiteW
  exact ⟨_,_,binary (loader O.program)⟩

theorem packed_recognizes (O : Observer) (a : ℕ → Word) (s : Polynomial ℕ)
    (bound : ∀ n, (a n).length ≤ s.eval n)
    (recognized : Recognizes O (fun n => finiteWord (a n)) L) :
    Recognizes (packingObserver O) (fun _ => fixed (bits (slots a))) L := by
  obtain ⟨p,works⟩ := recognized
  let P := O.program
  let native := binary (loader P)
  refine ⟨1+4*(2*Polynomial.X+2+Polynomial.X*(s+2)+p),?_⟩
  intro x
  obtain ⟨t,ht,answer⟩ := works x
  have once : native.run (fixed (bits (slots a))) (native.initial x) 1 = coded ((loader P).initial x) := rfl
  have ⟨u,hu,steps⟩ := binary_run (loader P) (slots a) ((loader P).initial x)
    ((2*x.length+2+base a x.length)+t) (left_safe P a)
  refine ⟨1+u,?_,?_⟩
  · have cost := base_bound a s bound x.length
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_one,
      Polynomial.eval_ofNat]
    omega
  · change (native.run _ (native.initial x) (1+u)).ctrl = _
    rw [Program.run_add,once]
    change ((binary (loader P)).run _ _ u).ctrl = _
    rw [steps,free_add,ready,live_run]
    change (Sum.map BinaryState.main id (lifted (P.run _ _ t).ctrl)) = _
    change (P.run _ _ t).ctrl = _ at answer
    rw [answer]
    rfl

theorem advice_to_fixed {L : Language} (h : WithAdvice L) : WithBackground L := by
  obtain ⟨O,a,s,bound,recognized⟩ := h
  exact ⟨packingObserver O,bits (slots a),packed_recognizes O a s bound recognized⟩

theorem background_iff_advice (L : Language) : WithBackground L ↔ WithAdvice L :=
  ⟨fixed_to_advice,advice_to_fixed⟩

/-- Physical time includes every connecting trip and the return of the answer to the
origin. The auxiliary layout is a fixed ray with one immutable bit per data square. -/
def OnLine (L : Language) : Prop :=
  ∃ (O : Observer) (b : ℕ → Bool), Travel.Observes O (fun _ => fixed b) L

theorem physical_iff_advice (L : Language) : OnLine L ↔ WithAdvice L := by
  rw [← background_iff_advice]
  constructor <;> rintro ⟨O,b,h⟩
  · exact ⟨O,b,(Travel.observes_iff ..).mp h⟩
  · exact ⟨O,b,(Travel.observes_iff ..).mpr h⟩

/-- Charging the same physical trips to a separately supplied finite advice tape gives
the identical language class. -/
theorem physical_iff_physical_advice (L : Language) :
    OnLine L ↔ ∃ (O : Observer) (a : ℕ → Word) (s : Polynomial ℕ),
      (∀ n, (a n).length ≤ s.eval n) ∧ Travel.Observes O (fun n => finiteWord (a n)) L := by
  rw [physical_iff_advice]
  constructor <;> rintro ⟨O,a,s,bound,h⟩
  · exact ⟨O,a,s,bound,(Travel.observes_iff ..).mpr h⟩
  · exact ⟨O,a,s,bound,(Travel.observes_iff ..).mp h⟩

/-- Padding a length-n prefix to this width makes consecutive packet sizes telescope.
The width is at least the original polynomial observation deadline. -/
def regularWidth (p : Polynomial ℕ) (n : ℕ) := (n+1)*p.eval (n+1) - n*p.eval n

theorem regularWidth_bounds (p : Polynomial ℕ) (n : ℕ) :
    p.eval n ≤ regularWidth p n ∧ regularWidth p n ≤ ((Polynomial.X+1)*p.comp (Polynomial.X+1)).eval n := by
  have monot := Nat.mul_le_mul_left (n+1) (eval_grows p (Nat.le_succ n))
  change (n+1)*p.eval n ≤ (n+1)*p.eval (n+1) at monot
  rw [Nat.succ_mul] at monot
  simp [regularWidth,Polynomial.eval_comp]
  omega

noncomputable def publicBase (p : Polynomial ℕ) := Polynomial.X*(p+2)

/-- The length-n packet starts at a publicly prescribed polynomial token coordinate. -/
theorem regular_base (p : Polynomial ℕ) (b : ℕ → Bool) (n : ℕ) :
    base (fun j => prefixWord b (regularWidth p j)) n = (publicBase p).eval n := by
  induction n with
  | zero => simp [base,publicBase]
  | succ n ih =>
    have old : n*p.eval n ≤ (n+1)*p.eval (n+1) := by
      exact Nat.mul_le_mul (Nat.le_succ n) (eval_grows p (Nat.le_succ n))
    rw [base,ih]
    simp only [prefixWord,List.length_ofFn,regularWidth,publicBase,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat]
    rw [Nat.mul_add,Nat.mul_add]
    omega

/-- Even for an arbitrary family of variable-length advice words, there exists one
packed binary background with these publicly clockable, content-independent addresses. -/
theorem regular_physical_background {L : Language} (h : WithAdvice L) :
    ∃ (O : Observer) (b : ℕ → Bool) (p : Polynomial ℕ),
      Travel.Observes (packingObserver O)
        (fun _ => fixed (bits (slots (fun n => prefixWord b (regularWidth p n))))) L ∧
      ConeLoader.PairDeadline (1+2*publicBase p) := by
  obtain ⟨O,b,p,works⟩ := advice_to_fixed h
  let a := fun n => prefixWord b (regularWidth p n)
  have bounded (n) : (a n).length ≤ ((Polynomial.X+1)*p.comp (Polynomial.X+1)).eval n := by
    simpa [a,prefixWord] using (regularWidth_bounds p n).2
  have sim : Recognizes O (fun n => finiteWord (a n)) L := by
    refine ⟨p,fun x => ?_⟩
    obtain ⟨t,ht,answer⟩ := works x
    refine ⟨t,ht,?_⟩
    apply Eq.trans _ answer
    congr 1
    apply O.program.causal
    intro i hi
    change i ≤ 0+t at hi
    cases i with
    | zero => rfl
    | succ j =>
      have width := (regularWidth_bounds p x.length).1
      have lt : j < regularWidth p x.length := by omega
      simp [a,finiteWord,fixed,prefixWord,List.getElem?_eq_getElem,lt]
  exact ⟨O,b,p,(Travel.observes_iff ..).mpr (packed_recognizes O a _ bounded sim),
    UnaryClock.polynomial_pair_deadline _⟩

theorem physical_halting_tally :
    OnLine (tally haltsOnZero) ∧ ¬ ComputablePred (fun x => tally haltsOnZero x = true) :=
  ⟨(physical_iff_advice _).mpr (fixed_to_advice (tally_observable _)),halting_tally_undecidable⟩

end PhysicalPnp.BackgroundAdvice
