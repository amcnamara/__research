import PhysicalPnp.ReversibleLineProgram
import PhysicalPnp.BinarySATMembership
import PhysicalPnp.ClockProgram

/-!
# A lower-bound transfer from reversible line circuits to P versus NP

A family has one finite alphabet, a local raw-file encoder and a one-site
answer table. All gate positions are shared by the words of a given length.
The machine embedding supplies an executable, four-opcode gate list even
though the lower-bound hypothesis also allows nonuniform circuit families.
-/

namespace PhysicalPnp.ReversibleLine

structure Family where
  Alphabet : Type
  [finite : Fintype Alphabet]
  [symbols : DecidableEq Alphabet]
  load : Bool → Mark → Alphabet
  read : Alphabet → Bool
  width : ℕ → ℕ
  positive : ∀ n, 0<width n
  gates : ℕ → List (Gate Alphabet)
  fits : ∀ n, Fits (width n) (gates n)

attribute [instance] Family.finite Family.symbols

def Family.initial (F : Family) (x : Word) (i : Fin (F.width x.length)) : F.Alphabet :=
  F.load (decide (i.val=0)) (layout x [] i.val)

def Family.out (F : Family) (x : Word) : Bool :=
  F.read (finitePerm _ _ (F.fits x.length) (F.initial x) ⟨0,F.positive _⟩)

def Family.Bounded (F : Family) : Prop :=
  ∃ w d : Polynomial ℕ, ∀ n, F.width n≤w.eval n ∧ (F.gates n).length≤d.eval n

def InReversibleP (L : Language) : Prop :=
  ∃ F : Family, F.Bounded ∧ ∀ x, F.out x = L x

/-- The compiler accepts an ordinary executable deadline function. -/
def family (D : LocalDevice) [DecidableEq D.State] (clock : ℕ → ℕ) : Family where
  Alphabet := Cell D.State
  finite := by letI := D.finiteState; infer_instance
  load origin mark := ⟨D.load origin mark,D.load false .blank,D.load false .blank⟩
  read s := D.read s.value
  width n := space n (clock n)
  positive n := by unfold space firstFresh; omega
  gates n := (program n (clock n)).map (decode (D.load false .blank) D.tick)
  fits n := by rw [program_decode]; exact (circuit_resources D n _).1

theorem family_out (D : LocalDevice) [DecidableEq D.State] (clock : ℕ → ℕ) (x : Word) :
    (family D clock).out x = D.output x (clock x.length) := by
  let n := x.length
  let t := clock n
  let F := family D clock
  have initial : F.initial x = fun i => input D x i.val := by
    funext i
    simp [F,family,Family.initial,input,LocalDevice.start]
  rw [show (family D clock).out x = F.read (finitePerm _ _ (F.fits n) (F.initial x) ⟨0,F.positive _⟩) by rfl,
    initial,finite_eq]
  change D.read (run ((program n t).map (decode (D.load false .blank) D.tick)) (input D x) 0).value = _
  rw [program_decode]
  exact circuit_output D x t

noncomputable def spacePoly (q : Polynomial ℕ) : Polynomial ℕ := Polynomial.X+q+2+q^2
noncomputable def depthPoly (q : Polynomial ℕ) : Polynomial ℕ := 6*spacePoly q*q^2+2*spacePoly q

theorem spacePoly_eval (q : Polynomial ℕ) (n : ℕ) : (spacePoly q).eval n=space n (q.eval n) := by
  simp [spacePoly,space,firstFresh]

theorem depthPoly_eval (q : Polynomial ℕ) (n : ℕ) :
    (depthPoly q).eval n = 6*space n (q.eval n)*(q.eval n)^2+2*space n (q.eval n) := by
  simp [depthPoly,spacePoly_eval]

theorem family_bounds (D : LocalDevice) [DecidableEq D.State] (clock : ℕ → ℕ)
    (q : Polynomial ℕ) (deadline : ∀ n, clock n=q.eval n) : (family D clock).Bounded := by
  refine ⟨spacePoly q,depthPoly q,fun n => ?_⟩
  simp only [family,spacePoly_eval,depthPoly_eval,←deadline,List.length_map,le_refl,true_and]
  exact (program_resources n _).1

/-- Finite clock syntax evaluates with ordinary natural arithmetic. Every
natural polynomial deadline has a fixed such syntax. -/
def evalClock {R : Type} (n : ℕ) : ClockProgram.Script R → ℕ
  | .skip => 0
  | .emit => 1
  | .seq a b => evalClock n a + evalClock n b
  | .loop _ body => n*evalClock n body

theorem evalClock_eq {R : Type} (n : ℕ) (s : ClockProgram.Script R) :
    evalClock n s=s.output.eval n := by
  induction s <;> simp [evalClock,ClockProgram.Script.output, *]

instance machineSiteEquality (M : Machine) : DecidableEq M.device.State :=
  inferInstanceAs (DecidableEq M.Site)

theorem machine_output (M : Machine) (clock : ℕ → ℕ) (x : Word) (b : Bool)
    (done : (M.run (M.initial x []) (clock x.length)).control=.halt b) :
    (family M.device (fun n => clock n+clock n+1)).out x=b := by
  rw [family_out]
  simp only [LocalDevice.output,M.device_start]
  exact M.origin_output x [] _ _ done

/-- One finite script and one machine determine every gate list for every length. -/
theorem compile_decider {L : Language} (h : InP L) :
    ∃ (M : Machine) (d : ℕ) (s : ClockProgram.Script (Fin d)),
      let F := family M.device (fun n => evalClock n s+evalClock n s+1)
      F.Bounded ∧ ∀ x, F.out x=L x := by
  obtain ⟨M,p,correct⟩ := h
  obtain ⟨d,s,_,eq⟩ := ClockProgram.polynomial_script p
  have tick (n : ℕ) : evalClock n s=p.eval n := by rw [evalClock_eq,eq]
  refine ⟨M,d,s,family_bounds M.device (fun n => evalClock n s+evalClock n s+1) (p+p+1) (fun n => by simp [tick]),fun x => ?_⟩
  exact machine_output M (fun n => evalClock n s) x (L x) (by simpa only [tick] using correct x)

theorem p_subset_reversible {L : Language} (h : InP L) : InReversibleP L := by
  obtain ⟨M,d,s,ok⟩ := compile_decider h
  exact ⟨_,ok⟩

theorem raw_sat_lower_separates (lower : ¬InReversibleP HistoryCNF.binarySATLanguage) :
    ¬PEqualsNP := fun eq => lower (p_subset_reversible ((eq _).mpr BinarySATMembership.inNP))

end PhysicalPnp.ReversibleLine
