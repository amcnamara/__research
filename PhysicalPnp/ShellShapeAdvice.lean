import PhysicalPnp.ShellSerial
import PhysicalPnp.MachineReduction
import PhysicalPnp.FiniteObservation
import PhysicalPnp.BackgroundUnary

/-! A two-dimensional square shell of geometric side one or two has the same
ports at its origin. Its eastern neighbor sees a northern site only at side
one. One homogeneous finite device reads that bit in exactly two ticks.
The length-indexed choice of the side can carry one arbitrary advice bit.
A uniform polynomial-time writer for the side gives an ordinary P reader. -/

namespace PhysicalPnp.ShellShapeAdvice

open ShellSerial

/-- The simulator's index is the geometric side length minus one. -/
def corner (m : ℕ) : Site 2 m := origin 1 m

def east : Port 2 := (0,true)
def north : Port 2 := (1,true)

private theorem tags_equal : walls (corner 0).val = walls (corner 1).val := by
  funext z
  exact (by decide : ∀ p : Port 2, walls (corner 0).val p=walls (corner 1).val p) z

private theorem ports_equal (z : Port 2) :
    (neighbor (corner 0) z).isSome=(neighbor (corner 1) z).isSome :=
  (by decide : ∀ p : Port 2, (neighbor (corner 0) p).isSome=(neighbor (corner 1) p).isSome) z

private theorem constant_ports (q : A) (z : Port 2) :
    (neighbor (corner 0) z).map (fun _ => q)=(neighbor (corner 1) z).map (fun _ => q) := by
  have eq := ports_equal z
  cases small : neighbor (corner 0) z <;> cases large : neighbor (corner 1) z <;> simp_all

/-- Even the complete state at the corner is the same through tick one.
The rule may inspect both directional wall tags and the optional neighbors.
Both initial rows must carry the same homogeneous state. -/
theorem early_state (D : Device 2 A) (q : A) (t : ℕ) (early : t<2) :
    timeline D (fun _ : Site 2 0 => q) t (corner 0) =
    timeline D (fun _ : Site 2 1 => q) t (corner 1) := by
  have times : t=0 ∨ t=1 := by omega
  rcases times with rfl|rfl
  · rfl
  · change D.tick (walls (corner 0).val) q (fun z => _) =
      D.tick (walls (corner 1).val) q (fun z => _)
    rw [tags_equal]
    exact congrArg (D.tick (walls (corner 1).val) q) (funext (constant_ports q))

theorem homogeneous (D : Device 2 A) (q : A) (flat : ∀ tags mark,D.load tags mark=q)
    (m : ℕ) (x w : Word) : load D x w = (fun _ : Site 2 m => q) :=
  funext (fun _ => flat _ _)

theorem no_earlier (D : Device 2 A) (q : A) (flat : ∀ tags mark,D.load tags mark=q)
    (x w : Word) (t : ℕ) (early : t<2) : answer D 0 t x w=answer D 1 t x w := by
  simp only [answer,homogeneous D q flat]
  exact congrArg D.read (early_state D q t early)

inductive Cell where
  | blank
  | sensed (northPresent : Bool)
  | held (answer : Bool)
  deriving Fintype, DecidableEq

def device : Device 2 Cell where
  load _ _ := .blank
  tick _ state ports := match state with
    | .blank => .sensed (ports north).isSome
    | .sensed _ => .held (match ports east with
      | some (.sensed b) => b
      | _ => false)
    | .held b => .held b
  read
    | .held b => b
    | _ => false

theorem state_count : Fintype.card Cell=5 := by decide

private instance (p : Coord 2 m) : Decidable (Interior p) := by unfold Interior; infer_instance

theorem site_counts : Fintype.card (Site 2 0)=4 ∧ Fintype.card (Site 2 1)=8 := by decide

/-- Check the geometric distinction directly at the second site inspected. -/
theorem east_north :
    ((neighbor (corner 0) east).bind (fun p => neighbor p north)).isSome=true ∧
    ((neighbor (corner 1) east).bind (fun p => neighbor p north)).isSome=false := by decide

private theorem second :
    timeline device (fun _ : Site 2 0 => .blank) 2 (corner 0)=.held true ∧
    timeline device (fun _ : Site 2 1 => .blank) 2 (corner 1)=.held false := by decide

private theorem keeps (m : ℕ) (b : Bool)
    (atTwo : timeline device (fun _ : Site 2 m => .blank) 2 (corner m)=.held b) (extra : ℕ) :
    timeline device (fun _ : Site 2 m => .blank) (2+extra) (corner m)=.held b := by
  induction extra with
  | zero => exact atTwo
  | succ extra ih =>
    change device.tick _ (timeline device _ (2+extra) (corner m)) _ = _
    rw [ih]
    rfl

/-- Same five states, stationary transition, loader and observer for both
shells. The result remains available after the initial two ticks. -/
theorem distinction (x w : Word) (t : ℕ) (ready : 2≤t) :
    answer device 0 t x w=true ∧ answer device 1 t x w=false := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le ready
  simp only [answer,homogeneous device Cell.blank (fun _ _ => rfl)]
  exact ⟨congrArg device.read (keeps 0 true second.1 extra),
    congrArg device.read (keeps 1 false second.2 extra)⟩

/-- Exact least time among all fixed five-state shell devices with
homogeneous loading. The lower bound also allows arbitrary local states. -/
theorem time_iff (t : ℕ) :
    (∃ (D : Device 2 Cell) (q : Cell), (∀ tags mark,D.load tags mark=q) ∧
      answer D 0 t [] []=true ∧ answer D 1 t [] []=false) ↔ 2≤t := by
  constructor
  · rintro ⟨D,q,flat,a,b⟩
    by_contra! early
    have eq := no_earlier D q flat [] [] t early
    rw [a,b] at eq
    contradiction
  · intro enough
    exact ⟨device,.blank,(fun _ _=>rfl),distinction [] [] t enough⟩

/-- On every raw word use the same geometric side at its length. -/
def observed (side : ℕ→ℕ) : Language := fun x => answer device (side x.length-1) 2 x []

def choose (bit : ℕ→Bool) (n : ℕ) : ℕ := if bit n then 1 else 2

def Small (side : ℕ→ℕ) : Prop := ∀ n,side n=1 ∨ side n=2

theorem small_choose (bit : ℕ→Bool) : Small (choose bit) := by
  intro n
  cases h : bit n <;> simp [choose,h]

theorem observed_size (side : ℕ→ℕ) (small : Small side) (x : Word) :
    observed side x=decide (side x.length=1) := by
  rcases small x.length with h|h <;> simp only [observed,h] <;>
    first | exact (distinction x [] 2 (by decide)).1 | exact (distinction x [] 2 (by decide)).2

theorem installation_bound (side : ℕ→ℕ) (small : Small side) (n : ℕ) :
    Fintype.card (Site 2 (side n-1))≤8 := by
  rcases small n with h|h
  · rw [h]; change Fintype.card (Site 2 0)≤8; rw [site_counts.1]; decide
  · rw [h]; change Fintype.card (Site 2 1)≤8; rw [site_counts.2]

/-- Uniformity in the one-bit choice of the installation is exactly the
complexity of its two-tick output, on the specified family of two shapes. -/
theorem selector_iff (side : ℕ→ℕ) (small : Small side) :
    InP (observed side) ↔ InP (fun x : Word => decide (side x.length=1)) := by
  rw [show observed side=(fun x : Word=>decide (side x.length=1)) from funext (observed_size side small)]

theorem encodes (bit : ℕ→Bool) (x : Word) : observed (choose bit) x=bit x.length := by
  rw [observed_size _ (small_choose bit)]
  cases h : bit x.length <;> simp [choose,h]

/-- Unary promised inputs use the zero spelling employed by the ordinary
tally language. The raw two-tick response depends solely on length. -/
theorem unary (bit : ℕ→Bool) (n : ℕ) :
    observed (choose bit) (List.replicate n false)=BackgroundAdvice.tally bit (List.replicate n false) := by
  simp [encodes,BackgroundAdvice.tally]

/-- Standard tally semantics on every binary spelling after a fixed unary
syntax check. Only the single side decision comes from the length family. -/
theorem tally_words (bit : ℕ→Bool) :
    (fun x : Word=>x.all (!·) && observed (choose bit) x)=BackgroundAdvice.tally bit := by
  funext x
  rw [encodes]
  rfl

private theorem scan_zero (x : Word) (valid : Bool) :
    x.foldl (fun a b=>a && !b) valid=(valid && x.all (!·)) := by
  induction x generalizing valid with
  | nil => simp
  | cons b xs ih => simp [List.foldl,ih,Bool.and_assoc]

theorem unary_syntax_inP : InP (fun x : Word=>x.all (!·)) := by
  simpa only [id_eq,scan_zero,Bool.true_and] using
    FiniteObservation.scanner_inP true (fun a b=>a && !b) id

/-- A complete description of either of the two possible installations. -/
def descriptor (side : ℕ→ℕ) (x : Word) : Word := [decide (side x.length=1)]

/-- If the geometry is printed by an ordinary polynomial-clock transducer,
the entire readout has an ordinary polynomial-clock decider. -/
theorem uniform_writer (side : ℕ→ℕ) (small : Small side) (writes : MachineReduction.Writes (descriptor side)) :
    InP (observed side) := by
  have native := MachineReduction.pullback (descriptor side) writes
    (FiniteObservation.scanner_inP false (fun _ b=>b) id)
  have same : observed side = (fun x : Word => id (x.foldl (fun _ b=>b) false)) ∘ descriptor side := by
    funext x
    simpa only [Function.comp_apply,descriptor,List.foldl_cons,List.foldl_nil,id_eq] using observed_size side small x
  exact same ▸ native

open private Candidate candidateLanguage countable_machines from PhysicalPnp.FiniteObservation

/-- No ordinary NP language agrees on every promised unary input, even if
its answers on all other words are unconstrained. Each candidate consists of
a finite verifier table and its two polynomial bounds. -/
theorem outside_native_np :
    ∃ bit : ℕ→Bool, ∀ L : Language, (∀ n, L (List.replicate n false)=bit n) → ¬InNP L := by
  classical
  letI := countable_machines
  letI : Countable (Polynomial ℕ) := by
    letI : Countable (AddMonoidAlgebra ℕ ℕ) := (inferInstance : Countable (ℕ →₀ ℕ))
    exact (Polynomial.toFinsupp_injective (R:=ℕ)).countable
  letI : Nonempty Machine := ⟨{extraStates:=0,workSymbols:=0,transition _ a:=⟨.stay,.halt false,a⟩}⟩
  obtain ⟨code,onto⟩ := exists_surjective_nat Candidate
  let bit (n : ℕ) := !(candidateLanguage (code n) (List.replicate n false))
  refine ⟨bit,?_⟩
  intro L agree
  rintro ⟨M,s,p,_,spec⟩
  obtain ⟨n,hn⟩ := onto (M,s,p)
  let x := List.replicate n false
  have same : L x=candidateLanguage (M,s,p) x := by
    apply Bool.eq_iff_iff.mpr
    simpa only [candidateLanguage,decide_eq_true_eq] using spec x
  have opposite : L x=!(candidateLanguage (M,s,p) x) := by
    simpa only [bit,hn,x] using agree n
  rw [same] at opposite
  exact (Bool.eq_not_self _).mp opposite

/-- Bounded hardware alone can encode a unary advice problem outside ordinary
NP. In particular there is no uniform native polynomial-time descriptor for
this choice of at most eight sites. -/
theorem bounded_beyond_np :
    ∃ side : ℕ→ℕ, Small side ∧ ¬ InNP (observed side) ∧ ¬ MachineReduction.Writes (descriptor side) := by
  obtain ⟨bit,hard⟩ := outside_native_np
  have bad : ¬ InNP (observed (choose bit)) :=
    hard _ (fun n=>by simp [encodes])
  exact ⟨choose bit,small_choose bit,bad,fun w=>bad (p_subset_np (uniform_writer _ (small_choose bit) w))⟩

end PhysicalPnp.ShellShapeAdvice
