import PhysicalPnp.HistoryBoundaryFaultTolerantCode

/-! Every logical tick is a decode, a radius-one update, and a full refresh.
An allowed local perturbation may follow every refresh, including the initial
loading. Thresholds, the finite local rule and their increasing extension
are taken as exact operations. The bounded corruption model is deterministic.
For probabilistic models of unreliable components see J. von Neumann,
*Probabilistic Logics and the Synthesis of Reliable Organisms from
Unreliable Components* (1956).
<https://personalpages.manchester.ac.uk/staff/nikolaos.kyparissas/uploads/VonNeumann1956.pdf> -/
namespace PhysicalPnp.HistoryBoundaryFaultTolerant

open HistoryBoundaryOrderedLift (BitOrder)
attribute [local instance] LocalDevice.finiteState BitOrder.finite

/-- Read the thresholded coordinates in the original ordered alphabet. -/
def recover (D : LocalDevice) (o : BitOrder D) [DecidableEq o.Port] (s e : ℕ)
    (input : Cell o.Port s e) := o.encode.symm (decode s e input)

def refresh (D : LocalDevice) (o : BitOrder D) [DecidableEq o.Port] (s e : ℕ) : Rule (Cell o.Port s e) :=
  fun l m r=>spread s e (o.encode (D.tick (recover D o s e l) (recover D o s e m) (recover D o s e r)))

/-- A finite physical device for any existing finite ordered port system. -/
def protect (D : LocalDevice) (o : BitOrder D) [DecidableEq o.Port] (s e : ℕ) : LocalDevice where
  State := Cell o.Port s e
  load origin m := spread s e (o.encode (D.load origin m))
  tick := refresh D o s e
  read input := D.read (recover D o s e input)
  quiescent := by simp [refresh,recover,D.quiescent]

def protectedOrder (D : LocalDevice) (o : BitOrder D) [DecidableEq o.Port] (s e : ℕ) :
    BitOrder (protect D o s e) where
  Port := Port o.Port s e
  finite := inferInstance
  encode := Equiv.refl _
  gate := by
    intro a b c x y z left mid right
    apply spread_mono
    apply o.gate
    · simpa only [recover,Equiv.apply_symm_apply] using decode_mono s e left
    · simpa only [recover,Equiv.apply_symm_apply] using decode_mono s e mid
    · simpa only [recover,Equiv.apply_symm_apply] using decode_mono s e right
  read := by
    intro a b sub yes
    apply o.read _ yes
    simpa only [recover,Equiv.apply_symm_apply] using decode_mono s e sub

/-- Exact recovery of each logical state at each time holds even if the
two budgets are spent separately in every block of the same physical site. -/
theorem protected_trace (D : LocalDevice) (o : BitOrder D) [DecidableEq o.Port] (s e : ℕ)
    (u : ℤ→D.State) (states : ℕ→ℤ→Cell o.Port s e)
    (trace : Trace (BlockFaults s e) (protect D o s e).tick (fun i=>spread s e (o.encode (u i))) states)
    (t : ℕ) (i : ℤ) : recover D o s e (states t i)=evolve D.tick u t i := by
  induction t generalizing i with
  | zero=>simp only [recover,decode_blocks s e _ _ (trace.initial i),Equiv.symm_apply_apply,evolve]
  | succ t ih=>
    have step:=decode_blocks s e _ _ (trace.refresh t i)
    change decode s e (states (t+1) i)=o.encode
      (D.tick (recover D o s e (states t (i-1))) (recover D o s e (states t i))
        (recover D o s e (states t (i+1)))) at step
    change o.encode.symm (decode s e (states (t+1) i))=_
    simp only [step,Equiv.symm_apply_apply,evolve,tickLine,ih]

/-- Give every logical state its own block of s+e+1 ports. -/
abbrev device (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) : LocalDevice :=
  protect (HistoryBoundaryOrderedLift.lift D) (HistoryBoundaryOrderedLift.bitOrder D) s e

def bitOrder (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) : BitOrder (device D s e) :=
  protectedOrder (HistoryBoundaryOrderedLift.lift D) (HistoryBoundaryOrderedLift.bitOrder D) s e

theorem device_ports (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) :
    @Fintype.card (bitOrder D s e).Port (bitOrder D s e).finite=Fintype.card D.State*(s+e+1) :=
  port_count D.State s e

theorem symmetric_ports (D : LocalDevice) [DecidableEq D.State] (r : ℕ) :
    @Fintype.card (bitOrder D r r).Port (bitOrder D r r).finite=Fintype.card D.State*(2*r+1) := by
  rw [device_ports]; congr 1; omega

private theorem singleton_history [DecidableEq S] (R : Rule S) (u : ℤ→S) (t : ℕ) (i : ℤ) :
    evolve (HistoryBoundaryOrderedLift.step R) (fun j=>{u j}) t i={evolve R u t i} := by
  induction t generalizing i with
  | zero=>rfl
  | succ t ih=>simp [evolve,tickLine,ih,HistoryBoundaryOrderedLift.step]

theorem trajectory (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) (u : ℤ→D.State)
    (states : ℕ→ℤ→(device D s e).State)
    (trace : Trace (BlockFaults s e) (device D s e).tick (fun j=>block s e (u j)) states)
    (t : ℕ) (i : ℤ) : decode s e (states t i)={evolve D.tick u t i} := by
  have exactCode:=protected_trace (HistoryBoundaryOrderedLift.lift D)
    (HistoryBoundaryOrderedLift.bitOrder D) s e (fun j=>({u j} : Finset D.State)) states trace t i
  exact exactCode.trans (singleton_history D.tick u t i)

theorem trace_verdict (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) (u : ℤ→D.State)
    (states : ℕ→ℤ→(device D s e).State)
    (trace : Trace (BlockFaults s e) (device D s e).tick (fun j=>block s e (u j)) states)
    (t : ℕ) (i : ℤ) : (device D s e).read (states t i)=D.read (evolve D.tick u t i) := by
  change HistoryBoundaryOrderedLift.observe D.read (decode s e (states t i))=_
  rw [trajectory D s e u states trace t i]
  apply Bool.eq_iff_iff.mpr
  simp [HistoryBoundaryOrderedLift.observed]

/-- The actual paired raw loading, with adversarial corruption charged
per site on every tick. The empty certificate specializes to ordinary input. -/
theorem paired_verdict (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) (x w : Word)
    (states : ℕ→ℤ→(device D s e).State)
    (trace : Trace (Faults s e) (device D s e).tick (Verification.loadPair (device D s e) x w) states)
    (t : ℕ) (i : ℤ) :
    (device D s e).read (states t i)=D.read (evolve D.tick (Verification.loadPair D x w) t i) :=
  trace_verdict D s e _ states (trace.weaken (fun _ _ h=>faults_per_block s e h)) t i

/-- The ordinary raw-input observer uses its original clock. -/
theorem input_verdict (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) (x : Word)
    (states : ℕ→ℤ→(device D s e).State)
    (trace : Trace (Faults s e) (device D s e).tick ((device D s e).start x) states)
    (t : ℕ) : (device D s e).read (states t 0)=D.output x t :=
  paired_verdict D s e x [] states trace t 0

theorem block_subset_iff [Fintype A] [DecidableEq A] (s e : ℕ) (u v : A) :
    block s e u⊆block s e v ↔ u=v := by
  constructor
  · intro sub
    simpa [block] using decode_mono s e sub
  · rintro rfl; exact Finset.Subset.rfl

theorem boundary_iff (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) :
    (∀o,(bitOrder D s e).encode ((device D s e).load o .blank) ⊆
      (bitOrder D s e).encode ((device D s e).load o (.bit true)) ∧
      (bitOrder D s e).encode ((device D s e).load o (.bit false)) ⊆
      (bitOrder D s e).encode ((device D s e).load o (.bit true))) ↔
    ∀o,D.load o .blank=D.load o (.bit true) ∧ D.load o (.bit false)=D.load o (.bit true) := by
  change (∀o,block s e (D.load o .blank) ⊆ block s e (D.load o (.bit true)) ∧
    block s e (D.load o (.bit false)) ⊆ block s e (D.load o (.bit true))) ↔ _
  simp only [block_subset_iff]

end PhysicalPnp.HistoryBoundaryFaultTolerant
