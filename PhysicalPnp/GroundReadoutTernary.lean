import PhysicalPnp.IsingImprovement

/-! One common ground configuration of independent spins must satisfy all the
public readout tests. Every record has at most three distinct addresses and an
explicit truth table. Feasibility on the original verifier words is NP universal. -/

namespace PhysicalPnp.GroundReadoutTernary

open LocalReferenceSpin (Formula Spin Factor reference sites)

inductive Table : ℕ → Type where
  | leaf (bit : Bool) : Table 0
  | split (lo hi : Table n) : Table (n+1)

def Table.get : Table n → (Fin n → Bool) → Bool
  | .leaf a, _ => a
  | .split l h, x => (if x 0 then h else l).get (Fin.tail x)

def Table.make : (n : ℕ) → ((Fin n → Bool) → Bool) → Table n
  | 0, f => .leaf (f Fin.elim0)
  | n+1, f => .split (make n (fun x => f (Fin.cons false x))) (make n (fun x => f (Fin.cons true x)))

theorem Table.get_make (n : ℕ) (f : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    (make n f).get x = f x := by
  induction n with
  | zero => exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    have h := Fin.cons_self_tail x
    cases bit : x 0 <;> rw [bit] at h <;> simp [make,get,bit,ih,h]

def Table.leaves : Table n → ℕ
  | .leaf _ => 1
  | .split l h => l.leaves+h.leaves

theorem Table.count (t : Table n) : t.leaves=2^n := by
  induction t <;> simp [leaves, *, pow_succ, Nat.mul_two]

structure Record (V : Type*) where
  address : List V
  small : address.length ≤ 3
  table : Table address.length

def Record.read (r : Record V) (s : V → Bool) := r.table.get (fun i => s (r.address.get i))

private def restore [DecidableEq V] (a : List V) (bits : Fin a.length → Bool) (v : V) :=
  if hv : v∈a then bits ⟨a.idxOf v,List.idxOf_lt_length_iff.mpr hv⟩ else false

def record [DecidableEq V] (a : List V) (small : a.length≤3) (f : (V → Bool) → Bool) : Record V :=
  ⟨a,small,Table.make a.length (fun x => f (restore a x))⟩

theorem record_spec [DecidableEq V] (a : List V) (small) (f : (V → Bool) → Bool)
    (locality : ∀ x y, (∀ v∈a, x v=y v) → f x=f y) (s : V → Bool) :
    (record a small f).read s = f s := by
  simp only [Record.read,record,Table.get_make]
  apply locality
  intro v hv
  simpa only [restore,dif_pos hv,List.get_eq_getElem] using
    congrArg s (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv))

def program (F : Formula d) : Option (Factor F) → Record (Spin F)
  | none => record [reference F] (by simp) (fun s => s (reference F))
  | some f => record (sites F f) (LocalReferenceSpin.arity_le F f) (fun s => LocalReferenceSpin.check F s f)

theorem pin (F : Formula d) (s : Spin F → Bool) : (program F none).read s = s (reference F) :=
  record_spec _ _ _ (fun _ _ h => h _ (by simp)) _

theorem factor (F : Formula d) (f : Factor F) (s : Spin F → Bool) :
    (program F (some f)).read s = LocalReferenceSpin.check F s f :=
  record_spec _ _ _ (LocalReferenceSpin.check_local F f) _

def free (F : Formula d) : SignedCut.Network (Spin F) (Fin 0) := ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩

theorem flat (F : Formula d) (s : Spin F → Bool) : SignedCut.energy (free F) s=0 := by simp [SignedCut.energy]

def Pass (F : Formula d) (s : Spin F → Bool) :=
  SignedCut.energy (free F) s=0 ∧ ∀ p, (program F p).read s=true

theorem passes (F : Formula d) (s : Spin F → Bool) :
    Pass F s ↔ LocalReferenceSpin.energy F s=0 ∧ s (reference F)=true := by
  simp only [Pass,flat,true_and,LocalReferenceSpin.energy_zero]
  exact ⟨fun h => ⟨fun f => (factor F f s) ▸ h (some f), (pin F s) ▸ h none⟩,
    fun h p => by cases p with
                  | none => simpa [pin] using h.2
                  | some f => simpa [factor] using h.1 f⟩

def models (F : Formula d) : {s : Spin F → Bool // Pass F s} ≃ ParsimoniousCNF.Models F :=
  (Equiv.subtypeEquivRight (passes F)).trans (LocalReferenceSpin.activeEquiv F)

theorem feasible (F : Formula d) : (∃ s, Pass F s) ↔ Nonempty (ParsimoniousCNF.Models F) :=
  nonempty_subtype.symm.trans (models F).nonempty_congr

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  decide (∃ s, SignedCut.energy (free F) s=0 ∧ ∀ p, (program F p).read s=true)

private theorem same_decision (F : Formula d) :
    decide (∃ s, SignedCut.energy (free F) s=0 ∧ ∀ p, (program F p).read s=true) =
      decide (∃ mask, IsingImprovement.weight F mask < 0) :=
  decide_eq_decide.mpr ((feasible F).trans (IsingImprovement.cuts_iff F).symm)

theorem same_language (V : Machine) (w t : Polynomial ℕ) : language V w t=IsingImprovement.language V w t := by
  funext x
  exact same_decision (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length))

theorem p_equals_np_iff_ternary_readout : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x, Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language,IsingImprovement.p_equals_np_iff_improvement]

def slots (F : Formula d) := ∑ p : Option (Factor F),
  ((program F p).address.length+(program F p).table.leaves)

theorem size (F : Formula d) : slots F ≤ 11*(LocalReferenceSpin.cap F+1) := by
  have each (p : Option (Factor F)) :
      (program F p).address.length + (program F p).table.leaves ≤ 3+2^3 := by
    rw [Table.count]
    exact Nat.add_le_add (program F p).small (Nat.pow_le_pow_right (by decide) (program F p).small)
  simpa [slots,LocalReferenceSpin.cap,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) (fun p _ => each p)

theorem raw_hardware (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    slots F + Fintype.card (Spin F) ≤ (12*PlanarVerifierReadout.resourcePolynomial V w t).eval x.length := by
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  have area := (PlanarVerifierReadout.verifier_resources V w t x).1
  rw [PlanarSpinGrid.grid_area] at area
  change (Fintype.card (Spin F)+1)*(LocalReferenceSpin.cap F+1)≤_ at area
  have cols := (Nat.le_mul_of_pos_left (LocalReferenceSpin.cap F+1) (Nat.zero_lt_succ _)).trans area
  have rows := (Nat.le_mul_of_pos_right (Fintype.card (Spin F)+1) (Nat.zero_lt_succ _)).trans area
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat]
  change slots F + Fintype.card (Spin F) ≤ _
  have used := size F
  omega

end PhysicalPnp.GroundReadoutTernary
