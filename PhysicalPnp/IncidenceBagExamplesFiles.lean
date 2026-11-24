import PhysicalPnp.IncidenceBagExamplesDecisions
import PhysicalPnp.IncidenceBagFormulaFootprint

/-! The two decision controls are ordinary files for the fixed binary SAT
reader. Their supplied charts have linear node counts, giving a logarithmic
factor for binary variable names in the raw length. -/

namespace PhysicalPnp.IncidenceBag.Examples

open Formula (nodes)

theorem permissive_nodes (k : ℕ) : nodes (permissive k)=4*k+1 := by
  induction k with
  | zero=>rfl
  | succ k ih=>change nodes (permissive k)+1+1+1+1=_; omega

theorem opposed_nodes (k : ℕ) : nodes (opposed k)=6*k+1 := by
  induction k with
  | zero=>rfl
  | succ k ih=>change nodes (opposed k)+1+1+1+1+1+1=_; omega

private theorem external_nodes (c : ℕ) (g : Bits c) : nodes (external c g)≤5*c+1 := by
  induction c with
  | zero=>exact Nat.le_refl 1
  | succ c ih=>
    have bound:=ih (tailBits g)
    cases hb:g 0 <;> simp [external,cap,hb,taut,nodes] <;> omega

private theorem close_nodes (c : ℕ) (t : Tree 0 c) : nodes (close c t)=nodes t+c := by
  induction c with
  | zero=>simp [close]
  | succ c ih=>rw [close,ih]; change nodes t+1+c=_; omega

theorem test_nodes (t : Tree 0 c) (g : Bits c) : nodes (test t g)≤nodes t+6*c+2 := by
  rw [test,close_nodes,nodes]
  have cap:=external_nodes c g
  omega

theorem permissive_closed_nodes (k : ℕ) (b : Bool) : nodes (permissiveClosed k b)≤10*k+11 := by
  have cap:=test_nodes (permissive k) (fun _=>false)
  rw [permissive_nodes] at cap
  change nodes (test (permissive k) (fun _=>false))+1+1+1+1+1+1+1+1≤_
  omega

theorem opposed_closed_nodes (k : ℕ) (b : Bool) : nodes (opposedClosed k b)≤18*(k+1)+3 := by
  have cap:=test_nodes (opposed (k+1)) (outlet k b)
  have slotCount:=slots_eq (k+1)
  rw [opposed_nodes] at cap
  change nodes (test (opposed (k+1)) (outlet k b))≤_
  omega

def word (t : Tree 0 0) : Word := HistoryCNF.serialize (Formula.compile t)

theorem parsed_word (t : Tree 0 0) :
    HistoryCNF.parse (word t)=some ((Formula.compile t).relabel Fin.val) :=
  HistoryCNF.parse_serialize _

theorem raw_matched (k : ℕ) (b : Bool) :
    (HistoryCNF.BinarySAT (word (permissiveClosed k b)) ↔ b=true) ∧
    (HistoryCNF.BinarySAT (word (opposedClosed k b)) ↔ b=true) := by
  simp only [word,HistoryCNF.serialize_sat_iff]
  exact matched_formulas k b

def bitBudget (s : ℕ) := 1+(2*s.size+3)*s

theorem word_size (t : Tree 0 0) (s : ℕ) (small : nodes t≤s) :
    (word t).length≤bitBudget s := by
  have capped:=Formula.counts_le_nodes t
  obtain ⟨hs₁,hs₂⟩:=Formula.emitted_size t
  have ids : Formula.count t≤s := by omega
  have records (f : Std.Sat.CNF (Fin (Formula.count t))) :
      LocalCNF.records f=f.length+Formula.occurrences f := by
    induction f with
    | nil=>rfl
    | cons c f ih=>simp [LocalCNF.records,Formula.occurrences] at ih ⊢; omega
  have nr : LocalCNF.records (Formula.compile t)≤s := by rw [records,hs₁,hs₂]; omega
  apply (HistoryCNF.serialize_length (Formula.compile t)).trans
  apply Nat.add_le_add_left
  exact Nat.mul_le_mul (by have:=Nat.size_le_size ids; omega) nr

theorem raw_sizes (k : ℕ) (b : Bool) :
    (word (permissiveClosed k b)).length≤bitBudget (10*k+11) ∧
    (word (opposedClosed k b)).length≤bitBudget (18*(k+1)+3) :=
  ⟨word_size _ _ (permissive_closed_nodes k b),word_size _ _ (opposed_closed_nodes k b)⟩

end PhysicalPnp.IncidenceBag.Examples
