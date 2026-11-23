import PhysicalPnp.IsingGates
import PhysicalPnp.PlanarVerifierReadout

/-! Compile the raw-verifier grid into unit signed pair bonds and fields without adding spins. -/
namespace PhysicalPnp.IsingGrid

open IsingGates LocalReferenceSpin PlanarVerifierReadout
open scoped BigOperators

abbrev Bit (F : Formula d) := PlanarSpinGrid.Bit (rows F) (columns F)
abbrev Term (F : Formula d) := PlanarSpinGrid.Term (rows F) (columns F)
abbrev Edge (F : Formula d) := Term F × Fin 9
abbrev State (F : Formula d) := Bit F → Bool

/-- This literal tests whether a Boolean input has the CNF literal's polarity. -/
def agrees (x : Lit V) (polarity : Bool) := if polarity then x else x.flip

@[simp] theorem agrees_eval (x : Lit V) (b : Bool) (s : V → Bool) :
    (agrees x b).eval s=(x.eval s == b) := by
  cases b <;> simp [agrees]

def gateRule (F : Formula d) (f : Factor F) (a : Fin 3 → Lit V) : IsingGates.Rule V := match f with
  | .switchBond _ | .wireBond _ _ => .equal (a 0) (a 1)
  | .lock _ => .implies (a 1) (a 0)
  | .seed _ => .equal (a 0) (.const false)
  | .guard _ => .implies (a 0) (a 1)
  | .gate o => .andGate (a 0).flip (agrees (a 1) (literal F o).2).flip (a 2).flip

theorem gate_rule_check (F : Formula d) (f : Factor F) (a : Fin 3 → Lit V) (s : V → Bool) :
    (gateRule F f a).check s = truth F f (fun k => (a k).eval s) := by
  cases f with
  | gate o =>
    have deMorgan : ∀ u v w : Bool, ((!w) == ((!u) && (!v))) = (w==(u||v)) := by decide
    simp only [gateRule,IsingGates.Rule.check,Lit.eval_flip,agrees_eval,truth]
    exact deMorgan _ _ _
  | _ => simp [gateRule,IsingGates.Rule.check,truth,Bool.or_comm]

private theorem gate_support (F : Formula d) (f : Factor F) (a : Fin 3 → Lit V)
    (p : V → Prop) (supports : ∀ k,(a k).Supported p) : (gateRule F f a).Supports p := by
  cases f with
  | gate o => cases h : (literal F o).2 <;> simp [gateRule,IsingGates.Rule.Supports,agrees,h,supports]
  | _ => simp [gateRule,IsingGates.Rule.Supports,supports]

def rule (F : Formula d) : Term F → IsingGates.Rule (Bit F)
  | .horizontal i j => .equal (.spin (.horizontal i j.castSucc) false) (.spin (.horizontal i j.succ) false)
  | .vertical i j k => .equal (.spin (.vertical i.castSucc j k) false) (.spin (.vertical i.succ j k) false)
  | .bind j k => match (problem F).port j k with
    | some i => .equal (.spin (.vertical i.succ j k) false) (.spin (.horizontal i j.succ) false)
    | none => .equal (.spin (.vertical 0 j k) false) (.const false)
  | .gate j => gateRule F ((factorIndex F).symm j) (fun k => .spin (.vertical 0 j k) false)

theorem rule_check (F : Formula d) (t : Term F) (s : State F) :
    (rule F t).check s = PlanarSpinGrid.check (problem F) s t := by
  cases t with
  | horizontal i j | vertical i j k => rfl
  | bind j k => cases e : (problem F).port j k <;> simp [rule,PlanarSpinGrid.check,e,IsingGates.Rule.check]
  | gate j => simp [rule,gate_rule_check,PlanarSpinGrid.check,problem]

def bond (F : Formula d) (e : Edge F) : Bond (Bit F) := (rule F e.1).bond e.2

def endpoint (F : Formula d) (e : Edge F) (side : Bool) : Lit (Bit F) := (bond F e).endpoint side

theorem horizontal_bond (F : Formula d) (i : Fin (rows F)) (j : Fin (columns F)) (k : Fin 9) :
    bond F (.horizontal i j,k) = if k=0 then
      ⟨.spin (.horizontal i j.castSucc) false, .spin (.horizontal i j.succ) false⟩ else idle := rfl

theorem vertical_bond (F : Formula d) (i : Fin (rows F)) (j : Fin (columns F)) (p : Fin 3) (k : Fin 9) :
    bond F (.vertical i j p,k) = if k=0 then
      ⟨.spin (.vertical i.castSucc j p) false, .spin (.vertical i.succ j p) false⟩ else idle := rfl

def offset (F : Formula d) := ∑ t : Term F, (rule F t).offset

open private factorEquiv sum_clause_lengths from PhysicalPnp.LocalReferenceSpin
open private termEquiv from PhysicalPnp.PlanarSpinGrid

/-- Each lock and guard contributes one triangle. Each literal occurrence contributes three. -/
theorem offset_exact (F : Formula d) : offset F = d+F.length+3*literalCount F := by
  let w : Factor F → ℕ
    | .lock _ | .guard _ => 1
    | .gate _ => 3
    | _ => 0
  let wt : Term F → ℕ
    | .gate j => w ((factorIndex F).symm j)
    | _ => 0
  have value (t : Term F) : (rule F t).offset = wt t := by
    cases t with
    | gate j =>
      simp only [rule,wt]
      cases (factorIndex F).symm j <;> rfl
    | bind j k => cases h : (problem F).port j k <;> simp [rule,IsingGates.Rule.offset,wt,h]
    | _ => rfl
  unfold offset
  simp_rw [value]
  rw [← (termEquiv (rows F) (columns F)).symm.sum_comp wt]
  simp only [Fintype.sum_sum_type,termEquiv,Equiv.coe_fn_symm_mk,wt,Finset.sum_const_zero,zero_add]
  rw [(factorIndex F).symm.sum_comp w,← (factorEquiv F).symm.sum_comp w]
  simp [Fintype.sum_sum_type,factorEquiv,w,Occ,Fintype.card_sigma,sum_clause_lengths,ClauseId,Nat.mul_comm,literalCount]
  omega

def energy (F : Formula d) (s : State F) := ∑ e : Edge F, (bond F e).cost s

theorem energy_split (F : Formula d) (s : State F) :
    energy F s = offset F + ∑ t, (rule F t).excess s := by
  simp only [energy,Edge,Fintype.sum_prod_type,bond,rule_energy,Finset.sum_add_distrib,offset]

theorem offset_le (F : Formula d) (s : State F) : offset F ≤ energy F s := by
  rw [energy_split]
  omega

theorem offset_bound (F : Formula d) : offset F ≤ 3*maxEnergy F := by
  have each (t : Term F) : (rule F t).offset≤3 := by cases rule F t <;> simp [IsingGates.Rule.offset]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun t _ => each t)
  simpa only [offset,Finset.sum_const,Finset.card_univ,smul_eq_mul,PlanarSpinGrid.term_count,
    maxEnergy,Nat.mul_comm] using total

theorem edge_count (F : Formula d) : Fintype.card (Edge F) = 9*maxEnergy F := by
  simp [Edge,Term,PlanarSpinGrid.term_count,maxEnergy,Nat.mul_comm]

theorem energy_le (F : Formula d) (s : State F) : energy F s ≤ 9*maxEnergy F := by
  have total := Finset.sum_le_sum (s := (Finset.univ : Finset (Edge F))) (fun e _ => cost_le (bond F e) s)
  simpa only [energy,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one,edge_count] using total

/-- Removing the constant baseline leaves between one and six units per violated original term. -/
theorem energy_band (F : Formula d) (s : State F) :
    offset F + PlanarSpinGrid.energy (problem F) s ≤ energy F s ∧
      energy F s ≤ offset F + 6*PlanarSpinGrid.energy (problem F) s := by
  let failed := fun t : Term F => if PlanarSpinGrid.check (problem F) s t then 0 else 1
  have count : PlanarSpinGrid.energy (problem F) s = ∑ t, failed t := by
    simp only [PlanarSpinGrid.energy,Finset.card_filter]
    apply Finset.sum_congr rfl
    intro t _
    dsimp only [failed]
    cases PlanarSpinGrid.check (problem F) s t <;> rfl
  have item (t : Term F) : failed t ≤ (rule F t).excess s ∧ (rule F t).excess s ≤ 6*failed t := by
    simpa only [rule_check,failed] using excess_band (rule F t) s
  have low := Finset.sum_le_sum (s := Finset.univ) (fun t _ => (item t).1)
  have high := Finset.sum_le_sum (s := Finset.univ) (fun t _ => (item t).2)
  rw [← Finset.mul_sum] at high
  rw [energy_split,count]
  exact ⟨Nat.add_le_add_left low _,Nat.add_le_add_left high _⟩

theorem at_offset_iff (F : Formula d) (s : State F) :
    energy F s = offset F ↔ PlanarSpinGrid.energy (problem F) s=0 := by
  have ⟨lo,hi⟩ := energy_band F s
  omega

private theorem rule_supports (F : Formula d) (t : Term F) :
    (rule F t).Supports (fun v => v∈PlanarSpinGrid.support (problem F) t) := by
  cases t with
  | horizontal i j | vertical i j k => simp [rule,IsingGates.Rule.Supports,PlanarSpinGrid.support]
  | bind j k => cases h : (problem F).port j k <;> simp [rule,IsingGates.Rule.Supports,PlanarSpinGrid.support,h]
  | gate j =>
    simp only [rule]
    apply gate_support
    intro k
    fin_cases k <;> simp [PlanarSpinGrid.support]

theorem endpoint_mem_support (F : Formula d) (e : Edge F) (side : Bool) (v : Bit F)
    (h : (endpoint F e side).source=some v) : v∈PlanarSpinGrid.support (problem F) e.1 :=
  endpoint_supported (rule F e.1) _ (rule_supports F e.1) e.2 side v h

theorem bond_near (F : Formula d) (e : Edge F) (v w : Bit F)
    (l : (endpoint F e false).source=some v) (r : (endpoint F e true).source=some w) :
    PlanarSpinGrid.near (PlanarSpinGrid.loc v) (PlanarSpinGrid.loc w) :=
  PlanarSpinGrid.support_near _ _ _ _ (endpoint_mem_support F e false v l) (endpoint_mem_support F e true w r)

abbrev readBit (F : Formula d) : Bit F := .horizontal (refRow F) 0

theorem end_spin (F : Formula d) (e : Edge F) :
    ((endpoint F e false).source=some (readBit F) ∨ (endpoint F e true).source=some (readBit F)) ↔
    e=(.horizontal (refRow F) ⟨0,columns_pos F⟩,0) := by
  rcases e with ⟨t,k⟩
  constructor
  · intro h
    have member := h.elim (endpoint_mem_support F (t,k) false (readBit F)) (endpoint_mem_support F (t,k) true (readBit F))
    have eq := (PlanarVerifierReadout.end_spin F t).mp member
    subst t
    by_cases hk : k=0
    · subst k; rfl
    · simp [endpoint,horizontal_bond,hk,idle,Bond.endpoint,Lit.source] at h
  · intro h
    rw [h]
    left
    rfl

abbrev Ground (F : Formula d) (b : Bool) :=
  {s : PlanarSpinGrid.Sector (refRow F) (columns F) b // energy F s.val=offset F}

def groundEquiv (F : Formula d) (b : Bool) : Ground F b ≃ GridGround F b :=
  Equiv.subtypeEquivRight (fun s => at_offset_iff F s.val)

theorem off_count (F : Formula d) : Fintype.card (Ground F false)=1 :=
  (Fintype.card_congr (groundEquiv F false)).trans (PlanarVerifierReadout.off_count F)

theorem on_count (F : Formula d) : Fintype.card (Ground F true)=Fintype.card (ParsimoniousCNF.Models F) :=
  (Fintype.card_congr (groundEquiv F true)).trans (PlanarVerifierReadout.on_count F)

theorem verifier_ground (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Fintype.card (Ground (ParsimoniousCNF.verifierCNF V x w t) true)=Fintype.card (Thermal.AcceptingCertificates V x w t) :=
  (on_count _).trans (ParsimoniousCNF.model_count V x w t total)

theorem verifier_edges (V : Machine) (s p : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
    Fintype.card (Edge F) ≤ 9*(resourcePolynomial V s p).eval x.length := by
  dsimp only
  rw [edge_count]
  apply Nat.mul_le_mul_left
  have original := (verifier_resources V s p x).2.1
  exact (PlanarSpinGrid.term_count _ _).symm.le.trans original

end PhysicalPnp.IsingGrid
