import PhysicalPnp.WarmCavityMessages

/-! Finite signed two-spin graphs at fugacity three quarters. All weights are
positive integers. Deleting a site extracts its unary field, discards constant
loops there, and lists its incident signed ports in their public input order. -/

namespace PhysicalPnp.WarmCavityGraph

structure Unary where
  off : ℕ
  on : ℕ
  off_pos : 0 < off
  on_pos : 0 < on

def Unary.atBit (h : Unary) (b : Bool) : ℕ := if b then h.on else h.off

def Unary.unit : Unary := ⟨1,1,by decide,by decide⟩

def Unary.mul (h k : Unary) : Unary :=
  ⟨h.off*k.off,h.on*k.on,Nat.mul_pos h.off_pos k.off_pos,Nat.mul_pos h.on_pos k.on_pos⟩

theorem Unary.positive (h : Unary) (b : Bool) : 0 < h.atBit b := by
  cases b <;> first | exact h.off_pos | exact h.on_pos

@[simp] theorem Unary.atBit_mul (h k : Unary) (b : Bool) :
    (h.mul k).atBit b = h.atBit b * k.atBit b := by cases b <;> rfl

def bondWeight (neg a b : Bool) : ℕ := if (a ^^ b) = neg then 4 else 3

theorem bondWeight_pos (s a b : Bool) : 0 < bondWeight s a b := by unfold bondWeight; split <;> decide

theorem bondWeight_comm (s a b : Bool) : bondWeight s a b = bondWeight s b a := by
  cases a <;> cases b <;> cases s <;> rfl

def edgeField (s b : Bool) : Unary :=
  ⟨bondWeight s b false,bondWeight s b true,bondWeight_pos ..,bondWeight_pos ..⟩

@[simp] theorem edgeField_at (s b c : Bool) : (edgeField s b).atBit c = bondWeight s b c := by
  cases c <;> rfl

inductive Term (V : Type*)
  | field (vertex : V) (unary : Unary)
  | bond (left right : V) (negative : Bool)

abbrev Graph (V : Type*) := List (Term V)
abbrev Spins (V : Type*) := V → Bool
abbrev Port (V : Type*) := Bool × V

def Term.value (x : Spins V) : Term V → ℕ
  | .field v h => h.atBit (x v)
  | .bond a b s => bondWeight s (x a) (x b)

def weight (G : Graph V) (x : Spins V) : ℚ :=
  (G.map (fun t => (t.value x : ℚ))).prod

theorem weight_pos (G : Graph V) (x : Spins V) : 0 < weight G x := by
  induction G with
  | nil => exact zero_lt_one
  | cons t G ih =>
    change 0 < (t.value x : ℚ) * weight G x
    apply mul_pos _ ih
    exact_mod_cast (show 0 < t.value x by cases t with
      | field v h => exact h.positive _
      | bond a b s => exact bondWeight_pos ..)

def total [Fintype V] [DecidableEq V] (G : Graph V) : ℚ := ∑ x,weight G x

def sector [Fintype V] [DecidableEq V] (G : Graph V) (v : V) (b : Bool) : ℚ :=
  ∑ x, weight G ((Equiv.funSplitAt v Bool).symm (b,x))

def odds [Fintype V] [DecidableEq V] (G : Graph V) (v : V) : ℚ :=
  sector G v true / sector G v false

theorem total_pos [Fintype V] [DecidableEq V] (G : Graph V) : 0 < total G :=
  Finset.sum_pos (fun _ _ => weight_pos ..) Finset.univ_nonempty

theorem sector_pos [Fintype V] [DecidableEq V] (G : Graph V) (v : V) (b : Bool) :
    0 < sector G v b := Finset.sum_pos (fun _ _ => weight_pos ..) Finset.univ_nonempty

theorem odds_pos [Fintype V] [DecidableEq V] (G : Graph V) (v : V) : 0 < odds G v :=
  div_pos (sector_pos ..) (sector_pos ..)

def freeze (p : Port V) (b : Bool) : Term V := .field p.2 (edgeField p.1 b)

/-- Replace each port by the unary factor contributed by fixing its deleted endpoint. -/
def absorb (ps : List (Port V)) (b : Bool) (G : Graph V) : Graph V :=
  ps.map (fun p => freeze p b) ++ G

def portWeight (ps : List (Port V)) (b : Bool) (x : Spins V) : ℚ :=
  (ps.map (fun p => (bondWeight p.1 b (x p.2) : ℚ))).prod

theorem absorb_weight (ps : List (Port V)) (b : Bool) (G : Graph V) (x : Spins V) :
    weight (absorb ps b G) x = portWeight ps b x * weight G x := by
  simp [weight,absorb,portWeight,freeze,Term.value,List.map_map,Function.comp_def]

/-- These children put the earlier ports on true and the later ports on false.
The current port is absent when querying its neighbor. -/
def branches (G : Graph V) : List (Port V) → List (Bool × (Graph V × V))
  | [] => []
  | p::ps => (p.1,absorb ps false G,p.2) :: branches (freeze p true :: G) ps

@[simp] theorem branches_length (G : Graph V) (ps : List (Port V)) :
    (branches G ps).length = ps.length := by
  induction ps generalizing G with
  | nil => rfl
  | cons p ps ih => simp [branches,ih]

private theorem freeze_total [Fintype V] [DecidableEq V] (G : Graph V) (p : Port V) (b : Bool) :
    total (freeze p b :: G) = (bondWeight p.1 b false : ℚ)*sector G p.2 false +
      (bondWeight p.1 b true : ℚ)*sector G p.2 true := by
  rw [total,← (Equiv.funSplitAt p.2 Bool).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  have atRoot (c : Bool) (x) :
      weight (freeze p b::G) ((Equiv.funSplitAt p.2 Bool).symm (c,x)) =
        (bondWeight p.1 b c : ℚ) * weight G ((Equiv.funSplitAt p.2 Bool).symm (c,x)) := by
    change ((edgeField p.1 b).atBit _ : ℚ)*weight G ((Equiv.funSplitAt p.2 Bool).symm (c,x)) = _
    rw [edgeField_at]
    simp [Equiv.funSplitAt_symm_apply]
  simp only [atRoot,← Finset.mul_sum,sector]
  rw [add_comm]

theorem single_ratio [Fintype V] [DecidableEq V] (G : Graph V) (p : Port V) :
    total (freeze p true :: G) / total (freeze p false :: G) =
      WarmCavityMessages.factor p.1 (odds G p.2) := by
  rw [freeze_total,freeze_total,odds]
  obtain ⟨s,v⟩ := p
  have hf := sector_pos G v false
  have ht := sector_pos G v true
  cases s <;> norm_num [bondWeight,WarmCavityMessages.factor] <;>
    field_simp

private theorem commute_total [Fintype V] [DecidableEq V] (p : Port V) (ps : List (Port V))
    (b c : Bool) (G : Graph V) :
    total (absorb ps c (freeze p b::G)) = total (freeze p b :: absorb ps c G) := by
  apply Finset.sum_congr rfl
  intro x _
  change weight (absorb ps c (freeze p b::G)) x = ((freeze p b).value x:ℚ)*weight (absorb ps c G) x
  rw [absorb_weight,absorb_weight]
  change portWeight ps c x * (((freeze p b).value x:ℚ)*weight G x) = _
  ring

theorem telescope [Fintype V] [DecidableEq V] (G : Graph V) (ps : List (Port V)) :
    total (absorb ps true G) / total (absorb ps false G) =
      ((branches G ps).map (fun e => WarmCavityMessages.factor e.1 (odds e.2.1 e.2.2))).prod := by
  induction ps generalizing G with
  | nil => exact div_self (total_pos G).ne'
  | cons p ps ih =>
    change total (freeze p true :: absorb ps true G) / total (freeze p false :: absorb ps false G) =
      WarmCavityMessages.factor p.1 (odds (absorb ps false G) p.2) *
        ((branches (freeze p true :: G) ps).map (fun e => WarmCavityMessages.factor e.1 (odds e.2.1 e.2.2))).prod
    rw [← single_ratio,← ih (freeze p true :: G),commute_total,commute_total]
    have pos := total_pos (freeze p true :: absorb ps false G)
    have bottom := total_pos (freeze p false :: absorb ps false G)
    field_simp [pos.ne',bottom.ne']
    ring

end PhysicalPnp.WarmCavityGraph
