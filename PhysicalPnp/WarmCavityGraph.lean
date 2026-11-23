import PhysicalPnp.WarmCavityGraphCore
import PhysicalPnp.WarmCavityMessagesTree

/-! An executable one-site deletion rule for arbitrary finite graphs. Parallel
bonds stay as separate occurrences. A self-loop contributes the same factor
to both sectors. The remaining partition sums cancel in a telescoping ratio. -/

namespace PhysicalPnp.WarmCavityGraph

inductive Role (V : Type*)
  | keep (term : Term V)
  | localField (unary : Unary)
  | port (p : Port V)

def loopField (s : Bool) : Unary :=
  ⟨bondWeight s false false,bondWeight s false false,bondWeight_pos ..,bondWeight_pos ..⟩

@[simp] theorem loopField_at (s b : Bool) : (loopField s).atBit b = bondWeight s b b := by
  cases s <;> cases b <;> rfl

/-- Classify one input record relative to the vertex being removed. -/
def classify [DecidableEq V] (v : V) : Term V → Role V
  | .field i h => if i=v then .localField h else .keep (.field i h)
  | .bond i j s => if i=v then
      (if j=v then .localField (loopField s) else .port (s,j))
    else if j=v then .port (s,i) else .keep (.bond i j s)

def Role.value (b : Bool) (x : Spins V) : Role V → ℕ
  | .keep t => t.value x
  | .localField h => h.atBit b
  | .port p => bondWeight p.1 b (x p.2)

theorem classify_value [DecidableEq V] (v : V) (b : Bool) (x : Spins V) (t : Term V) :
    (classify v t).value b x = t.value (Function.update x v b) := by
  cases t with
  | field i h =>
    by_cases same : i=v <;> simp [classify,Role.value,Term.value,same,Function.update]
  | bond i j s =>
    by_cases a : i=v <;> by_cases c : j=v <;>
      simp [classify,Role.value,Term.value,a,c,Function.update,bondWeight_comm]

structure Frame (V : Type*) where
  field : Unary
  core : Graph V
  ports : List (Port V)

def insert : Role V → Frame V → Frame V
  | .keep t,d => {d with core:=t::d.core}
  | .localField h,d => {d with field:=h.mul d.field}
  | .port p,d => {d with ports:=p::d.ports}

def remove [DecidableEq V] (v : V) : Graph V → Frame V
  | [] => ⟨.unit,[],[]⟩
  | t::ts => insert (classify v t) (remove v ts)

def Frame.value (d : Frame V) (b : Bool) (x : Spins V) : ℚ :=
  (d.field.atBit b:ℚ) * weight d.core x * portWeight d.ports b x

private theorem insert_value (r : Role V) (d : Frame V) (b : Bool) (x : Spins V) :
    (insert r d).value b x = (r.value b x:ℚ)*d.value b x := by
  cases r with
  | keep t =>
    change _ * ((t.value x:ℚ)*weight d.core x) * portWeight d.ports b x =
      _*(_*weight d.core x*portWeight d.ports b x)
    simp only [insert,Role.value]
    ring
  | localField h =>
    simp only [insert,Frame.value,Unary.atBit_mul,Nat.cast_mul,Role.value]
    ring
  | port p =>
    change _ * weight d.core x * ((bondWeight p.1 b (x p.2):ℚ)*portWeight d.ports b x) =
      _*(_*weight d.core x*portWeight d.ports b x)
    simp only [insert,Role.value]
    ring

theorem remove_value [DecidableEq V] (G : Graph V) (v : V) (b : Bool) (x : Spins V) :
    weight G (Function.update x v b) = (remove v G).value b x := by
  induction G with
  | nil => cases b <;> norm_num [weight,remove,Frame.value,Unary.unit,Unary.atBit,portWeight]
  | cons t ts ih =>
    change (t.value (Function.update x v b):ℚ)*weight ts (Function.update x v b) = _
    rw [remove,insert_value,classify_value,ih]

private theorem doubled_sector [Fintype V] [DecidableEq V] (G : Graph V) (v : V) (b : Bool) :
    (∑ x,weight G (Function.update x v b)) = 2 * sector G v b := by
  have pin (a : Bool) (y) : Function.update ((Equiv.funSplitAt v Bool).symm (a,y)) v b =
      (Equiv.funSplitAt v Bool).symm (b,y) := by
    funext i
    by_cases h : i=v <;> simp [Function.update,Equiv.funSplitAt_symm_apply,h]
  rw [← (Equiv.funSplitAt v Bool).symm.sum_comp,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [pin,sector,two_mul]

theorem sector_remove [Fintype V] [DecidableEq V] (G : Graph V) (v : V) (b : Bool) :
    2 * sector G v b = ((remove v G).field.atBit b:ℚ) *
      total (absorb (remove v G).ports b (remove v G).core) := by
  rw [← doubled_sector,total,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [remove_value,absorb_weight,Frame.value]
  ring

abbrev Node (V : Type*) := Graph V × V

def unary [DecidableEq V] (u : Node V) : ℕ × ℕ :=
  let h := (remove u.2 u.1).field
  (h.off,h.on)

def children [DecidableEq V] (u : Node V) : List (Bool × Node V) :=
  let d := remove u.2 u.1
  branches d.core d.ports

def tree (V : Type*) [DecidableEq V] : WarmCavityMessages.Tree (Node V) :=
  ⟨children,unary⟩

/-- The exact signed graph marginal satisfies one integer message-tree step. -/
theorem recursion [Fintype V] [DecidableEq V] (u : Node V) :
    odds u.1 u.2 = WarmCavityMessages.aggregate (WarmCavityMessages.odds (unary u))
      (children u) (fun c => odds c.1 c.2) := by
  obtain ⟨G,v⟩ := u
  let d := remove v G
  have h0 : 2 * sector G v false = (d.field.off:ℚ) * total (absorb d.ports false d.core) :=
    sector_remove G v false
  have h1 : 2 * sector G v true = (d.field.on:ℚ) * total (absorb d.ports true d.core) :=
    sector_remove G v true
  change sector G v true / sector G v false = (d.field.on:ℚ)/d.field.off *
    ((branches d.core d.ports).map (fun c => WarmCavityMessages.factor c.1 (odds c.2.1 c.2.2))).prod
  rw [← telescope]
  have a := sector_pos G v false
  have b := total_pos (absorb d.ports false d.core)
  have c : (0:ℚ)<d.field.off := by exact_mod_cast d.field.off_pos
  field_simp
  linear_combination (sector G v false)*h1 - (sector G v true)*h0

end PhysicalPnp.WarmCavityGraph
