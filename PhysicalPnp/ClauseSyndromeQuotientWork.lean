import PhysicalPnp.ClauseSyndromeQuotientReader
import PhysicalPnp.ClauseSyndromeFiberIndexed

/-! Count pivot inspections and projected signals in the actual elimination
schedule. Charge signal sets with at most r names under indexed word/list
operations. The residual solver has a separate budget based on the number
of dependencies among the columns which actually survive. -/
namespace PhysicalPnp.ClauseSyndrome.Quotient.Work

def inspect : List (Cell r)→Counted (Option (Frame r))
  | []=>⟨none,0⟩
  | c::cs=>match binary c with
    | some a=>⟨some ⟨[],c,a,cs⟩,1⟩
    | none=>
      let out:=inspect cs
      ⟨out.value.map (fun f=>{f with before:=c::f.before}),out.calls+1⟩

theorem inspect_spec (cs : List (Cell r)) :
    (inspect cs).value=locate cs ∧ (inspect cs).calls≤cs.length := by
  induction cs with
  | nil=>simp [inspect,locate]
  | cons c cs ih=>cases h : binary c <;> simp [inspect,locate,h,ih.1,ih.2]

structure Setup (r : ℕ) where
  value : Plan r
  inspections : ℕ
  signals : ℕ

def present : ℕ→List (Cell r)→Signal r→Setup r
  | 0,cs,t=>⟨.last cs t,0,0⟩
  | fuel+1,cs,t=>
    let visit:=inspect cs
    match visit.value with
    | none=>⟨.last cs t,visit.calls,0⟩
    | some f=>
      let next:=f.next
      let out:=present fuel next (project f.column t)
      ⟨.pivot f t out.value,visit.calls+out.inspections,2*next.length+1+out.signals⟩

theorem present_value (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) :
    (present fuel cs t).value=build fuel cs t := by
  induction fuel generalizing cs t with
  | zero=>rfl
  | succ fuel ih=>cases h : locate cs <;> simp [present,build,(inspect_spec _).1,h,ih]

theorem present_counts (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) :
    (present fuel cs t).inspections≤fuel*cs.length ∧
    (present fuel cs t).signals≤fuel*(2*cs.length+1) := by
  induction fuel generalizing cs t with
  | zero=>simp [present]
  | succ fuel ih=>
    have visit:=inspect_spec cs
    cases h : locate cs with
    | none=>simp only [present,visit.1,h,Nat.add_mul,one_mul]
            exact ⟨visit.2.trans (Nat.le_add_left _ _),by omega⟩
    | some f=>
      have sz:=shrinks f
      rw [(located _ _ h).1] at sz
      have le : f.next.length≤cs.length := by omega
      obtain ⟨i,p⟩:=ih f.next (project f.column t)
      have i' := i.trans (Nat.mul_le_mul_left fuel le)
      have p' := p.trans (Nat.mul_le_mul_left fuel (show 2*f.next.length+1≤2*cs.length+1 by omega))
      simp only [present,visit.1,h,Nat.add_mul,one_mul]
      constructor <;> omega

/-- This allowance covers the setup and restoration of one frame. A pass scans
at most m cells to find the first binary action, projects both columns per
survivor and one target, and saves the remaining list and the insertion slot.
On restoration it reads the chosen column per survivor and inserts one action
in at most m list steps. Comparisons, minimum selection, copying, and symmetric
difference of sets on Fin r fit within quadratic scans on their stored names. -/
def stage (r m : ℕ) := 64*(r+1)^2*(m+1)

def cost : Plan r→ℕ
  | .last cs _=>stage r cs.length
  | .pivot f _ p=>stage r f.original.length+cost p

theorem plan_cost (fuel : ℕ) (cs : List (Cell r)) (t : Signal r) :
    cost (build fuel cs t)≤(fuel+1)*stage r cs.length := by
  induction fuel generalizing cs t with
  | zero=>simp [build,cost]
  | succ fuel ih=>
    cases h : locate cs with
    | none=>simp only [build,h,cost,Nat.add_mul,one_mul]; omega
    | some f=>
      have shape:=(located _ _ h).1
      have sz:=shrinks f
      rw [shape] at sz
      have le : f.next.length≤cs.length:=by omega
      have price : stage r f.next.length≤stage r cs.length := by unfold stage; gcongr
      have charge:=(ih f.next (project f.column t)).trans (Nat.mul_le_mul_left (fuel+1) price)
      simp only [build,h,cost,shape]
      rw [Nat.succ_mul (fuel+1)]
      omega

def remainder : List (Cell r)→Signal r→Axis.Work.Run (Option (List Choice))
  | [],t=>⟨if t=∅ then some [] else none,0⟩
  | c::cs,t=>Fiber.Indexed.measure (c::cs) t

def residualBudget : List (Cell r)→ℕ
  | []=>0
  | c::cs=>
    let xs:=Independent.basis (c::cs)
    Fiber.Indexed.budget r (cs.length+1) xs.length (Fiber.excess xs)

theorem remainder_cost (cs : List (Cell r)) (t : Signal r) :
    (remainder cs t).value=finish cs t ∧ (remainder cs t).work≤residualBudget cs := by
  cases cs with
  | nil=>exact ⟨rfl,le_rfl⟩
  | cons c cs=>exact ⟨Fiber.Indexed.value ..,Fiber.Indexed.bound ..⟩

def measure (cs : List (Cell r)) (t : Signal r) : Axis.Work.Run (Option (List Choice)) :=
  let p:=(present cs.length cs t).value
  let leaf:=p.leaf
  let out:=remainder leaf.1 leaf.2
  ⟨out.value.bind p.restore,cost p+out.work⟩

theorem value (cs : List (Cell r)) (t : Signal r) : (measure cs t).value=solve cs t := by
  simp [measure,present_value,solve,runWith,prepare,(remainder_cost _ _).1]

theorem bound (cs : List (Cell r)) (t : Signal r) :
    (measure cs t).work≤(cs.length+1)*stage r cs.length+residualBudget (prepare cs t).leaf.1 := by
  simp only [measure,present_value,prepare]
  exact Nat.add_le_add (plan_cost ..) (remainder_cost _ _).2

theorem empty_bound (cs : List (Cell r)) (t : Signal r) (gone : (prepare cs t).leaf.1=[]) :
    (measure cs t).work≤64*(r+1)^2*(cs.length+1)^2 := by
  have w:=bound cs t
  rw [gone] at w
  change (measure cs t).work≤(cs.length+1)*stage r cs.length+0 at w
  rw [Nat.add_zero] at w
  apply w.trans_eq
  unfold stage; ring

end PhysicalPnp.ClauseSyndrome.Quotient.Work
