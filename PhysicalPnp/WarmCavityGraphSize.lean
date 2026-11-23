import PhysicalPnp.WarmCavityGraphTree
import PhysicalPnp.WarmCavityMessagesCost

/-! Strict decrease of actual graph record count at every child. Each new
unary record stores two numbers in {3,4}; a removed site's accumulated
unary field has at most twice the graph record count plus one binary digits. -/

namespace PhysicalPnp.WarmCavityGraph

def SmallTerm : Term V → Prop
  | .field _ h => h.off ≤ 4 ∧ h.on ≤ 4
  | .bond .. => True

def Small (G : Graph V) := ∀ t∈G, SmallTerm t

theorem weight_le_four (s a b : Bool) : bondWeight s a b ≤ 4 := by
  unfold bondWeight
  split <;> decide

theorem small_freeze (p : Port V) (b : Bool) : SmallTerm (freeze p b) :=
  ⟨weight_le_four ..,weight_le_four ..⟩

private theorem role_small [DecidableEq V] (v : V) {t : Term V} (h : SmallTerm t) :
    match classify v t with
    | .keep u => SmallTerm u
    | .localField f => f.off≤4 ∧ f.on≤4
    | .port _ => True := by
  cases t with
  | field i f => by_cases p : i=v <;> simp [classify,p,SmallTerm] at h ⊢ <;> exact h
  | bond i j s =>
    by_cases p : i=v <;> by_cases q : j=v <;> simp [classify,p,q,loopField,SmallTerm,weight_le_four]

theorem core_ports_length [DecidableEq V] (G : Graph V) (v : V) :
    (remove v G).core.length + (remove v G).ports.length ≤ G.length := by
  induction G with
  | nil => rfl
  | cons t ts ih =>
    cases h : classify v t <;> simp only [remove,h,insert,List.length_cons] <;> omega

private theorem branches_size (G : Graph V) (ps : List (Port V)) {e : Bool × Node V} (h : e∈branches G ps) :
    e.2.1.length + 1 = G.length+ps.length := by
  induction ps generalizing G with
  | nil => simp [branches] at h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl|later
    · simp [absorb]
      omega
    · have size := ih _ later
      simp only [List.length_cons] at size ⊢
      omega

theorem child_length [DecidableEq V] (u : Node V) (e : Bool × Node V) (mem : e∈children u) :
    e.2.1.length < u.1.length := by
  have h := branches_size _ _ mem
  have r := core_ports_length u.1 u.2
  omega

private theorem cons_small {t : Term V} {l : Graph V} (h : SmallTerm t) (hs : Small l) : Small (t::l) := by
  intro a mem
  rcases List.mem_cons.mp mem with rfl|ha
  · exact h
  · exact hs a ha

theorem frame_small [DecidableEq V] (G : Graph V) (v : V) (hs : Small G) :
    Small (remove v G).core ∧
      (remove v G).field.off ≤ 4^G.length ∧ (remove v G).field.on ≤ 4^G.length := by
  induction G with
  | nil => simp [Small,remove,Unary.unit]
  | cons t ts ih =>
    obtain ⟨core,lo,hi⟩ := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    have target := role_small v (hs t List.mem_cons_self)
    have grow := Nat.pow_le_pow_right (by decide : 0 < 4) (Nat.le_succ ts.length)
    cases r : classify v t with
    | keep u =>
      rw [r] at target
      simp only [remove,r,insert,List.length_cons]
      exact ⟨cons_small target core,lo.trans grow,hi.trans grow⟩
    | localField f =>
      rw [r] at target
      simp only [remove,r,insert,Unary.mul,List.length_cons,pow_succ']
      exact ⟨core,Nat.mul_le_mul target.1 lo,Nat.mul_le_mul target.2 hi⟩
    | port p =>
      simp only [remove,r,insert,List.length_cons]
      exact ⟨core,lo.trans grow,hi.trans grow⟩

theorem unary_bound [DecidableEq V] (u : Node V) (h : Small u.1) :
    WarmCavityMessages.Bounded (4^u.1.length) (unary u) :=
  (frame_small u.1 u.2 h).2

private theorem absorb_small (ps : List (Port V)) (b : Bool) {G : Graph V} (h : Small G) :
    Small (absorb ps b G) := by
  induction ps with
  | nil => exact h
  | cons p ps ih => exact cons_small (small_freeze ..) ih

private theorem branch_small (G : Graph V) (ps : List (Port V)) {e : Bool × Node V} (mem : e ∈ branches G ps)
    (h : Small G) : Small e.2.1 := by
  induction ps generalizing G with
  | nil => simp [branches] at mem
  | cons p ps ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact absorb_small _ _ h
    · exact ih _ later (cons_small (small_freeze ..) h)

theorem child_small [DecidableEq V] (u : Node V) (e : Bool × Node V) (mem : e∈children u)
    (h : Small u.1) : Small e.2.1 := branch_small _ _ mem (frame_small u.1 u.2 h).1

end PhysicalPnp.WarmCavityGraph
