import PhysicalPnp.ParsimoniousCNF
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! A bounded-degree, arity-three factor system with a single reference-spin bond. -/

namespace PhysicalPnp.LocalReferenceSpin

open Std.Sat
open scoped BigOperators

abbrev Formula (n : ℕ) := CNF (Fin n)
abbrev ClauseId (F : Formula n) := Fin F.length
abbrev Occ (F : Formula n) := (c : ClauseId F) × Fin F[c].length

def literal (F : Formula n) (o : Occ F) : Fin n × Bool := F[o.1][o.2]

def allOccurrences (F : Formula n) : List (Occ F) :=
  (List.finRange F.length).flatMap (fun c => (List.finRange F[c].length).map (Sigma.mk c))

def uses (F : Formula n) (i : Fin n) := (allOccurrences F).filter fun o => (literal F o).1 == i

private theorem in_uses (F : Formula n) (o : Occ F) : o ∈ uses F (literal F o).1 := by
  rcases o with ⟨c,k⟩
  simp [uses,allOccurrences]

private def useIndex (F : Formula n) (o : Occ F) : Fin (uses F (literal F o).1).length :=
  ⟨_,List.idxOf_lt_length_iff.mpr (in_uses F o)⟩

abbrev Wire (F : Formula n) := (i : Fin n) × Fin ((uses F i).length+1)
abbrev Acc (F : Formula n) := (c : ClauseId F) × Fin (F[c].length+1)
abbrev Spin (F : Formula n) := Fin (n+F.length+2) ⊕ Wire F ⊕ Acc F

def sw (F : Formula n) (i : Fin (n+F.length+2)) : Spin F := .inl i
def wire (F : Formula n) (i : Fin n) (k : Fin ((uses F i).length+1)) : Spin F := .inr (.inl ⟨i,k⟩)
def acc (F : Formula n) (c : ClauseId F) (k : Fin (F[c].length+1)) : Spin F := .inr (.inr ⟨c,k⟩)
def reference (F : Formula n) : Spin F := sw F 0

def socket (F : Formula n) (o : Occ F) : Spin F := wire F (literal F o).1 (useIndex F o).succ
private def lockSite (F : Formula n) (i : Fin n) : Fin (n+F.length+2) := ⟨i.val+1,by omega⟩
private def guardSite (F : Formula n) (c : ClauseId F) : Fin (n+F.length+2) := ⟨n+c.val+1,by omega⟩

inductive Factor (F : Formula n) where
  | switchBond (k : Fin (n+F.length+1))
  | wireBond (i : Fin n) (k : Fin (uses F i).length)
  | lock (i : Fin n)
  | seed (c : ClauseId F)
  | gate (o : Occ F)
  | guard (c : ClauseId F)
  deriving DecidableEq, Fintype

def sites (F : Formula n) : Factor F → List (Spin F)
  | .switchBond k => [sw F k.castSucc,sw F k.succ]
  | .wireBond i k => [wire F i k.castSucc,wire F i k.succ]
  | .lock i => [sw F (lockSite F i),wire F i 0]
  | .seed c => [acc F c 0]
  | .gate ⟨c,k⟩ => [acc F c k.castSucc,socket F ⟨c,k⟩,acc F c k.succ]
  | .guard c => [sw F (guardSite F c),acc F c (Fin.last _)]

def check (F : Formula n) (s : Spin F → Bool) : Factor F → Bool
  | .switchBond k => s (sw F k.castSucc) == s (sw F k.succ)
  | .wireBond i k => s (wire F i k.castSucc) == s (wire F i k.succ)
  | .lock i => s (sw F (lockSite F i)) || !s (wire F i 0)
  | .seed c => !s (acc F c 0)
  | .gate ⟨c,k⟩ => s (acc F c k.succ) ==
      (s (acc F c k.castSucc) || (s (socket F ⟨c,k⟩) == (literal F ⟨c,k⟩).2))
  | .guard c => !s (sw F (guardSite F c)) || s (acc F c (Fin.last _))

def energy (F : Formula n) (s : Spin F → Bool) := (Finset.univ.filter (fun f => check F s f = false)).card

def cap (F : Formula n) := Fintype.card (Factor F)

theorem energy_le (F : Formula n) (s : Spin F → Bool) : energy F s ≤ cap F := Finset.card_le_univ _

@[simp] theorem energy_zero (F : Formula n) (s : Spin F → Bool) :
    energy F s = 0 ↔ ∀ f, check F s f = true := by
  simp [energy,Finset.card_eq_zero,Finset.eq_empty_iff_forall_not_mem]

abbrev GroundAt (F : Formula n) (b : Bool) := {s : Spin F → Bool // energy F s = 0 ∧ s (reference F) = b}
abbrev Sector (F : Formula n) (b : Bool) := {s : Spin F → Bool // s (reference F)=b}

def sectorEquiv (F : Formula n) (b : Bool) :
    Sector F b ≃ ({v : Spin F // v ≠ reference F} → Bool) where
  toFun s v := s.val v.val
  invFun h := ⟨fun v => if eq : v = reference F then b else h ⟨v,eq⟩,by simp⟩
  left_inv s := Subtype.ext (funext fun v => by by_cases eq : v=reference F <;> simp [eq,s.property])
  right_inv h := funext fun v => by simp [v.property]

theorem sector_sizes (F : Formula n) : Fintype.card (Sector F false) = Fintype.card (Sector F true) :=
  Fintype.card_congr ((sectorEquiv F false).trans (sectorEquiv F true).symm)

private def partialOr (F : Formula n) (x : Fin n → Bool) (c : ClauseId F) (k : ℕ) :=
  (F[c].take k).any fun l => x l.1 == l.2

private theorem or_next (F : Formula n) (x : Fin n → Bool) (c : ClauseId F) (k : Fin F[c].length) :
    partialOr F x c (k.val+1) = (partialOr F x c k.val || (x (literal F ⟨c,k⟩).1 == (literal F ⟨c,k⟩).2)) := by
  unfold partialOr literal
  rw [List.take_succ_eq_append_getElem k.isLt]
  simp only [List.any_append,List.any_cons,List.any_nil,Bool.or_false]
  rfl

def extend (F : Formula n) (b : Bool) (x : Fin n → Bool) : Spin F → Bool
  | .inl _ => b
  | .inr (.inl w) => x w.1
  | .inr (.inr u) => partialOr F x u.1 u.2

private def baseBits (F : Formula n) (s : Spin F → Bool) (i : Fin n) := s (wire F i 0)

private theorem chain {k} (v : Fin (k+1) → Bool)
    (same : ∀ i : Fin k, v i.castSucc = v i.succ) (j : Fin (k+1)) : v j = v 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih => exact (same i).symm.trans ih

private theorem formula_all (F : Formula n) (x : Fin n → Bool) :
    F.eval x = true ↔ ∀ c : ClauseId F, F[c].eval x = true := by
  simp [CNF.eval,List.all_eq_true,List.forall_mem_iff_getElem,Fin.forall_iff]

private theorem extend_ground (F : Formula n) (b : Bool) (x : Fin n → Bool)
    (inactive : b=false → ∀ i, x i=false) (active : b=true → F.eval x = true) :
    energy F (extend F b x) = 0 := by
  rw [energy_zero]
  intro f
  cases f with
  | switchBond k | wireBond _ k => simp [check,sw,wire,extend]
  | lock i => cases b <;> simp_all [check,sw,wire,extend]
  | seed c => rfl
  | gate o =>
    rcases o with ⟨c,k⟩
    simp [check,extend,acc,socket,wire,or_next]
  | guard c =>
    cases b with
    | false => rfl
    | true =>
      have hc := (formula_all F x).mp (active rfl) c
      simpa [check,extend,sw,acc,partialOr,CNF.Clause.eval] using hc

private theorem canonical (F : Formula n) (s : Spin F → Bool) (zero : energy F s=0) :
    s = extend F (s (reference F)) (baseBits F s) := by
  have good := (energy_zero ..).mp zero
  have signals (j) : s (sw F j) = s (reference F) :=
    chain (fun k => s (sw F k)) (fun k => beq_iff_eq.mp (good (.switchBond k))) j
  have wires (i) (j) : s (wire F i j) = baseBits F s i :=
    chain (fun k => s (wire F i k)) (fun k => beq_iff_eq.mp (good (.wireBond i k))) j
  have accum (c : ClauseId F) (j : Fin (F[c].length+1)) :
      s (acc F c j) = partialOr F (baseBits F s) c j := by
    induction j using Fin.induction with
    | zero => simpa [check,partialOr] using good (.seed c)
    | succ k ih =>
      have step := beq_iff_eq.mp (good (.gate ⟨c,k⟩))
      change s (acc F c k.succ) =
        (s (acc F c k.castSucc) || (s (wire F _ _) == (literal F ⟨c,k⟩).2)) at step
      rw [ih,wires] at step
      simpa only [Fin.val_succ,or_next] using step
  funext v
  rcases v with j | (⟨i,k⟩ | ⟨c,k⟩)
  · exact signals j
  · exact wires i k
  · exact accum c k

private theorem allowed (F : Formula n) (b : Bool) (x : Fin n → Bool) (h : energy F (extend F b x)=0) :
    (b=false → ∀ i, x i=false) ∧ (b=true → F.eval x=true) := by
  have good := (energy_zero ..).mp h
  constructor
  · rintro rfl i
    simpa [check,extend,sw,wire] using good (.lock i)
  · rintro rfl
    apply (formula_all ..).mpr
    intro c
    simpa [check,extend,sw,acc,partialOr,CNF.Clause.eval] using good (.guard c)

private theorem pinned (F : Formula n) (b : Bool) (s : GroundAt F b) :
    s.val = extend F b (baseBits F s.val) := by
  simpa only [s.property.2] using canonical F s.val s.property.1

def activeEquiv (F : Formula n) : GroundAt F true ≃ ParsimoniousCNF.Models F where
  toFun s := ⟨baseBits F s.val,(allowed F true _ ((pinned F true s) ▸ s.property.1)).2 rfl⟩
  invFun x := ⟨extend F true x.val,extend_ground F true x.val (by simp) (fun _ => x.property),rfl⟩
  left_inv s := Subtype.ext (pinned F true s).symm
  right_inv _ := rfl

def inactiveEquiv (F : Formula n) : GroundAt F false ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨extend F false (fun _ => false),extend_ground F false _ (by simp) (by simp),rfl⟩
  left_inv s := by
    apply Subtype.ext
    have allFalse := (allowed F false _ ((pinned F false s) ▸ s.property.1)).1 rfl
    have eq : baseBits F s.val = fun _ => false := funext allFalse
    exact ((pinned F false s).trans (congrArg (extend F false) eq)).symm
  right_inv _ := rfl

theorem ground_false (F : Formula n) : Fintype.card (GroundAt F false) = 1 := by
  simpa using Fintype.card_congr (inactiveEquiv F)

theorem ground_true (F : Formula n) :
    Fintype.card (GroundAt F true) = Fintype.card (ParsimoniousCNF.Models F) :=
  Fintype.card_congr (activeEquiv F)

/-- The printed number of literal occurrences includes repetitions and both polarities. -/
def literalCount (F : Formula n) := (F.map List.length).sum

private theorem sum_clause_lengths (F : Formula n) :
    (∑ c : ClauseId F, F[c].length) = literalCount F := by
  rw [← List.sum_ofFn]
  have mapped : (List.ofFn (fun c : ClauseId F => F[c].length)) = F.map List.length := by
    rw [show (fun c : ClauseId F => F[c].length) = List.length ∘ (fun c : ClauseId F => F[c]) from rfl,
      ← List.map_ofFn]
    simp
  rw [mapped,literalCount]

private theorem occurrences_length (F : Formula n) : (allOccurrences F).length = literalCount F := by
  simp only [allOccurrences,List.length_flatMap,List.length_map,List.length_finRange]
  rw [← sum_clause_lengths,← List.sum_ofFn]
  congr 1
  rw [← List.ofFn_id,List.map_ofFn]
  rfl

private theorem count_uses (F : Formula n) :
    (∑ i : Fin n, (uses F i).length) = literalCount F := by
  have partition (l : List (Occ F)) :
      (∑ i : Fin n, (l.filter (fun o => (literal F o).1 == i)).length) = l.length := by
    induction l with
    | nil => simp
    | cons o os ih =>
      have item (i : Fin n) : ((o::os).filter (fun u => (literal F u).1 == i)).length =
          (if (literal F o).1=i then 1 else 0) + (os.filter (fun u => (literal F u).1 == i)).length := by
        by_cases eq : (literal F o).1=i <;> simp [List.filter_cons,eq,Nat.add_comm]
      simp_rw [item]
      rw [Finset.sum_add_distrib,ih]
      simp [Nat.add_comm]
  exact (partition _).trans (occurrences_length F)

private abbrev FactorCode (F : Formula n) :=
  Fin (n+F.length+1) ⊕ ((i : Fin n) × Fin (uses F i).length) ⊕ Fin n ⊕ ClauseId F ⊕ Occ F ⊕ ClauseId F

private def factorEquiv (F : Formula n) : Factor F ≃ FactorCode F where
  toFun
    | .switchBond k => .inl k
    | .wireBond i k => .inr (.inl ⟨i,k⟩)
    | .lock i => .inr (.inr (.inl i))
    | .seed c => .inr (.inr (.inr (.inl c)))
    | .gate o => .inr (.inr (.inr (.inr (.inl o))))
    | .guard c => .inr (.inr (.inr (.inr (.inr c))))
  invFun
    | .inl k => .switchBond k
    | .inr (.inl ⟨i,k⟩) => .wireBond i k
    | .inr (.inr (.inl i)) => .lock i
    | .inr (.inr (.inr (.inl c))) => .seed c
    | .inr (.inr (.inr (.inr (.inl o)))) => .gate o
    | .inr (.inr (.inr (.inr (.inr c)))) => .guard c
  left_inv f := by cases f <;> rfl
  right_inv z := by rcases z with _|(_|(_|(_|(_|_)))); all_goals rfl

theorem spin_count (F : Formula n) : Fintype.card (Spin F) = 2*n+2*F.length+2*literalCount F+2 := by
  simp [Spin,Wire,Acc,ClauseId,Fintype.card_sigma,Finset.sum_add_distrib,count_uses,sum_clause_lengths,literalCount]
  omega

theorem factor_count (F : Formula n) : cap F = 2*n+3*F.length+2*literalCount F+1 := by
  rw [cap,Fintype.card_congr (factorEquiv F)]
  simp [FactorCode,Occ,Fintype.card_sigma,ClauseId,count_uses,sum_clause_lengths,literalCount]
  omega

theorem arity_le (F : Formula n) (f : Factor F) : (sites F f).length ≤ 3 := by
  cases f <;> simp [sites]

theorem sites_nodup (F : Formula n) (f : Factor F) : (sites F f).Nodup := by
  have near {k : ℕ} (j : Fin k) : j.castSucc ≠ j.succ := by
    intro eq
    have h : j.val = j.val + 1 := congrArg Fin.val eq
    omega
  cases f <;> simp [sites,sw,wire,acc,socket,near]

/-- Each factor really depends only on its listed incident spins. -/
theorem check_local (F : Formula n) (f : Factor F) (s t : Spin F → Bool)
    (h : ∀ u ∈ sites F f, s u=t u) : check F s f = check F t f := by
  cases f <;> simp_all [sites,check]

/-- The readout is the endpoint of the first equality, also for the empty formula. -/
theorem reference_incident (F : Formula n) (f : Factor F) :
    reference F ∈ sites F f ↔ f=.switchBond 0 := by
  cases f with
  | switchBond k =>
    simp only [sites,reference,sw,List.mem_cons,List.not_mem_nil,or_false,Sum.inl.injEq,Factor.switchBond.injEq]
    constructor
    · rintro (eq|eq)
      · exact Fin.ext (congrArg Fin.val eq).symm
      · have absurd : 0 = k.val+1 := congrArg Fin.val eq
        omega
    · rintro rfl; exact Or.inl (Fin.ext rfl)
  | wireBond i k | lock i | seed i | gate i | guard i =>
    simp [sites,reference,sw,wire,socket,acc,lockSite,guardSite,Fin.ext_iff]

private def outgoing {k : ℕ} (j : Fin (k+1)) : Option (Fin k) :=
  if h : j.val<k then some ⟨j.val,h⟩ else none

private def incoming {k : ℕ} (j : Fin (k+1)) : Option (Fin k) :=
  if h : 0<j.val then some ⟨j.val-1,by have := j.isLt; omega⟩ else none

@[simp] private theorem outgoing_cast {k} (i : Fin k) : outgoing i.castSucc = some i := by
  simp [outgoing,i.isLt]

@[simp] private theorem incoming_succ {k} (i : Fin k) : incoming i.succ = some i := by
  simp [incoming]

private def switchUse (F : Formula n) (k : Fin (n+F.length+2)) : Option (Factor F) :=
  if h : 1 ≤ k.val ∧ k.val ≤ n then some (.lock ⟨k.val-1,by omega⟩)
  else if h : n < k.val ∧ k.val ≤ n+F.length then some (.guard ⟨k.val-n-1,by omega⟩)
  else none

private theorem switch_lock (F : Formula n) (i : Fin n) : switchUse F (lockSite F i) = some (.lock i) := by
  simp [switchUse,lockSite,show i.val+1 ≤ n from i.isLt]

private theorem switch_guard (F : Formula n) (c : ClauseId F) :
    switchUse F (guardSite F c) = some (.guard c) := by
  have inBounds := c.isLt
  simp [switchUse,guardSite,show ¬n+c.val+1≤n by omega,show n<n+c.val+1 by omega,
    show n+c.val+1≤n+F.length by omega,Nat.add_sub_cancel_left]
  apply Fin.ext; dsimp only; omega

private def extraWire (F : Formula n) (i : Fin n) (k : Fin ((uses F i).length+1)) : Option (Factor F) :=
  if k.val=0 then some (.lock i) else ((uses F i)[k.val-1]?).map Factor.gate

private theorem wire_use (F : Formula n) (o : Occ F) :
    extraWire F (literal F o).1 (useIndex F o).succ = some (.gate o) := by
  simp [extraWire,useIndex,List.getElem?_idxOf (in_uses F o)]

/-- Three possible factor ports at every spin. Missing ports remain explicit. -/
def neighbor (F : Formula n) (s : Spin F) (k : Fin 3) : Option (Factor F) := match s with
  | .inl j => if k=0 then (outgoing j).map Factor.switchBond
    else if k=1 then (incoming j).map Factor.switchBond else switchUse F j
  | .inr (.inl ⟨i,j⟩) => if k=0 then (outgoing j).map (Factor.wireBond i)
    else if k=1 then (incoming j).map (Factor.wireBond i) else extraWire F i j
  | .inr (.inr ⟨c,j⟩) => if k=0 then
      some ((outgoing j).elim (.guard c) (fun t => .gate ⟨c,t⟩))
    else if k=1 then some ((incoming j).elim (.seed c) (fun t => .gate ⟨c,t⟩)) else none

theorem incident_port (F : Formula n) (f : Factor F) (s : Spin F) (touches : s ∈ sites F f) :
    ∃ k : Fin 3, neighbor F s k = some f := by
  cases f with
  | switchBond j =>
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at touches
    rcases touches with rfl|rfl
    · exact ⟨0,by simp [neighbor,sw]⟩
    · exact ⟨1,by simp [neighbor,sw]⟩
  | wireBond i j =>
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at touches
    rcases touches with rfl|rfl
    · exact ⟨0,by simp [neighbor,wire]⟩
    · exact ⟨1,by simp [neighbor,wire]⟩
  | lock i =>
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at touches
    rcases touches with rfl|rfl
    · exact ⟨2,by simp [neighbor,sw,switch_lock]⟩
    · exact ⟨2,by simp [neighbor,wire,extraWire]⟩
  | seed c =>
    obtain rfl := List.mem_singleton.mp touches
    exact ⟨1,by simp [neighbor,acc,incoming,Option.elim]⟩
  | gate o =>
    rcases o with ⟨c,j⟩
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at touches
    rcases touches with rfl|rfl|rfl
    · exact ⟨0,by simp [neighbor,acc,Option.elim]⟩
    · exact ⟨2,by simp [neighbor,socket,wire,wire_use]⟩
    · exact ⟨1,by simp [neighbor,acc,Option.elim]⟩
  | guard c =>
    simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at touches
    rcases touches with rfl|rfl
    · exact ⟨2,by simp [neighbor,sw,switch_guard]⟩
    · exact ⟨0,by simp [neighbor,acc,outgoing,Option.elim]⟩

def touches (F : Formula n) (s : Spin F) (f : Factor F) := (sites F f).any fun u => decide (u=s)

@[simp] theorem touches_iff (F : Formula n) (s : Spin F) (f : Factor F) :
    touches F s f = true ↔ s ∈ sites F f := by simp [touches]

def degree (F : Formula n) (s : Spin F) := (Finset.univ.filter (fun f : Factor F => touches F s f = true)).card

theorem degree_le (F : Formula n) (s : Spin F) : degree F s ≤ 3 := by
  let port := fun k : Fin 3 => (neighbor F s k).getD (.switchBond 0)
  have covered : Finset.univ.filter (fun f : Factor F => touches F s f = true) ⊆ Finset.univ.image port := by
    intro f hf
    obtain ⟨k,h⟩ := incident_port F f s ((touches_iff ..).mp (Finset.mem_filter.mp hf).2)
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,by simp [port,h]⟩
  exact (Finset.card_le_card covered).trans (Finset.card_image_le.trans (by simp))

theorem reference_degree (F : Formula n) : degree F (reference F) = 1 := by
  have exactSet : Finset.univ.filter (fun f : Factor F => touches F (reference F) f=true) = {.switchBond 0} := by
    ext f; simp [reference_incident]
  rw [degree,exactSet,Finset.card_singleton]

/-- Flip the readout while retaining the assignment at every other spin. -/
def flipReference (F : Formula n) (s : Spin F → Bool) := Function.update s (reference F) (!(s (reference F)))

theorem other_checks (F : Formula n) (s : Spin F → Bool) (f : Factor F) (h : f≠.switchBond 0) :
    check F (flipReference F s) f = check F s f := by
  apply check_local
  intro v hv
  have away : v ≠ reference F := by rintro rfl; exact h ((reference_incident ..).mp hv)
  exact Function.update_of_ne away _ _

private theorem direct_flip (F : Formula n) (s : Spin F → Bool) :
    check F (flipReference F s) (.switchBond 0) = !(check F s (.switchBond 0)) := by
  let neighborSpin := sw F (Fin.succ (0 : Fin (n+F.length+1)))
  have apart : neighborSpin ≠ reference F := by
    intro eq
    have no : (1 : ℕ)=0 := congrArg Fin.val (Sum.inl.inj eq)
    contradiction
  change (flipReference F s (reference F) == flipReference F s neighborSpin) = !(s (reference F) == s neighborSpin)
  simp only [flipReference,Function.update_self,Function.update_of_ne apart]
  cases s (reference F) <;> cases s neighborSpin <;> rfl

private def awayEnergy (F : Formula n) (s : Spin F → Bool) :=
  ((Finset.univ.erase (Factor.switchBond (F:=F) 0)).filter (fun f => check F s f=false)).card

private theorem split_energy (F : Formula n) (s : Spin F → Bool) :
    energy F s = awayEnergy F s + if check F s (.switchBond 0) then 0 else 1 := by
  let bond : Factor F := .switchBond 0
  have full : insert bond (Finset.univ.erase bond) = Finset.univ := Finset.insert_erase (Finset.mem_univ _)
  unfold energy
  rw [← full]
  change _ = ((Finset.univ.erase bond).filter _).card + if check F s bond then 0 else 1
  rw [Finset.filter_insert]
  cases bit : check F s bond <;> simp [bit,Nat.add_comm]

/-- With every other spin fixed, the two pinned energies differ by exactly one. -/
theorem flip_energy (F : Formula n) (s : Spin F → Bool) :
    if check F s (.switchBond 0) then energy F (flipReference F s) = energy F s+1
    else energy F s = energy F (flipReference F s)+1 := by
  have same : awayEnergy F (flipReference F s) = awayEnergy F s := by
    unfold awayEnergy
    congr 1
    ext f
    by_cases h : f=Factor.switchBond (F:=F) 0
    · simp [h]
    · simp [h,other_checks F s f h]
  rw [split_energy F (flipReference F s),split_energy F s,direct_flip,same]
  cases check F s (.switchBond 0) <;> simp

theorem verifier_ground (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t) :
    Fintype.card (GroundAt (ParsimoniousCNF.verifierCNF V x w t) true) =
      Fintype.card (Thermal.AcceptingCertificates V x w t) :=
  (ground_true _).trans (ParsimoniousCNF.model_count V x w t total)

/-- The empty conjunction, an empty clause, and a repeated variable with one free variable. -/
theorem edge_controls :
    Fintype.card (GroundAt ([] : Formula 0) false) = 1 ∧
    Fintype.card (GroundAt ([] : Formula 0) true) = 1 ∧
    Fintype.card (GroundAt ([[]] : Formula 0) true) = 0 ∧
    Fintype.card (GroundAt ([[(0,true), (0,true)]] : Formula 2) true) = 2 := by
  simp only [ground_true,ground_false,true_and]
  decide

end PhysicalPnp.LocalReferenceSpin
