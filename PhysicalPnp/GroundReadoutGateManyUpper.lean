import PhysicalPnp.GroundReadoutGateSoundLowerCore

/-! Parallel binary apparatuses tested on one given visible row. One
apparatus checks all forward implications in the disjunction gates. Each
remaining apparatus detects the exceptional illegal row in either of two
blocks. The final classical circuit negates the disjunction of these flags
and combines it with the first result. -/

namespace PhysicalPnp.GroundReadoutGateManyUpper

open GroundReadoutMajority (Ground Probe read)
open GroundReadoutGate (Triple gate)
open GroundReadoutGateError (critical)
open GroundReadoutGateSoundLower (Row Valid)

abbrev Site (b : ℕ) := Fin b × Fin 3
abbrev Tests (b : ℕ) := List (Probe (Site b))

def observe (cs : Tests b) (x : Row b) := cs.all (fun c => c.test x)

def free (b : ℕ) : SignedCut.Network (Site b) (Fin 0) := ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩

/-- The visible sites are literal ports of the free Ising ground state.
All tests in one instrument use the same state. -/
theorem physical (cs : Tests b) (x : Row b) : observe cs x=true ↔
    ∃ s, Ground (free b) (fun _=>0) (fun _ _=>0) 0 (fun j : Fin cs.length => cs.get j) s ∧
      read id (fun _=>false) s=x := by
  have literal (s : Row b) : read id (fun _=>false) s=s := by funext i; exact Bool.false_xor _
  have checks (s : Row b) : observe cs s=true ↔ ∀ j : Fin cs.length, (cs.get j).test s=true := by
    simp only [observe,List.all_eq_true,List.forall_mem_iff_getElem,List.get_eq_getElem,Fin.forall_iff]
  constructor
  · intro h
    exact ⟨x,⟨by simp [SignedGroundMedian.energy],(checks x).mp h⟩,literal x⟩
  · rintro ⟨s,hs,hx⟩
    rw [literal] at hx; subst s
    exact (checks x).mpr hs.2

private def impliesOut (i : Fin b) (p : Fin 3) (v : Bool) : Probe (Site b) :=
  ⟨(i,p),(i,2),fun a z => !(a==v) || z⟩

def forward (sign : Fin b→Bool) : Tests b :=
  (List.finRange b).flatMap fun i => [impliesOut i 0 true,impliesOut i 1 (sign i)]

def ForwardAt (sign : Fin b→Bool) (x : Row b) (i : Fin b) : Prop :=
  ((!x (i,0)) || x (i,2))=true ∧ ((!(x (i,1)==sign i)) || x (i,2))=true

theorem forward_iff (sign : Fin b→Bool) (x : Row b) :
    observe (forward sign) x=true ↔ ∀ i, ForwardAt sign x i := by
  simp [forward,observe,List.all_eq_true,impliesOut,Probe.test,ForwardAt]

def Bad (sign : Fin b→Bool) (x : Row b) (i : Fin b) : Prop :=
  ∀ p, x (i,p)=critical (sign i) 3 p

private theorem row_rule : ∀ (s : Bool) (u : Triple), gate s u=true ↔
    (((!u 0) || u 2)=true ∧ ((!(u 1==s)) || u 2)=true) ∧ ¬∀ p, u p=critical s 3 p := by decide

theorem valid_iff (sign : Fin b→Bool) (x : Row b) :
    Valid sign x ↔ (∀ i, ForwardAt sign x i) ∧ ∀ i, ¬Bad sign x i := by
  constructor
  · intro h
    exact ⟨fun i => ((row_rule _ _).mp (h i)).1,fun i => ((row_rule _ _).mp (h i)).2⟩
  · rintro ⟨f,g⟩ i
    exact (row_rule _ _).mpr ⟨f i,g i⟩

/-- Nine binary tests implement the union of two three-pin patterns.
For an unpaired final block the two indices coincide, which is allowed. -/
def detector (sign : Fin b→Bool) (i j : Fin b) : Tests b :=
  (List.finRange 3).flatMap fun p => (List.finRange 3).map fun q =>
    ⟨(i,p),(j,q),fun a c => (a == critical (sign i) 3 p) || (c == critical (sign j) 3 q)⟩

theorem detector_iff (sign : Fin b→Bool) (x : Row b) (i j : Fin b) :
    observe (detector sign i j) x=true ↔ Bad sign x i ∨ Bad sign x j := by
  have each : observe (detector sign i j) x=true ↔
      ∀ p q, x (i,p)=critical (sign i) 3 p ∨ x (j,q)=critical (sign j) 3 q := by
    simp [detector,observe,List.all_eq_true,Probe.test]
  rw [each]
  constructor
  · intro test
    by_cases h : Bad sign x i
    · exact Or.inl h
    · unfold Bad at h; push_neg at h
      obtain ⟨p,hp⟩ := h
      exact Or.inr (fun q => (test p q).resolve_left hp)
  · rintro (h|h) p q
    · exact Or.inl (h p)
    · exact Or.inr (h q)

def pairs : List α → List (α × α)
  | [] => []
  | [a] => [(a,a)]
  | a::b::l => (a,b)::pairs l

theorem pairs_size : ∀ l : List α, (pairs l).length=(l.length+1)/2
  | [] => by simp [pairs]
  | [a] => by norm_num [pairs]
  | a::b::l => by simp only [pairs,List.length_cons,pairs_size l]; omega

theorem pairs_all (P : α→Prop) : ∀ l : List α,
    (∀ g∈pairs l, P g.1 ∧ P g.2) ↔ ∀ i∈l, P i
  | [] => by simp [pairs]
  | [a] => by simp [pairs]
  | a::b::l => by simp only [pairs,List.forall_mem_cons,pairs_all P l,and_assoc]

def bank (sign : Fin b→Bool) : List (Tests b) :=
  if b=0 then [] else forward sign :: (pairs (List.finRange b)).map (fun g => detector sign g.1 g.2)

def answers (sign : Fin b→Bool) (x : Row b) : List Bool := (bank sign).map (fun cs=>observe cs x)

/-- One OR per stored flag, using a constant false initial value. -/
def anyFlag : List Bool → Bool × ℕ
  | [] => (false,0)
  | h::t =>
    let r := anyFlag t
    (h || r.1,r.2+1)

theorem flag_value (l : List Bool) : (anyFlag l).1=false ↔ ∀ v∈l, v=false := by
  induction l with
  | nil => simp [anyFlag]
  | cons a t ih => simp [anyFlag,ih]

theorem flag_cost (l : List Bool) : (anyFlag l).2=l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [anyFlag,ih]

def decode : List Bool → Bool × ℕ
  | [] => (true,0)
  | good::l =>
    let r := anyFlag l
    (good && !r.1,r.2+2)

theorem decode_exact (sign : Fin b→Bool) (x : Row b) :
    (decode (answers sign x)).1=true ↔ Valid sign x := by
  by_cases zero : b=0
  · subst b
    simp [decode,answers,bank,Valid]
  · simp only [answers,bank,if_neg zero,List.map_cons,decode,Bool.and_eq_true,Bool.not_eq_true',
      forward_iff,flag_value,valid_iff,and_congr_right_iff]
    intro _
    have tests (g : Fin b × Fin b) : observe (detector sign g.1 g.2) x=false ↔
        ¬Bad sign x g.1 ∧ ¬Bad sign x g.2 := by
      rw [← Bool.not_eq_true,detector_iff,not_or]
    simp only [List.forall_mem_map,tests]
    simpa only [List.mem_finRange,true_implies] using
      pairs_all (fun i => ¬Bad sign x i) (List.finRange b)

theorem reading_count (sign : Fin b→Bool) : (bank sign).length=if b=0 then 0 else 1+(b+1)/2 := by
  by_cases zero : b=0 <;> simp [bank,zero,pairs_size,Nat.add_comm]

theorem within_two_per_gate (sign : Fin b→Bool) : (bank sign).length ≤ 2*b := by
  rw [reading_count]
  split <;> omega

theorem decode_cost (sign : Fin b→Bool) (x : Row b) :
    (decode (answers sign x)).2 = if b=0 then 0 else (b+1)/2+2 := by
  by_cases zero : b=0 <;> simp [bank,zero,answers,decode,flag_cost,pairs_size]

theorem probe_count (sign : Fin b→Bool) :
    ((bank sign).map List.length).sum = 2*b + 9*((b+1)/2) := by
  have f : (forward sign).length=2*b := by
    simp [forward,List.length_flatMap,List.ofFn_eq_map.symm,List.sum_ofFn,Nat.mul_comm]
  have d (i j : Fin b) : (detector sign i j).length=9 := rfl
  by_cases zero : b=0
  · subst b; norm_num [bank]
  · simp [bank,zero,f,d,Function.comp_def,pairs_size,Nat.mul_comm]

end PhysicalPnp.GroundReadoutGateManyUpper
