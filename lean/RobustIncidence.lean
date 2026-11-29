import RobustWire
import RobustProgram

/-! Gate occurrences, square padding, and their distinct assigned synchronization vertices. -/
namespace RobustLift

def firsts [DecidableEq α] : List α → List α
  | [] => []
  | a::xs => a::((firsts xs).filter (fun x => x != a))

@[simp] theorem mem_firsts [DecidableEq α] (x : α) (xs : List α) : x ∈ firsts xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [firsts]
  | cons a xs ih =>
    by_cases h : x=a <;> simp [firsts,ih,h]

theorem fin_mem (i : Fin n) : i ∈ List.finRange n := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem idx_recovers [BEq α] [LawfulBEq α] [DecidableEq α] (xs : List α) (x : α) (h : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    by_cases eq : a=x
    · subst a; simp
    · have hx := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons,cond_eq_if,beq_iff_eq,eq] using ih hx

theorem nodup_map_on (xs : List α) (f : α → β) (unique : xs.Nodup)
    (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a=f b → a=b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    apply List.nodup_cons.mpr
    constructor
    · intro hm
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp hm
      exact fresh ((inj y (by simp [hy]) x (by simp) eq) ▸ hy)
    · exact ih tail (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))

private theorem fin_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [List.finRange_succ,List.nodup_cons]
    constructor
    · simp [Fin.ext_iff]
    · exact nodup_map_on _ _ ih (fun a _ b _ => Fin.succ_inj.mp)

def paired (xs : List α) (ys : α → List β) :=
  xs.flatMap fun x => (ys x).map fun y => (x,y)

theorem paired_nodup (xs : List α) (ys : α → List β) (hx : xs.Nodup) (hy : ∀ x ∈ xs, (ys x).Nodup) :
    (paired xs ys).Nodup := by
  induction xs with
  | nil => simp [paired]
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hx
    change ((ys x).map (fun y => (x,y)) ++ paired xs ys).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_on _ _ (hy x (by simp)) (fun a _ b _ h => congrArg Prod.snd h),
      ih tail (fun y hm => hy y (by simp [hm])),?_⟩
    intro a ha b hb eq
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨x',hx',hm⟩ := List.mem_flatMap.mp hb
    obtain ⟨y',_,rfl⟩ := List.mem_map.mp hm
    have same : x=x' := congrArg Prod.fst eq
    exact fresh (same.symm ▸ hx')

abbrev Occ (n : Nat) := GateID n × Fin 6
abbrev Hub (n : Nat) := Wire n × Nat

def occurrences (F : Formula n) : List (Occ n) := paired (gates F) (fun _ => List.finRange 6)
def label (F : Formula n) (o : Occ n) := signal (atGate F o.1) o.2
def wires (F : Formula n) := firsts ((occurrences F).map (label F))
def onWire (F : Formula n) (k : Wire n) := (occurrences F).filter (fun o => decide (label F o=k))

/-- The least positive square side whose capacity includes all occurrences. -/
def squareSide : Nat → Nat
  | 0 => 1
  | t+1 => let s := squareSide t; if t+1≤s*s then s else s+1

theorem square_bounds (t : Nat) : 0<squareSide t ∧ t≤squareSide t*squareSide t := by
  induction t with
  | zero => decide
  | succ t ih =>
    simp only [squareSide]; split <;> simp_all [Nat.add_mul,Nat.mul_add] <;> omega

theorem square_least (t k : Nat) (hk : 0<k) (cap : t≤k*k) : squareSide t ≤ k := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    have lower := ih (by omega)
    simp only [squareSide]; split
    · exact lower
    · rename_i tight
      apply Nat.succ_le_of_lt
      have neq : squareSide t ≠ k := fun eq => tight (by simpa [eq] using cap)
      omega

def side (F : Formula n) (k : Wire n) := squareSide (onWire F k).length
def placed (F : Formula n) (o : Occ n) : Hub n :=
  (label F o,(onWire F (label F o)).idxOf o)
def hubs (F : Formula n) : List (Hub n) := paired (wires F) (fun k => vertices (side F k))

theorem wires_nodup (F : Formula n) : (wires F).Nodup := by
  unfold wires
  generalize (occurrences F).map (label F)=ks
  induction ks with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    apply List.nodup_cons.mpr
    exact ⟨by simp,ih.filter _⟩

theorem gates_nodup (F : Formula n) : (gates F).Nodup := by
  apply paired_nodup _ _ (fin_nodup n)
  intro i _
  unfold nodes
  cases (F i).1.negative <;> cases (F i).2.1.negative <;> cases (F i).2.2.negative <;> decide

private theorem on_self (F : Formula n) (o : Occ n) (hm : o ∈ occurrences F) : o ∈ onWire F (label F o) := by
  simp [onWire,hm]

theorem placed_mem (F : Formula n) (o : Occ n) (hm : o ∈ occurrences F) : placed F o ∈ hubs F := by
  apply List.mem_flatMap.mpr
  refine ⟨label F o,(mem_firsts ..).mpr (List.mem_map.mpr ⟨o,hm,rfl⟩),List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le (List.idxOf_lt_length (on_self F o hm)) (square_bounds _).2)

theorem placements_distinct (F : Formula n) : ((occurrences F).map (placed F)).Nodup := by
  apply nodup_map_on
  · exact paired_nodup _ _ (gates_nodup F) (fun _ _ => fin_nodup 6)
  · intro a ha b hb eq
    have labs := congrArg Prod.fst eq
    have ranks := congrArg Prod.snd eq
    change label F a=label F b at labs
    change (onWire F (label F a)).idxOf a=(onWire F (label F b)).idxOf b at ranks
    rw [labs] at ranks
    have ha' := on_self F a ha
    rw [labs] at ha'
    have front := idx_recovers _ a ha'
    have back := idx_recovers _ b (on_self F b hb)
    have atRank := congrArg (fun i : Nat => (onWire F (label F b))[i]?) ranks
    exact Option.some.inj (front.symm.trans (atRank.trans back))

end RobustLift
