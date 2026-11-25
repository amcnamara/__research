import PhysicalPnp.RobustBoundaryBalanced
import PhysicalPnp.RobustBoundaryMesh
import PhysicalPnp.QuantumRawParityMachine

/-! The signed square fan can be mounted from the original serialized CNF.
Framing identifies literal polarities. Every four polarities in the signed
chain carry one independent edge sign; its value chooses a clockwise or
counterclockwise lap. No input width, assignment or total sign is supplied.
Two fixed opposite laps ensure a nonempty fan also for an empty signal. -/
namespace PhysicalPnp.RobustBoundary.Raw
open scoped BigOperators
open private total_eq from PhysicalPnp.QuantumRawParityMachine

def groups : Word → Word × ℕ
  | _::b::_::_::more =>
    let (rest,steps) := groups more
    (b::rest,steps+4)
  | xs => ([],xs.length)

theorem groups_work (xs : Word) : (groups xs).2=xs.length := by
  fun_induction groups xs <;> simp_all [groups]

theorem groups_size (xs : Word) : (groups xs).1.length≤xs.length := by
  fun_induction groups xs <;> simp_all [groups]
  omega

private theorem select_groups (xs : Word) :
    (groups (xs.flatMap QuantumRawParity.edgeSigns++[true])).1=xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change b::(groups (bs.flatMap QuantumRawParity.edgeSigns++[true])).1=b::bs
    rw [ih]

def signs (src : Word) : Word :=
  (groups ((QuantumCoolingPinned.scan .top src).1.tail)).1

theorem signs_chain (x : QuantumRawParity.Bits m) : signs (QuantumRawParity.word x)=List.ofFn x := by
  rw [signs,QuantumRawParity.signed_stream]
  exact select_groups _

private theorem scan_size (s : QuantumCoolingPinned.Phase) (src : Word) :
    (QuantumCoolingPinned.scan s src).1.length≤src.length := by
  induction src generalizing s with
  | nil => simp [QuantumCoolingPinned.scan]
  | cons b xs ih =>
    specialize ih (QuantumCoolingPinned.next s b)
    by_cases s=.sign <;> simp_all [QuantumCoolingPinned.scan]
    omega

theorem signs_size (src : Word) : (signs src).length≤src.length :=
  (groups_size _).trans (by rw [List.length_tail]; exact (Nat.sub_le _ _).trans (scan_size .top src))

def laps (xs : Word) : Fin (xs.length+1+1) → Bool := Fin.cons true (Fin.cons false xs.get)

def charge (xs : Word) : ℤ := (xs.map Turns.direction).sum

theorem lap_degree (xs : Word) : Turns.degree (laps xs)=charge xs := by
  rw [Turns.degree,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [laps,Fin.cons_zero,Fin.cons_succ]
  change 1+(-1+∑ i : Fin xs.length, Turns.direction (xs.get i))=_
  rw [← add_assoc,add_neg_cancel,zero_add,← List.sum_ofFn]
  have h := List.map_ofFn xs.get Turns.direction
  simpa only [List.ofFn_get,Function.comp_def,charge] using congrArg List.sum h.symm

def read (src : Word) : Bool := decide (charge (signs src)≠0)

theorem read_iff (src : Word) :
    read src=true ↔ Robust (Turns.field (laps (signs src))) (1/2) := by
  rw [Turns.robust_iff,lap_degree,read,decide_eq_true_eq]

def packet (s : Bool) : List Turns.Triple := (List.ofFn (Turns.records s)).flatten

def mesh (src : Word) : List Turns.Triple := (true::false::signs src).flatMap packet

/-- Original lap order, followed within each lap by the four ordinary
quarters and the six vertex triples in each sector. -/
theorem mesh_layout (src : Word) :
    mesh src = (List.ofFn (laps (signs src))).flatMap
      (fun b => (List.ofFn (Turns.records b)).flatten) := by
  change (true::false::signs src).flatMap packet=(List.ofFn (laps (signs src))).flatMap packet
  congr 1
  simp only [laps,List.ofFn_succ,List.ofFn_get,Fin.cons_zero,Fin.cons_succ]

theorem packet_size (s : Bool) : (packet s).length=24 := by cases s <;> rfl

private theorem flat_size (xs : Word) : (xs.flatMap packet).length=24*xs.length := by
  induction xs with
  | nil => simp
  | cons b bs ih => simp [ih,packet_size]; omega

theorem mesh_size (src : Word) : (mesh src).length=24*((signs src).length+2) := by
  rw [mesh,flat_size]
  simp [Nat.add_assoc]

/-- This meter counts raw bit inspections in the format scanner, polarity-list
inspections during grouping, the initial discarded polarity, one visit per
unfixed turn in the charge sum, and each emitted integer vertex triple. -/
def inspections (src : Word) : ℕ :=
  let bits := QuantumCoolingPinned.scan .top src
  let picked := groups bits.1.tail
  bits.2+1+picked.2+picked.1.length+(mesh src).length

theorem cost (src : Word) : inspections src≤27*src.length+49 := by
  have a := scan_size .top src
  have b := signs_size src
  simp only [inspections,QuantumCoolingPinned.transitions,groups_work,mesh_size,List.length_tail]
  change src.length+1+_+(signs src).length+_≤_
  omega

/-- Both outputs share the polarity extraction when requested jointly. -/
def prepare (src : Word) : (List Turns.Triple × Bool) × ℕ :=
  let bits := QuantumCoolingPinned.scan .top src
  let picked := groups bits.1.tail
  let vertices := (true::false::picked.1).flatMap packet
  let yes := decide (charge picked.1≠0)
  ((vertices,yes),bits.2+1+picked.2+picked.1.length+vertices.length)

theorem prepare_eq (src : Word) : prepare src=((mesh src,read src),inspections src) := rfl

theorem magnitude (xs : Word) : |charge xs|≤xs.length := by
  induction xs with
  | nil => norm_num [charge]
  | cons b xs ih =>
    change |Turns.direction b + charge xs|≤((xs.length+1:ℕ):ℤ)
    have unit : |Turns.direction b|=1 := by cases b <;> decide
    calc
      _ ≤ |Turns.direction b|+|charge xs| := abs_add_le _ _
      _ ≤ _ := by rw [unit]; push_cast; linarith

theorem charge_count (xs : Word) : charge xs=2*(xs.count true:ℤ)-(xs.length:ℤ) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change Turns.direction b + charge bs = _
    cases b <;> simp [Turns.direction,ih,List.count_cons] <;> ring

private theorem xor_count (xs : Word) : xs.foldr Bool.xor false=decide (xs.count true%2=1) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [ih,List.count_cons]
    by_cases h : bs.count true%2=1
    · simp [h]; omega
    · simp [h]; omega

/-- On all 4k-sign equality chains with Hamming weight 2k or one away
from 2k, nonzero winding is exactly raw SAT. Each ordering of the signs is
allowed. A balanced file is a no instance and either neighbor is a yes
instance. -/
theorem matched (x : QuantumRawParity.Bits (4*k))
    (h : |((List.ofFn x).count true:ℤ)-2*(k:ℤ)|≤1) :
    read (QuantumRawParity.word x)=HistoryCNF.binarySATLanguage (QuantumRawParity.word x) := by
  rw [read,signs_chain,charge_count,List.length_ofFn,QuantumRawParity.decision]
  have par := xor_count (List.ofFn x)
  rw [total_eq] at par
  rw [par]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [abs_le] at h
  omega

/-- A matched pair for every width. Both files have the same raw bit length.
They differ in a single edge sign, so one orientation changes while all mesh
dimensions and the magnitude of every prescribed wall value agree. -/
def comparison (k : ℕ) (b : Bool) : Word :=
  List.replicate (2*(k+1)+b.toNat) true ++ List.replicate (2*(k+1)-b.toNat) false

theorem comparison_length (k : ℕ) (b : Bool) : (comparison k b).length=4*(k+1) := by
  cases b <;> simp [comparison] <;> omega

def input (k : ℕ) (b : Bool) : QuantumRawParity.Bits (4*(k+1)) :=
  fun i => (comparison k b).get (i.cast (comparison_length k b).symm)

theorem ofFn_input (k : ℕ) (b : Bool) : List.ofFn (input k b)=comparison k b := by
  apply List.ext_getElem
  · rw [List.length_ofFn,comparison_length]
  · intro i hi hj
    rw [List.getElem_ofFn]
    rfl

theorem comparison_count (k : ℕ) (b : Bool) : (comparison k b).count true=2*(k+1)+b.toNat := by
  simp [comparison,List.count_replicate]

theorem comparison_charge (k : ℕ) (b : Bool) :
    charge (signs (QuantumRawParity.word (input k b)))=if b then 2 else 0 := by
  rw [signs_chain,ofFn_input,charge_count,comparison_count,comparison_length]
  cases b <;> simp <;> omega

theorem comparison_bits (k : ℕ) (b : Bool) :
    read (QuantumRawParity.word (input k b))=b ∧
      HistoryCNF.binarySATLanguage (QuantumRawParity.word (input k b))=b := by
  have decision := matched (input k b) (by
    rw [ofFn_input,comparison_count]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.cast_add,Nat.cast_one,Nat.cast_zero,Nat.cast_mul,Nat.cast_ofNat] <;> rw [abs_le] <;> omega)
  have verdict : read (QuantumRawParity.word (input k b))=b := by
    rw [read,comparison_charge]
    cases b <;> decide
  exact ⟨verdict,decision.symm.trans verdict⟩

theorem comparison_resources (k : ℕ) (b : Bool) :
    (QuantumRawParity.word (input k b)).length=(QuantumRawParity.word (input k (!b))).length ∧
    (mesh (QuantumRawParity.word (input k b))).length=24*(4*(k+1)+2) ∧
    (QuantumRawParity.word (input k b)).length≤
      1+(2*(4*(k+1)+1).size+3)*(6*(4*(k+1))+4) := by
  refine ⟨(QuantumRawParity.fixed_length _).trans (QuantumRawParity.fixed_length _).symm,?_,
    QuantumRawParity.raw_size _⟩
  rw [mesh_size,signs_chain,List.length_ofFn]

end PhysicalPnp.RobustBoundary.Raw
