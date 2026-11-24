import PhysicalPnp.FixedSearchDelay
import PhysicalPnp.QuantumCausalFiles
import Mathlib.Analysis.InnerProductSpace.Positive

/-! A padded file occupies consecutive qubits of a line, in its actual serialized
order. Before the first unit polarity reaches site zero, a fixed nearest-neighbor
circuit gives the same Born law there on every hidden witness. -/
namespace PhysicalPnp.FixedSearch.Quantum

open QuantumCausalCircuit
open QuantumCausalFiles (Circuit cells reading)
open QuantumSiteAlgebra (H Op bitFlip flipWord)
open QuantumSearchRegister (mode mode_norm)
open scoped InnerProductSpace
open private frame emitLiteral from PhysicalPnp.HistoryCNF

/-- Public register size, shared by all sign choices. -/
def width (p : ℕ) (a : Fin d) := (Padded.file p a (fun _ => false)).length

private theorem units_length (v w : Fin d → Bool) (ids : List (Fin d)) :
    (HistoryCNF.serialize (ids.map fun i => [(i,v i)])).length =
    (HistoryCNF.serialize (ids.map fun i => [(i,w i)])).length := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    change (true :: (frame emitLiteral [(i.val,v i)] ++
      HistoryCNF.serialize (ids.map fun i => [(i,v i)]))).length =
      (true :: (frame emitLiteral [(i.val,w i)] ++
      HistoryCNF.serialize (ids.map fun i => [(i,w i)]))).length
    simp [frame,emitLiteral,ih]

theorem shared_width (p : ℕ) (a : Fin d) (v : Fin d → Bool) :
    (Padded.file p a v).length = width p a := by
  simp only [width,Padded.file,Padded.formula,serialize_append,List.length_append]
  exact congrArg _ (units_length v (fun _=>false) (List.finRange d))

def fileBits (p : ℕ) (a : Fin d) (v : Fin d → Bool) (i : Fin (width p a)) : Bool :=
  (Padded.file p a v).get (Fin.cast (shared_width p a v).symm i)

theorem spelling (p : ℕ) (a : Fin d) (v : Fin d → Bool) :
    List.ofFn (fileBits p a v) = Padded.file p a v := by
  apply List.ext_getElem
  · simpa using (shared_width p a v).symm
  · intro i _ _
    rw [List.getElem_ofFn]
    rfl

/-- Zero-based address of the first unit sign, after the clause and literal
opening bits. The common tautology prefix alone has length two less. -/
def firstSign (p : ℕ) (a : Fin d) := (commonBits (Padded.pad p a)).length + 2

private theorem first_unit (v : Fin (d+1) → Bool) :
    ∃ tail : Word, HistoryCNF.serialize (Padded.units v) = true :: true :: v 0 :: tail := by
  unfold Padded.units
  rw [List.finRange_succ_eq_map]
  exact ⟨_,rfl⟩

theorem first_sign_zero (p : ℕ) (a : Fin d) (zero : a.val = 0) :
    firstSign p a = 8*p+2 := by rw [firstSign,Padded.pad_length p a zero]

theorem first_sign_at (p : ℕ) (a : Fin d) (v : Fin d→Bool) :
    (Padded.file p a v)[firstSign p a]? = some (v ⟨0,lt_of_le_of_lt (Nat.zero_le _) a.isLt⟩) := by
  cases d with
  | zero => exact Fin.elim0 a
  | succ d =>
    obtain ⟨tail,h⟩ := first_unit v
    rw [Padded.file,Padded.formula,serialize_append,firstSign,
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,h]
    rfl

theorem prefix_agrees (p : ℕ) (a : Fin d) (v w : Fin d → Bool) (i : Fin (width p a))
    (early : i.val < firstSign p a) : fileBits p a v i = fileBits p a w i := by
  have index (s : Fin d→Bool) : some (fileBits p a s i) = (Padded.file p a s)[i.val]? :=
    (List.getElem?_eq_getElem (lt_of_lt_of_eq i.isLt (shared_width p a s).symm)).symm
  apply Option.some.inj
  rw [index,index,Padded.file,Padded.formula,serialize_append,Padded.file,Padded.formula,serialize_append]
  let pre := commonBits (Padded.pad p a)
  by_cases inside : i.val < pre.length
  · rw [List.getElem?_append_left inside,List.getElem?_append_left inside]
  · have le : pre.length ≤ i.val := by omega
    have before : i.val-pre.length < 2 := by change i.val < pre.length+2 at early; omega
    rw [List.getElem?_append_right le,List.getElem?_append_right le]
    cases d with
    | zero => exact Fin.elim0 a
    | succ k =>
      obtain ⟨tail,h⟩ := first_unit v
      obtain ⟨rest,h'⟩ := first_unit w
      rw [h,h']
      have hi : i.val-pre.length=0 ∨ i.val-pre.length=1 := by omega
      rcases hi with z|z <;> change _[i.val-pre.length]? = _[i.val-pre.length]? <;> rw [z] <;> rfl

noncomputable section

abbrev Unitary {L : ℕ} (c : Circuit L) :=
  ∀l∈c,∀g∈l.gates, Preserves (H:=H (Fin L) Bool) (g.u : Op (Fin L) Bool)

/-- Change an arbitrary finite number of remote input qubits on actual
computational basis kets. Each single flip invokes Heisenberg support propagation. -/
theorem reading_eq_of_agree {L : ℕ} (c : Circuit L) (physical : Unitary c)
    (o : Op (Fin L) Bool) (origin : o∈(cells L Bool).algebra (initialRegion L 0))
    (x y : Fin L → Bool) (agree : ∀i, i.val ≤ c.length → x i=y i) :
    reading c o x = reading c o y := by
  classical
  have outside (s : Finset (Fin L)) (far : ∀i∈s,c.length < i.val) :
      ∀x y : Fin L→Bool, (∀i∉s,x i=y i) → reading c o x = reading c o y := by
    induction s using Finset.induction_on with
    | empty =>
      intro x y h
      rw [show x=y from funext (fun i=>h i (by simp))]
    | @insert j s absent ih =>
      intro x y agree'
      let z := Function.update x j (y j)
      have first : reading c o x = reading c o z := by
        by_cases same : x j=y j
        · rw [show z=x by simp [z,←same,Function.update_eq_self]]
        · have changed : y j = !x j := by cases a : x j <;> cases b : y j <;> simp_all
          have step := no_signal c physical o origin j (far j (Finset.mem_insert_self ..)) (bitFlip j)
            (QuantumSiteAlgebra.bitFlip_mem _ (Finset.mem_singleton_self j)) (QuantumSiteAlgebra.bitFlip_norm j) (mode x)
          rw [QuantumSiteAlgebra.flip_mode] at step
          simpa only [reading,z,changed,flipWord] using (congrArg Complex.re step).symm
      apply first.trans
      apply ih (fun i hi=>far i (Finset.mem_insert_of_mem hi)) z y
      intro i hi
      by_cases eq : i=j
      · simp [z,eq]
      · simpa [z,eq] using agree' i (by simp [eq,hi])
  exact outside (Finset.univ.filter (fun i=>c.length < i.val)) (by simp)
    x y (by simpa using agree)

/-- A finite POVM of positive operators supported at site zero. The operator
sum is the identity on the full tensor register. -/
structure OriginPOVM (L : ℕ) (A : Type*) [Fintype A] where
  effect : A → Op (Fin L) Bool
  origin : ∀a,effect a∈(cells L Bool).algebra (initialRegion L 0)
  positive : ∀a,(LinearMap.toContinuousLinearMap (effect a)).IsPositive
  normalized : ∑a,effect a=1

variable {A : Type*} [Fintype A]

def probability {L : ℕ} (c : Circuit L) (M : OriginPOVM L A) (x : Fin L→Bool) (a : A) :=
  reading c (M.effect a) x

theorem probability_nonneg {L : ℕ} (c : Circuit L) (M : OriginPOVM L A) (x : Fin L→Bool) (a : A) :
    0 ≤ probability c M x a := (M.positive a).inner_nonneg_right _

theorem probability_sum {L : ℕ} (c : Circuit L) (physical : Unitary c) (M : OriginPOVM L A)
    (x : Fin L→Bool) : ∑a,probability c M x a = 1 := by
  let ψ := (totalUnit c : Op (Fin L) Bool) (mode x)
  have unit : ‖ψ‖=1 := (circuit_preserves c physical _).trans (mode_norm x)
  change ∑a,(⟪ψ,M.effect a ψ⟫_ℂ).re=1
  rw [←Complex.re_sum,←inner_sum,←LinearMap.sum_apply,M.normalized]
  simp [inner_self_eq_norm_sq_to_K,unit]

/-- The depth is the number of simultaneous layers of disjoint radius-one
gates. No preprocessing or side register carries a copy of the unknown signs. -/
theorem identical (p : ℕ) (a : Fin d) (c : Circuit (width p a)) (physical : Unitary c)
    (M : OriginPOVM (width p a) A) (early : c.length < firstSign p a)
    (v w : Fin d→Bool) (z : A) :
    probability c M (fileBits p a v) z = probability c M (fileBits p a w) z :=
  reading_eq_of_agree c physical _ (M.origin z) _ _ (fun i hi=>prefix_agrees p a v w i (hi.trans_lt early))

end
end PhysicalPnp.FixedSearch.Quantum
