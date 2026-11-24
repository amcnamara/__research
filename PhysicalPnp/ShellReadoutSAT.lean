import PhysicalPnp.ShellReadoutWires
import PhysicalPnp.QuantumSearchDecisionBits

/-! The whole signed SAT spelling occupies consecutive sites of a shell edge.
The other shell sites receive a fixed blank bit. On this family the third bit
and the bit at position length minus four are the two decisive signs. -/

namespace PhysicalPnp.ShellReadout.Raw

open QuantumCoolingPinned (Bits)
open private common_length from PhysicalPnp.QuantumSearchDecisionBits
open private ending ending_size from PhysicalPnp.QuantumSearchDecisionRaw

def word (tail : Bits d) (a b : Bool) : Word :=
  QuantumSearchDecisionRaw.raw (Fin.cons (α:=fun _ : Fin (d+1) => Bool) a tail) b

def width (tail : Bits d) := (word tail false false).length

theorem common (tail : Bits d) (a b : Bool) : (word tail a b).length = width tail :=
  common_length tail a b

theorem large (tail : Bits d) : 9 ≤ width tail := QuantumSearchDecisionBits.length_lower _ _

theorem parses (tail : Bits d) (a b : Bool) :
    (HistoryCNF.parse (word tail a b)).isSome = true := by
  simp only [word,QuantumSearchDecisionRaw.raw,HistoryCNF.parse_serialize,Option.isSome_some]

theorem verdict (tail : Bits d) (a b : Bool) :
    HistoryCNF.binarySATLanguage (word tail a b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simpa only [word,Fin.cons_zero,beq_iff_eq] using
    QuantumSearchDecisionRaw.decision (Fin.cons (α:=fun _ : Fin (d+1) => Bool) a tail) b

def mount (n : ℕ) (w : Word) (p : Site n) : Bool :=
  if p=edge p.val.1 then w[p.val.1.val]?.getD false else false

@[simp] theorem mount_edge (w : Word) (i : Axis n) : mount n w (edge i) = w[i.val]?.getD false := by
  simp [mount,edge]

/-- One site per raw bit, in its original order and including all framing.
The edge has exactly the required number of sites. -/
theorem full_spelling (w : Word) (long : 2 ≤ w.length) :
    List.ofFn (fun i : Fin w.length => mount (w.length-2) w
      (edge ⟨i.val,by have := i.isLt; omega⟩)) = w := by
  apply List.ext_getElem
  · simp
  · intro i left right
    simp [List.getElem?_eq_getElem right]

def loaded (tail : Bits d) (a b : Bool) := mount (width tail-2) (word tail a b)

/-- These two valid files have the same complete state at the observer until
the changed final polarity reaches it, even with arbitrary sitewise preloads. -/
theorem invisible (P : Controller (width tail-2) Q) (a : Bool) (t : ℕ) (early : t < width tail-4) :
    P.run (loaded tail a false) t (origin _) = P.run (loaded tail a true) t (origin _) := by
  obtain ⟨pre,same⟩ := QuantumSearchDecisionRaw.single_bit
    (Fin.cons (α:=fun _ : Fin (_+1) => Bool) a tail)
  have shape (b : Bool) : word tail a b = pre ++ b::ending := same b
  have late : pre.length = width tail-4 := by
    have size := common tail a false
    rw [shape] at size
    simp only [List.length_append,List.length_cons,ending_size] at size
    omega
  apply cone
  intro p close
  by_cases onEdge : p=edge p.val.1
  · obtain ⟨i,rfl⟩ : ∃ i : Axis (width tail-2), p=edge i := ⟨_,onEdge⟩
    have reached : i.val ≤ t := by simpa [origin,Nat.dist_zero_left] using close
    have before : i.val < pre.length := by omega
    simp only [loaded,mount_edge,shape,List.getElem?_append_left before]
  · simp [loaded,mount,onEdge]

theorem necessary (P : Controller (width tail-2) Q) (a : Bool) (t : ℕ)
    (correct : ∀ b : Bool, P.read (loaded tail a b) t = HistoryCNF.binarySATLanguage (word tail a b)) :
    width tail-4 ≤ t := by
  by_contra! early
  have same := congrArg P.observe (invisible P a t early)
  change P.read (loaded tail a false) t = P.read (loaded tail a true) t at same
  rw [correct,correct,verdict,verdict] at same
  cases a <;> contradiction

/-- Both stop addresses are public functions only of the width. -/
def comparator (L : ℕ) (long : 9 ≤ L) : Controller (L-2) (Bool × Bool) :=
  wires (⟨2,by omega⟩ : Axis (L-2)) ⟨L-4,by omega⟩ (fun _ bit => (bit,bit)) (fun q => q.1 == q.2)

theorem compared (L : ℕ) (long : 9 ≤ L) (w : Word) (t : ℕ) (ready : L-4 ≤ t) :
    (comparator L long).read (mount (L-2) w) t =
      (w[2]?.getD false == w[L-4]?.getD false) := by
  rw [comparator,collected _ _ _ _ _ t (show 2 ≤ t by omega) ready]
  simp

theorem attained (tail : Bits d) (a b : Bool) (t : ℕ) (ready : width tail-4 ≤ t) :
    (comparator (width tail) (large tail)).read (loaded tail a b) t =
      HistoryCNF.binarySATLanguage (word tail a b) := by
  rw [loaded,compared _ _ _ _ ready,verdict]
  have first : (word tail a b)[2]? = some a :=
    QuantumSearchDecisionBits.first_bit (Fin.cons (α:=fun _ : Fin (d+1) => Bool) a tail) b
  have last : (word tail a b)[(word tail a b).length-4]? = some b :=
    QuantumSearchDecisionBits.last_bit (Fin.cons (α:=fun _ : Fin (d+1) => Bool) a tail) b
  rw [common] at last
  simp [first,last]

theorem exact_time (tail : Bits d) (t : ℕ) :
    (∃ D : Controller (width tail-2) (Bool × Bool), ∀ a b : Bool,
      D.read (loaded tail a b) t = HistoryCNF.binarySATLanguage (word tail a b))
      ↔ width tail-4 ≤ t :=
  ⟨fun ⟨D,h⟩ => necessary D false t (h false),fun h => ⟨comparator _ (large tail),fun a b => attained tail a b t h⟩⟩

end PhysicalPnp.ShellReadout.Raw
