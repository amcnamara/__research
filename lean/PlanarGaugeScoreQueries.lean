import FiveRowLoss

/-! Exact numeric probes on the existing ordinary and decorated five-row SAT printers. -/
namespace PlanarGaugeScoreQueries
open FiveRow

/-- Selected markers expose the source bit; all path vertices use the anchor value zero. -/
def probeAux (selected : Fin s → Slot → Bool) : Completion s d := fun i aux =>
  match aux with
  | .path _ => false
  | .right j | .helper j => !(selected i j)
  | .triangle _ _ => true
  | .pad => false

def charge (selected truth : Bool) : Nat := (selected && !truth).toNat

private theorem marker (d : Printer) (i : Fin s) (j : Slot) (u : Name α s d)
    (l : Literal α) (x : α → Bool) (chosen : Fin s → Slot → Bool)
    (hu : extend x false (probeAux chosen) u = false) :
    loss (extend x false (probeAux chosen)) (occurrence d i j u l) =
      charge (chosen i j) (l.truth x) := by
  cases d <;> rcases l with ⟨a, neg⟩ <;> cases neg <;> cases hx : x a <;> cases h : chosen i j <;>
    simp [occurrence, packet, decoration, loss_append, guards_loss, triangles, loss,
      Row.loss, sourceLiteral, pos, FiveRow.neg, Literal.truth, edgeLoss, miss, charge,
      hu, extend, probeAux, h, hx] at * <;> simp_all

/-- All hidden literal signs are arbitrary, even on the same repeatedly used source name. -/
theorem probe_block (d : Printer) (i : Fin s) (c : Row α) (x : α → Bool)
    (chosen : Fin s → Slot → Bool) :
    loss (extend x false (probeAux chosen)) (block d i c) =
      1 + charge (chosen i .first) (c.first.truth x) +
        charge (chosen i .second) (c.second.truth x) + charge (chosen i .third) (c.third.truth x) := by
  simp only [block, loss_append, closing_loss]
  rw [marker d i .first .anchor c.first x chosen rfl,
      marker d i .second (.aux i (.path .first)) c.second x chosen rfl,
      marker d i .third (.aux i (.path .second)) c.third x chosen rfl]
  change _ + (_ + (_ + 1)) = _
  omega

/-- The known offset is one per ternary, regardless of repetitions or the hidden signs. -/
theorem probe_printed (d : Printer) (F : Fin s → Row α) (x : α → Bool)
    (chosen : Fin s → Slot → Bool) :
    loss (extend x false (probeAux chosen)) (printed d F) = s +
      ((List.finRange s).map (fun i => charge (chosen i .first) ((F i).first.truth x) +
        charge (chosen i .second) ((F i).second.truth x) +
        charge (chosen i .third) ((F i).third.truth x))).sum := by
  let price (i : Fin s) := charge (chosen i .first) ((F i).first.truth x) +
    charge (chosen i .second) ((F i).second.truth x) + charge (chosen i .third) ((F i).third.truth x)
  have h (is : List (Fin s)) :
      loss (extend x false (probeAux chosen)) (is.flatMap (fun i => block d i (F i))) =
        is.length + (is.map price).sum := by
    induction is with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.flatMap_cons, loss_append, probe_block, ih, List.length_cons, List.map_cons,
        List.sum_cons, price]
      omega
  simpa [printed, price] using h (List.finRange s)

/-- The packed readings decode at the claimed length even for a leading zero digit. -/
def pack : List Bool → Nat
  | [] => 0
  | b :: bs => b.toNat + 2 * pack bs

def unpack : Nat → Nat → List Bool
  | 0, _ => []
  | k+1, n => decide (n % 2 = 1) :: unpack k (n / 2)

theorem read_score (bits : List Bool) (baseline : Nat) :
    unpack bits.length (baseline + pack bits - baseline) = bits := by
  have hb : baseline + pack bits - baseline = pack bits := by omega
  rw [hb]
  clear hb baseline
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [pack, unpack, Nat.add_mul_div_left, ih] <;> omega

#print axioms probe_printed
#print axioms read_score
end PlanarGaugeScoreQueries
