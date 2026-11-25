import PhysicalPnp.RobustRibbonCapacity
import PhysicalPnp.IncidenceBagColorMenuIndexFiles

/-! Each half of a binary SAT file fixes the signs of all names. A device
that receives the two halves separately can solve this family by robust
zeros exactly up to the equality capacity. A native polynomial reader
also decides the same original files directly. -/

namespace PhysicalPnp.RobustRibbon.Files

open Std.Sat
open IncidenceBag (Bits)
open IncidenceBag.Color.SAT
open IncidenceBag.Color.SAT.Menu
open VerifierMaskHornRecovery
open private spelled written from PhysicalPnp.FixedSearchLast
open private trace from PhysicalPnp.IncidenceBagColorSATMenuNative

def joined (s t : Bits k) := HistoryCNF.serialize (source s ++ source t)

theorem split (s t : Bits k) : joined s t = Index.stored s ++ file t := by
  rw [joined,Index.stored,file,←written,←written,VerifierMaskHornPadding.concat]
  simp only [spelled,List.map_append]

theorem length (s t : Bits k) : (joined s t).length + 1 = 2 * bitLength k := by
  rw [split,List.length_append,file_length]
  have := Index.stored_length s
  omega

theorem binary (s t : Bits k) : HistoryCNF.BinarySAT (joined s t) ↔ s = t := by
  rw [joined,HistoryCNF.serialize_sat_iff]
  constructor
  · rintro ⟨a, yes⟩
    rw [CNF.eval_append, Bool.and_eq_true,eval_iff,eval_iff] at yes
    exact yes.1.symm.trans yes.2
  · rintro rfl
    exact ⟨s, by simp [CNF.eval_append,(eval_iff s s).mpr rfl]⟩

def BankOnFiles (k p : ℕ) := ∃ D : Bank Word p, ∀ s t : Bits k,
  D.Accepts (Index.stored s) (file t) ↔ HistoryCNF.BinarySAT (Index.stored s ++ file t)

private def pull (D : Bank B p) (l r : A → B) : Bank A p where
  left a := D.left (l a)
  right b := D.right (r b)
  trace a b := D.trace (l a) (r b)
  continuous a b := D.continuous (l a) (r b)
  first a b := D.first (l a) (r b)
  last a b := D.last (l a) (r b)

private def suffixBits (k : ℕ) (w : Word) : Bits k :=
  fun i => IncidenceBag.Color.SAT.Native.Witness.valuation w (Menu.Native.mask w) i.val

theorem bank_iff (k p : ℕ) : BankOnFiles k p ↔ 2^k ≤ (2*p).choose p := by
  have count : Fintype.card (Bits k) = 2^k := by simp [Bits]
  rw [←count,←equality_capacity]
  constructor
  · rintro ⟨D, ok⟩
    exact ⟨pull D Index.stored file, fun s t => (ok s t).trans ((split s t) ▸ binary s t)⟩
  · rintro ⟨D, ok⟩
    refine ⟨pull D (IndexFiles.recover k) (suffixBits k), fun s t => ?_⟩
    change D.Accepts (IndexFiles.recover k (Index.stored s)) (suffixBits k (file t)) ↔ _
    have decoded : suffixBits k (file t) = t := funext (Menu.Native.decoded t)
    rw [IndexFiles.recovered,decoded,ok,←split,binary]

private theorem read_self (s : Bits k) : Index.reader (joined s s) = true := by
  have own := trace s (List.finRange k)
  have both : SignStream.Trace Menu.Native.code .force (SignStream.truthTrace (source s ++ source s) s) .force := by
    rw [SignStream.truthTrace,List.flatMap_append]
    exact own.append own
  have full := SignStream.full_output Menu.Native.code (source s ++ source s) s _ both
  change Menu.Native.mask (joined s s) = VerifierMaskRigidity.fullMask (joined s s) (SignStream.onNat s) at full
  rw [Index.reader,full]
  apply VerifierMaskRigidity.fullMask_accepts _ _ (HistoryCNF.parse_serialize _)
  simp [CNF.eval_relabel,CNF.eval_append,Function.comp_def,SignStream.onNat,
    (eval_iff s s).mpr rfl]

theorem native_reader (s t : Bits k) : Index.reader (joined s t) = true ↔ s = t :=
  ⟨fun yes => (binary s t).mp (Index.reader_sound _ yes), fun equal => equal ▸ read_self s⟩

theorem direct_decision : ∃ L : Language, InP L ∧ ∀ k (s t : Bits k),
    L (joined s t) = true ↔ HistoryCNF.BinarySAT (joined s t) :=
  ⟨Index.reader, Index.reader_inP, fun _ s t => (native_reader s t).trans (binary s t).symm⟩

theorem hundred_bits (p : ℕ) : BankOnFiles 100 p ↔ 52 ≤ p := by
  rw [bank_iff]
  have cap : HistoryBoundaryCodeCapacity.capacity (2*p) = (2*p).choose p := by
    rw [HistoryBoundaryCodeCapacity.capacity, show 2*p/2=p by omega]
  rw [←cap, ←HistoryBoundaryCodeCapacity.coordinates_le, HistoryBoundaryCodeCapacity.hundred_bits]
  omega

end PhysicalPnp.RobustRibbon.Files
