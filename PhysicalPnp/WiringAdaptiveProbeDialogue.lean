import PhysicalPnp.WiringAdaptiveProbeDisjoint

/-! The permutation remains unknown and the rail is fixed. Each actual adaptive
nine-position response can be computed by sending the two local residues. The
physical reader receives their sum. Distinct disjoint complement pairs must
have distinct ordered sequences of local residues. -/
namespace PhysicalPnp.WiringAdaptiveProbe

namespace Protocol

/-- Separate the contributions to each query. The next setting can depend on
the entire previous sequence of sums. Each completed round has 81 possible
ordered pairs of residues. An early-stopping tree uses a fixed padding pair. -/
def conversation (P : Protocol α t) (a b : Setting → Digit) : Fin t → Digit × Digit :=
  match P with
  | .stop _ => fun _ => (0,0)
  | .ask s next => Fin.cons (a s,b s) ((next (a s+b s)).conversation a b)

/-- Matching local transcripts allow the players' inputs to be crossed. -/
theorem crossing (P : Protocol α t) (a b u v : Setting → Digit)
    (same : P.conversation a b = P.conversation u v) :
    P.run (fun s => a s+v s) = P.run (fun s => a s+b s) := by
  induction P with
  | stop => rfl
  | ask s next ih =>
    have head := congrFun same 0
    change (a s,b s)=(u s,v s) at head
    have ha : u s = a s := (congrArg Prod.fst head).symm
    have hb : v s = b s := (congrArg Prod.snd head).symm
    have tail := congrArg Fin.tail same
    simp only [conversation,Fin.tail_cons,ha,hb] at tail
    simpa only [run,hb] using ih (a s+b s) tail

end Protocol

namespace Disjointness

def complement (x : Bits b) : Bits b := fun j => !(x j)

theorem diagonal (x : Bits b) : Separate x (complement x) := by
  intro j h
  simpa [complement,h.1] using h.2

/-- Uniform correctness on the represented words. Both the ordinary word and
the true verdict appear only in this specification. -/
def Decides (P : Protocol Bool t) (b : ℕ) : Prop :=
  ∀ x y : Bits b, P.run (meter (file x y))=true ↔ HistoryCNF.BinarySAT (file x y)

private theorem mixed (P : Protocol Bool t) (correct : Decides P b) (x y : Bits b)
    (same : P.conversation (alice · x) (bob · (complement x)) =
      P.conversation (alice · y) (bob · (complement y))) :
    Separate x (complement y) := by
  have h := P.crossing _ _ _ _ same
  have reading (u v : Bits b) : (fun s => alice s u+bob s v)=meter (file u v) :=
    funext (fun s => (split s u v).symm)
  rw [reading,reading] at h
  exact (file_iff ..).mp ((correct ..).mp
    (h.trans ((correct ..).mpr ((file_iff ..).mpr (diagonal x)))))

theorem diagonal_injective (P : Protocol Bool t) (correct : Decides P b) :
    Function.Injective (fun x : Bits b => P.conversation (alice · x) (bob · (complement x))) := by
  intro x y same
  have xy := mixed P correct x y same
  have yx := mixed P correct y x same.symm
  funext j
  have h1 := xy j
  have h2 := yx j
  cases hx:x j <;> cases hy:y j <;> simp_all [complement]

/-- Exact SAT decision already needs linearly many serial readings on a fixed
known rail, allowing unlimited deterministic computation between readings. -/
theorem decision_capacity (P : Protocol Bool t) (correct : Decides P b) : 2^b ≤ 81^t := by
  simpa [Bits,Digit] using Fintype.card_le_of_injective _ (diagonal_injective P correct)

end Disjointness
end PhysicalPnp.WiringAdaptiveProbe
