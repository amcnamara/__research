import PhysicalPnp.GroundReadoutGateError

/-! Sound joint ground-readout relations on disjoint occurrence triples may
couple any of their coordinates. A majority-closed relation still omits at
least one of the three critical input symbols at each individual block. -/

namespace PhysicalPnp.GroundReadoutGateSoundLower

open GroundReadoutGate (gate)
open GroundReadoutGateError (critical)
open SignedGroundMedian (combine middle)

abbrev Word (b : ℕ) := Fin b → Fin 3
abbrev Row (b : ℕ) := Fin b × Fin 3 → Bool

def criticalWord (sign : Fin b → Bool) (w : Word b) : Row b :=
  fun p => critical (sign p.1) (w p.1).castSucc p.2

def Valid (sign : Fin b → Bool) (x : Row b) : Prop :=
  ∀ i,gate (sign i) (fun j => x (i,j))=true

def Closed (R : Row b → Prop) : Prop :=
  ∀ x y z,R x → R y → R z → R (combine middle x y z)

theorem critical_valid (sign : Fin b → Bool) (w : Word b) : Valid sign (criticalWord sign w) := by
  have each : ∀ (s : Bool) (j : Fin 3),gate s (critical s j.castSucc)=true := by decide
  exact fun i => each (sign i) (w i)

private theorem illegal (s : Bool) : gate s
    (combine middle (critical s 0) (critical s 1) (critical s 2))=false := by
  cases s <;> decide

/-- The excluded symbol can depend on the entire apparatus, on its chosen
public setting, and on the block. The three accepted words used in the
majority argument may disagree at every other block. -/
theorem missing (sign : Fin b → Bool) (R : Row b → Prop)
    (closed : Closed R) (sound : ∀ x,R x → Valid sign x) (i : Fin b) :
    ∃ j : Fin 3, ∀ w,R (criticalWord sign w) → w i≠j := by
  classical
  by_contra! appears
  obtain ⟨x,rx,hx⟩ := appears 0
  obtain ⟨y,ry,hy⟩ := appears 1
  obtain ⟨z,rz,hz⟩ := appears 2
  have at_i := sound _ (closed _ _ _ rx ry rz) i
  have bad : gate (sign i) (combine middle (critical (sign i) 0)
      (critical (sign i) 1) (critical (sign i) 2))=true := by
    simpa only [criticalWord,combine,hx,hy,hz] using at_i
  rw [illegal] at bad
  contradiction

noncomputable def accepted (sign : Fin b → Bool) (R : Row b → Prop) : Finset (Word b) := by
  classical exact Finset.univ.filter (fun w => R (criticalWord sign w))

@[simp] theorem mem_accepted (sign : Fin b → Bool) (R : Row b → Prop) (w : Word b) :
    w∈accepted sign R ↔ R (criticalWord sign w) := by classical simp [accepted]

private def code (missingSymbol t : Fin 3) : Bool :=
  if missingSymbol=0 then decide (t=1) else decide (t=0)

private theorem code_injective : ∀ missingSymbol u v : Fin 3, u≠missingSymbol → v≠missingSymbol →
    code missingSymbol u=code missingSymbol v → u=v := by decide

theorem count (sign : Fin b → Bool) (R : Row b → Prop)
    (closed : Closed R) (sound : ∀ x,R x → Valid sign x) : (accepted sign R).card ≤ 2^b := by
  classical
  choose omitted avoids using missing sign R closed sound
  let pack (w : ↥(accepted sign R)) : Fin b → Bool := fun i => code (omitted i) (w.val i)
  have inj : Function.Injective pack := by
    intro u v eq
    apply Subtype.ext
    funext i
    exact code_injective _ _ _ (avoids i u.val ((mem_accepted ..).mp u.property))
      (avoids i v.val ((mem_accepted ..).mp v.property)) (congrFun eq i)
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using
    Fintype.card_le_of_injective pack inj

/-- Projection covers arbitrary hidden spins, public sign frames and a shared
family of binary probes, including probes between different exposed blocks. -/
theorem projected_closed [Fintype V] [Fintype E] (G : SignedCut.Network V E) (cost : E → ℝ)
    (unary : V → Bool → ℝ) (nonneg : ∀ e,0≤cost e) (A : ℝ)
    (floor : ∀ x,A≤SignedGroundMedian.energy G cost unary x) (attractive : ∀ e,G.negative e=false)
    (checks : I → GroundReadoutMajority.Probe V) (port : Fin b × Fin 3 → V)
    (frame : Fin b × Fin 3 → Bool) (R : Row b → Prop)
    (exactly : ∀ x,R x ↔ ∃ s,GroundReadoutMajority.Ground G cost unary A checks s ∧
      GroundReadoutMajority.read port frame s=x) : Closed R :=
  fun _ _ _ => GroundReadoutMajority.projected G cost unary nonneg A floor attractive checks port frame R exactly

end PhysicalPnp.GroundReadoutGateSoundLower
