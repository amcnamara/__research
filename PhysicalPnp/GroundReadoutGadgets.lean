import PhysicalPnp.GroundReadoutMajority
import PhysicalPnp.GroundReadoutGateOccurrences

/-! A ternary relation is representable on literal ports of an attractive
ground system with binary readouts and any hidden spins exactly when it is
closed under majority. This applies to the compiled verifier's actual gates. -/

namespace PhysicalPnp.GroundReadoutGadgets

open SignedCut (Network)
open SignedGroundMedian (energy)
open GroundReadoutMajority (Ground Probe read)
open GroundReadoutGate (Predicate Closed Triple)

def Realizes (r : Predicate) (G : Network (Fin n) (Fin m)) (w : Fin m → ℝ)
    (f : Fin n → Bool → ℝ) (A : ℝ) (checks : Fin j → Probe (Fin n))
    (port : Fin 3 → Fin n) (frame : Fin 3 → Bool) :=
  ∀ u, r u=true ↔ ∃ s, Ground G w f A checks s ∧ read port frame s=u

def Physical (r : Predicate) : Prop :=
  ∃ (n m j : ℕ) (G : Network (Fin n) (Fin m)) (w : Fin m → ℝ) (f : Fin n → Bool → ℝ)
    (A : ℝ) (checks : Fin j → Probe (Fin n)) (port : Fin 3 → Fin n) (frame : Fin 3 → Bool),
    (∀ e, 0≤w e) ∧ (∀ s, A≤energy G w f s) ∧ (∀ e, G.negative e=false) ∧
      Realizes r G w f A checks port frame

theorem necessary (r : Predicate) (h : Physical r) : Closed r := by
  obtain ⟨_,_,_,G,w,f,A,checks,port,frame,pos,floor,attr,spec⟩ := h
  intro x y z hx hy hz
  exact GroundReadoutMajority.projected G w f pos A floor attr checks port frame (fun u => r u=true) spec hx hy hz

def probe (c : GroundReadoutBinary.Clause n) : Probe (Fin n) :=
  ⟨c.1.1,c.2.1,fun a b => (a == c.1.2) || (b == c.2.2)⟩

theorem test_list (cs : List (GroundReadoutBinary.Clause n)) (s : Fin n → Bool) :
    (∀ j : Fin cs.length, (probe (cs.get j)).test s=true) ↔ GroundReadoutBinary.holds cs s := by
  change (∀ j : Fin cs.length, GroundReadoutBinary.clause (cs.get j) s=true) ↔ _
  simp [GroundReadoutBinary.holds,List.forall_mem_iff_getElem,Fin.forall_iff]

def free : Network (Fin 3) (Fin 0) := ⟨Fin.elim0,Fin.elim0,Fin.elim0⟩

theorem free_cost (s : Triple) : energy free (fun _=>0) (fun _ _=>0) s=0 := by simp [energy]

theorem sufficient (r : Predicate) (closed : Closed r) : Physical r := by
  let cs := GroundReadoutGate.emit r id
  let checks := fun j : Fin cs.length => probe (cs.get j)
  refine ⟨3,0,cs.length,free,fun _=>0,fun _ _=>0,0,checks,id,fun _=>false,
    fun _=>le_rfl,fun s=>(free_cost s).ge,(fun e=>e.elim0),?_⟩
  intro u
  have id_read (s : Triple) : read id (fun _=>false) s=s := by
    funext i
    change (false ^^ s i) = s i
    exact Bool.false_xor _
  have spec : GroundReadoutBinary.holds cs u ↔ r u=true := by
    simpa [cs,Function.comp_def] using GroundReadoutGate.emit_exact r closed id u
  constructor
  · intro yes
    exact ⟨u,⟨free_cost u,(test_list cs u).mpr (spec.mpr yes)⟩,id_read u⟩
  · rintro ⟨s,ok,eq⟩
    rw [id_read] at eq
    subst u
    exact spec.mp ((test_list cs s).mp ok.2)

theorem physical_iff (r : Predicate) : Physical r ↔ Closed r := ⟨necessary r,sufficient r⟩

theorem occurrence_impossible (F : LocalReferenceSpin.Formula d) (o : LocalReferenceSpin.Occ F) :
    ¬ Physical (GroundReadoutGate.ordered F o) :=
  fun h => GroundReadoutGate.occurrence_not_closed F o (necessary _ h)

end PhysicalPnp.GroundReadoutGadgets
