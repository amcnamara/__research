import PhysicalPnp.QuantumCausalFiles

/-! A layer may depart from a specified nearest-neighbor layer by a bounded
amount on each normalized ket. Per-layer errors add under unitary evolution.
For a local centered observable of norm at most one, the two raw verdict
probabilities can differ before the signal arrives by at most twice that
sum. The estimate requires no independence or randomness of the errors. -/

namespace PhysicalPnp.QuantumCausalPerturbation

open QuantumCausalCircuit
open QuantumCausalFiles (Circuit cells reading)
open QuantumSiteAlgebra (H Op file fileLength)
open QuantumSearchRegister (mode mode_norm)
open QuantumCoolingPinned (Bits)
open scoped InnerProductSpace
noncomputable section

abbrev Ket (L : ℕ) := H (Fin L) Bool

structure Pulse (L : ℕ) where
  localLayer : Layer (cells L Bool)
  unitary : ∀g∈localLayer.gates,Preserves (H:=Ket L) (g.u:Op (Fin L) Bool)
  actual : Ket L →ₗᵢ[ℂ] Ket L
  error : ℝ
  close : ∀v,‖actual v - (layerUnit localLayer.gates:Op (Fin L) Bool) v‖ ≤ error*‖v‖

def nearby (ss : List (Pulse L)) : Circuit L := ss.map Pulse.localLayer
def budget (ss : List (Pulse L)) : ℝ := (ss.map Pulse.error).sum

def evolve : List (Pulse L) → Ket L → Ket L
  | [],x=>x
  | s::ss,x=>s.actual (evolve ss x)

theorem evolves_unit (ss : List (Pulse L)) (x : Ket L) : ‖evolve ss x‖=‖x‖ := by
  induction ss with
  | nil=>rfl
  | cons s ss ih=>simpa [evolve] using ih

private theorem unitary (ss : List (Pulse L)) :
    ∀l∈nearby ss,∀g∈l.gates,Preserves (H:=Ket L) (g.u:Op (Fin L) Bool) := by
  intro l hl
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hl
  exact s.unitary

theorem tracks (ss : List (Pulse L)) (x : Ket L) (unit : ‖x‖=1) :
    ‖evolve ss x-(totalUnit (nearby ss):Op (Fin L) Bool) x‖≤budget ss := by
  induction ss with
  | nil=>simp [evolve,nearby,totalUnit,budget]
  | cons s ss ih=>
    let y := (totalUnit (nearby ss):Op (Fin L) Bool) x
    have sy : ‖y‖=1 := (circuit_preserves (nearby ss) (unitary ss) x).trans unit
    have last := s.close y
    rw [sy,mul_one] at last
    have old : ‖s.actual (evolve ss x)-s.actual y‖≤budget ss := by
      rw [←s.actual.map_sub,s.actual.norm_map]
      exact ih
    change ‖s.actual (evolve ss x)-(layerUnit s.localLayer.gates:Op (Fin L) Bool) y‖≤s.error+budget ss
    have near := dist_triangle (s.actual (evolve ss x)) (s.actual y) ((layerUnit s.localLayer.gates:Op (Fin L) Bool) y)
    simp only [dist_eq_norm] at near
    linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The probability associated with a centered two-outcome observable. -/
def score (a : End V) (v : V) : ℝ := (1+(expectation a v).re)/2

theorem score_lipschitz (a : End V) (contracts : ∀v,‖a v‖≤‖v‖) (x y : V)
    (hx : ‖x‖=1) (hy : ‖y‖=1) : |score a x-score a y|≤‖x-y‖ := by
  have split : expectation a x-expectation a y=⟪x-y,a x⟫_ℂ+⟪y,a (x-y)⟫_ℂ := by
    simp only [expectation,inner_sub_left,map_sub,inner_sub_right]
    abel
  have first : ‖⟪x-y,a x⟫_ℂ‖≤‖x-y‖ := by
    apply (norm_inner_le_norm ..).trans
    have c := (contracts x).trans_eq hx
    simpa using mul_le_mul_of_nonneg_left c (norm_nonneg (x-y))
  have second : ‖⟪y,a (x-y)⟫_ℂ‖≤‖x-y‖ := by
    apply (norm_inner_le_norm ..).trans
    rw [hy,one_mul]
    exact contracts _
  have e : |(expectation a x-expectation a y).re|≤‖x-y‖+‖x-y‖ :=
    (Complex.abs_re_le_norm _).trans (split ▸ (norm_add_le ..).trans (add_le_add first second))
  rw [Complex.sub_re,abs_le] at e
  rw [score,score,abs_le]
  constructor <;> linarith [e.1,e.2]

def result (ss : List (Pulse L)) (a : Op (Fin L) Bool) (x : Fin L→Bool) :=
  score a (evolve ss (mode x))

private theorem close_read (ss : List (Pulse L)) (a : Op (Fin L) Bool)
    (contracts : ∀v,‖a v‖≤‖v‖) (x : Fin L→Bool) :
    |result ss a x-(1+reading (nearby ss) a x)/2|≤budget ss := by
  apply (score_lipschitz a contracts _ _ ((evolves_unit ..).trans (mode_norm x))
    ((circuit_preserves _ (unitary ss) _).trans (mode_norm x))).trans
  exact tracks ss (mode x) (mode_norm x)

/-- Before the direct causal path has enough layers the acceptance gap
of any origin effect is bounded by the total deviation from strict locality. -/
theorem early_gap (tail : Bits n) (a b : Bool) (ss : List (Pulse (fileLength tail)))
    (o : Op (Fin (fileLength tail)) Bool) (origin : o∈(cells _ Bool).algebra (initialRegion _ 0))
    (contracts : ∀v,‖o v‖≤‖v‖) (early : ss.length<fileLength tail-4) :
    |result ss o (file tail a b)-result ss o (file tail a (!b))|≤2*budget ss := by
  have coincident := QuantumCausalFiles.invisible tail a b (nearby ss) (unitary ss) o origin (by simpa [nearby] using early)
  have one := close_read ss o contracts (file tail a b)
  have two := close_read ss o contracts (file tail a (!b))
  rw [coincident] at two
  rw [abs_le] at one two ⊢
  constructor <;> linarith [one.1,one.2,two.1,two.2]

theorem necessary (tail : Bits n) (a : Bool) (ss : List (Pulse (fileLength tail)))
    (o : Op (Fin (fileLength tail)) Bool) (origin : o∈(cells _ Bool).algebra (initialRegion _ 0))
    (contracts : ∀v,‖o v‖≤‖v‖)
    (yes : 2/3≤result ss o (file tail a a)) (no : result ss o (file tail a (!a))≤1/3) :
    fileLength tail-4≤ss.length ∨ 1/6≤budget ss := by
  by_cases enough : fileLength tail-4≤ss.length
  · exact Or.inl enough
  · have difference := (abs_le.mp (early_gap tail a a ss o origin contracts (by omega))).2
    exact Or.inr (by linarith)

end
end PhysicalPnp.QuantumCausalPerturbation
