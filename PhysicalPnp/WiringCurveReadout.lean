import PhysicalPnp.WiringCurveScan
import PhysicalPnp.WiringCurveSeam
import PhysicalPnp.SharingCircleSection

/-! On regular-arc sharing circles, the raw scanner produces the exact
model count modulo five. Positivity survives this reduction because at
most three phases remain and each has a power-of-two multiplicity. -/
namespace PhysicalPnp.WiringCurve

open Std.Sat SharingCircle

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem row_count (e σ : Order n) : (formula e σ).length=n*12 := by
  have one (i : Fin n) : (block e σ i).length=12 := rfl
  simp [formula,List.length_flatMap,one]

private theorem weight_step : ∀q : Fin 24,Scan.fieldWeight (q+12)=4*Scan.fieldWeight q := by decide +kernel

private theorem weight_count (k : ℕ) : Scan.fieldWeight (↑(36*k):Fin 24)=4^k := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [Nat.mul_succ,Nat.cast_add,show ((36:ℕ):Fin 24)=12 by decide,weight_step,ih,pow_succ,mul_comm]

private theorem checked_phase (σ : Order n) (p : Fin 3) :
    ((coded (rot _) σ).relabel Fin.val).eval (Scan.valuation p)=true ↔ Reduced (rot _) σ (phase p) := by
  rw [coded,CNF.eval_relabel,CNF.eval_relabel]
  have names := funext (Scan.numbered (n:=n) p)
  change (formula _ _).eval (fun u=>Scan.valuation p (finProdFinEquiv u).val)=true ↔ _
  rw [names,eval_iff]
  exact ⟨fun h=>reduced_of_checks _ h,checks_lift _⟩

/-- Each input bit is read by the same raw scanner on the entire arc family. -/
theorem coefficient_value (r : ℕ) (σ : Order (3*r+3)) :
    Scan.coefficient (word (rot _) σ)=4^(r+1) * ((survivors σ).card:ℕ) := by
  rw [word,Scan.parsed _ _ (HistoryCNF.parse_serialize _)]
  have selected : Finset.univ.filter (fun p : Fin 3=>((coded (rot _) σ).relabel Fin.val).eval (Scan.valuation p))=
      survivors σ := by ext p;simpa [survivors] using checked_phase σ p
  rw [selected]
  have rows : ((coded (rot _) σ).relabel Fin.val).length=36*(r+1):=by
    simp only [coded,CNF.relabel,List.length_map,row_count];omega
  rw [rows,weight_count]

/-- The field coefficient is the residue of the number of models of the
numbered formula that is serialized on the physical input tape. -/
theorem model_residue (r : ℕ) {σ : Order (3*r+3)} (arc : Arc σ) :
    Scan.coefficient (word (rot _) σ)=
      (Fintype.card {x : Fin ((3*r+3)*4)→Bool // (coded (rot _) σ).eval x=true} : Five.Scalar) := by
  rw [coefficient_value,coded_count,arc_count r arc];push_cast;ring

private theorem count_nonzero (s : Finset (Fin 3)) : ((s.card:ℕ):Five.Scalar)≠0 ↔ s.Nonempty := by
  rw [Ne,ZMod.natCast_zmod_eq_zero_iff_dvd,←Finset.card_ne_zero]
  have small:=s.card_le_univ
  simp only [Fintype.card_fin] at small
  omega

theorem trace_decides (r : ℕ) {σ : Order (3*r+3)} (arc : Arc σ) :
    Five.trace (Scan.coefficient (word (rot _) σ))≠0 ↔ HistoryCNF.BinarySAT (word (rot _) σ) := by
  rw [ne_eq,Five.zero_iff,coefficient_value,arc_sat r arc]
  have good : (4:Five.Scalar)^(r+1)≠0:=pow_ne_zero _ (by decide)
  rw [mul_eq_zero,or_iff_right good];exact count_nonzero _

/-- Point-count formulation over the actual projective curve, including infinity. -/
theorem projective_decides (r : ℕ) {σ : Order (3*r+3)} (arc : Arc σ) :
    Nat.card (Five.curve (Scan.coefficient (word (rot _) σ))).toProjective.Point≠6 ↔
      HistoryCNF.BinarySAT (word (rot _) σ) := by
  rw [←trace_decides r arc,Five.projective_count,Five.trace];omega

theorem native_decision : ∃M : Machine,∀(r : ℕ) (σ : Order (3*r+3)), Arc σ →
    let w:=word (rot _) σ
    ((M.run (M.initial w []) (w.length+1)).control=.halt true ↔ HistoryCNF.BinarySAT w) := by
  obtain ⟨M,run⟩:=Scan.native (fun c=>decide (Five.trace c≠0))
  refine ⟨M,fun r σ arc=>?_⟩
  dsimp only
  rw [run];simp [trace_decides r arc]

/-- Growing connected family with named raw files, matched length, verified
mixed occurrence counts and a polynomial bound on the input length. -/
theorem geometry (r : ℕ) (π : Order 3) :
    let n:=3*r+3
    let σ:=ports r π
    (Finset.univ.filter (fun u : Site n=>(incident (rot n) σ u).card=3)).card=n ∧
    (∀i : Fin n,(incident (rot n) σ (copy i)).card=2 ∧ (incident (rot n) σ (left i)).card=2 ∧
      (incident (rot n) σ (right i)).card=2) ∧
    (∀u v : Site n,Path (rot n) σ u v) ∧
    (∀j : Junction n,(triple (rot n) σ j).sites.Nodup) ∧
    (file r π).length ≤ 1+(2*(n*4).size+3)*(39*n) := by
  let n:=3*r+3;let σ:=ports r π
  have many:2≤n:=by dsimp [n];omega
  exact ⟨Section.three_count n many σ,fun i=>(degrees (rot n) σ (rot_free n many) i).2,
    connected σ,proper_triples _ σ (rot_free n many),size _ _⟩

theorem controls (r : ℕ) :
    HistoryCNF.BinarySAT (file r (Equiv.swap 0 1)) ∧ ¬HistoryCNF.BinarySAT (file r (rot 3)) ∧
    Five.trace (Scan.coefficient (file r (Equiv.swap 0 1)))=-3 ∧ Five.trace (Scan.coefficient (file r (rot 3)))=0 := by
  have neg : ¬HistoryCNF.BinarySAT (file r (rot 3)):=by
    rw [file,arc_sat r (ports_head r _),seam_phases,rotation_phases];simp
  refine ⟨(old_reader_misses r).1,neg,?_,?_⟩
  · show Five.trace (Scan.coefficient (word _ _))=-3
    rw [coefficient_value,seam_phases,swap_phases,Finset.card_singleton,Nat.cast_one,mul_one]
    have period : ∀k : ℕ,(4:Five.Scalar)^k=1 ∨ (4:Five.Scalar)^k=4:=by
      intro k;induction k with
      | zero=>exact Or.inl (by simp)
      | succ k ih=>rw [pow_succ];rcases ih with h|h <;> rw [h] <;> decide
    rcases period (r+1) with h|h <;> rw [h] <;> decide +kernel
  · show Five.trace (Scan.coefficient (word _ _))=0
    rw [coefficient_value,seam_phases,rotation_phases,Finset.card_empty,Nat.cast_zero,mul_zero];decide +kernel

end PhysicalPnp.WiringCurve
