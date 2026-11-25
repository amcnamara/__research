import PhysicalPnp.RobustWitnessRaw
import PhysicalPnp.RobustWitnessMesh
import PhysicalPnp.HotSampling

/-! Explicit public compiler for the scalar mesh on the unit interval.
The chamber number is the little-endian Boolean assignment. Every assignment
is checked against the original dense CNF. Both the truth bits and the
endpoint/midpoint amplitudes are materialized. -/
namespace PhysicalPnp.RobustWitness.Mesh

open Set Std.Sat

/-- Materialize the `n` bits of the public chamber address once per CNF trial. -/
def assignment (j : Fin (2^n)) : Vector Bool n := Vector.ofFn (fun i : Fin n=>j.val.testBit i.val)

theorem assignment_eq (j : Fin (2^n)) : (assignment j).get=(HotSampling.bitIndex n).symm j := by
  funext i
  have bit : (assignment j).get i=j.val.testBit i.val := by
    change (Vector.ofFn (fun t : Fin n=>j.val.testBit t.val))[i.val]=_
    simp
  rw [bit]
  change j.val.testBit i.val=finTwoEquiv ⟨j.val/2^i.val%2, _⟩
  rw [Nat.testBit_to_div_mod]
  have digit : ∀z : Fin 2,decide (z.val=1)=finTwoEquiv z := by decide
  exact digit ⟨j.val/2^i.val%2,Nat.mod_lt _ (by decide)⟩

private def evalRow (a : Vector Bool n) : CNF.Clause (Fin n)→Meter Bool
  | []=>⟨false,1⟩
  | l::ls=>let tail:=evalRow a ls;⟨(a.get l.1==l.2)||tail.value,tail.work+4⟩

private def evalFormula (a : Vector Bool n) : Formula n→Meter Bool
  | []=>⟨true,1⟩
  | c::cs=>let head:=evalRow a c;let tail:=evalFormula a cs;⟨head.value&&tail.value,head.work+tail.work+1⟩

private theorem row_spec (a : Vector Bool n) (c : CNF.Clause (Fin n)) :
    (evalRow a c).value=c.eval a.get ∧ (evalRow a c).work=4*c.length+1 := by
  induction c with
  | nil=>exact ⟨rfl,rfl⟩
  | cons l ls ih=>simp only [evalRow,CNF.Clause.eval_cons,ih.1,ih.2,List.length_cons,true_and];omega

private theorem eval_spec (a : Vector Bool n) (F : Formula n) :
    (evalFormula a F).value=F.eval a.get ∧ (evalFormula a F).work=4*literals F+2*F.length+1 := by
  induction F with
  | nil=>exact ⟨rfl,rfl⟩
  | cons c cs ih=>
    have lit : literals (c::cs)=c.length+literals cs:=rfl
    simp only [evalFormula,CNF.eval_cons,(row_spec a c).1,(row_spec a c).2,ih.1,ih.2,lit,List.length_cons,true_and];omega

/-- Four literal operations and two clause operations, with an `O(n²)`
allowance for extracting and storing the bits of an `n`-bit address. -/
def trialCost (F : Formula n) := (n+1)*(n+5)+4*literals F+2*F.length+1

def trial (F : Formula n) (j : Fin (2^n)) : Meter Bool :=
  let e:=evalFormula (assignment j) F;⟨e.value,(n+1)*(n+5)+e.work⟩

theorem trial_value (F : Formula n) (j : Fin (2^n)) : (trial F j).value=F.eval ((HotSampling.bitIndex n).symm j) := by
  rw [trial,(eval_spec _ F).1,assignment_eq]

theorem trial_work (F : Formula n) (j : Fin (2^n)) : (trial F j).work=trialCost F := by
  simp only [trial,trialCost,(eval_spec _ F).2];omega

structure Data (m : ℕ) where
  flags : Vector Bool m
  samples : List ℤ

/-- Table setup and copies, including writing all `2*m+1` amplitudes.
`trialCost F` is independent of the ordinal, so the uniform charge sums
without evaluating the truth function a second time. -/
def setup (F : Formula n) := (n+1)^2+2*(F.length+literals F+1)

def build (F : Formula n) : Meter (Data (2^n)) :=
  let a:=Vector.ofFn (fun j=>(trial F j).value)
  ⟨⟨a,vertices a.toList⟩,setup F+2^n*(trialCost F+10)+2⟩

theorem build_work (F : Formula n) : (build F).work=setup F+2^n*10+(∑j : Fin (2^n),(trial F j).work)+2 := by
  simp [build,trial_work,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem flag (F : Formula n) (j : Fin (2^n)) : (build F).value.flags.get j=F.eval ((HotSampling.bitIndex n).symm j) := by
  change (Vector.ofFn (fun t=>(trial F t).value))[j.val]=_
  simpa using trial_value F j

theorem trials_iff (F : Formula n) : (∃j,(build F).value.flags.get j=true) ↔ ∃s,F.eval s=true := by
  constructor
  · rintro ⟨j,h⟩;exact ⟨_,(flag F j).symm.trans h⟩
  · rintro ⟨s,h⟩;exact ⟨HotSampling.bitIndex n s,by rw [flag,Equiv.symm_apply_apply,h]⟩

theorem samples_length (F : Formula n) : (build F).value.samples.length=2*2^n+1 := by
  change (vertices (build F).value.flags.toList).length=_
  rw [vertices_length,Vector.length_toList]

theorem samples_at (F : Formula n) (j : Fin (2^n)) :
    (build F).value.samples[2*j.val]?=some 1 ∧
    (build F).value.samples[2*j.val+1]?=some (amplitude (F.eval ((HotSampling.bitIndex n).symm j))) := by
  have h:=vertex_at (build F).value.flags.toList j.val (by simp)
  rw [←flag F j]
  simpa only [List.getElem?_eq_getElem (show j.val<(build F).value.flags.toList.length by simp),
    Vector.getElem_toList,Option.map_some,Vector.get] using h

/-- A total compiler; the malformed-word branch is the dense contradiction. -/
def raw (x : Word) : Meter ((d : ℕ) × Data (2^d)) :=
  let p:=prepare x
  let r:=build p.value.source
  ⟨⟨p.value.names,r.value⟩,p.work+r.work+2⟩

theorem raw_value (x : Word) : (raw x).value=⟨(load x).names,(build (load x).source).value⟩ := by
  exact congrArg (fun b : Board=>(⟨b.names,(build b.source).value⟩ : (d : ℕ) × Data (2^d))) (prepare_value x)

theorem raw_length (x : Word) : (raw x).value.2.samples.length=2*2^(load x).names+1 := by rw [raw_value];exact samples_length _

private theorem source_shape (x : Word) : (load x).source.length+literals (load x).source+(load x).names≤x.length+1 := by
  cases h:SpectralRawFormula.parse x with
  | none=>rw [show load x=⟨0,[[]]⟩ by rw [load,h];rfl];change 1≤x.length+1;omega
  | some p=>
    obtain ⟨a,b⟩:=SpectralRawFormula.parse_budget x p h
    rw [show load x=⟨p.names.length,p.formula⟩ by rw [load,h];rfl]
    change p.formula.length+(p.formula.map List.length).sum+p.names.length≤_;omega

/-- Exponential witness trials and output, with explicit polynomial-in-input
indexed work per trial. The native single-tape compiler cost is a different
quantity. -/
theorem raw_work (x : Word) : (raw x).work≤35*(x.length+1)^3+(x.length+2)^2+2*(x.length+2)+
    2^(load x).names*((x.length+2)*(x.length+6)+4*(x.length+1)+11)+6 := by
  have shape:=source_shape x
  have parse_:=prepare_work x
  have d₁ : (load x).names+1≤x.length+2 := by omega
  have d₂ : (load x).names+5≤x.length+6 := by omega
  have dims:=Nat.mul_le_mul d₁ d₂
  have start : setup (load x).source≤(x.length+2)^2+2*(x.length+2) := by
    exact Nat.add_le_add (Nat.pow_le_pow_left d₁ _) (Nat.mul_le_mul_left 2 (by omega))
  have single : trialCost (load x).source+10≤(x.length+2)*(x.length+6)+4*(x.length+1)+11 := by
    unfold trialCost;omega
  have block:=Nat.mul_le_mul_left (2^(load x).names) single
  change (prepare x).work+(build (prepare x).value.source).work+2≤_
  rw [congrArg (fun b : Board=>(build b.source).work) (prepare_value x)]
  change (prepare x).work+(setup (load x).source+2^(load x).names*(trialCost (load x).source+10)+2)+2≤_
  omega

theorem raw_robust (x : Word) (g : ℝ→ℝ) (cont : ContinuousOn g (Icc 0 1))
    (close : ∀u∈Icc (0:ℝ) 1,|g u-normalized (raw x).value.2.flags u|<1) :
    (∃u∈Icc (0:ℝ) 1,g u=0) ↔ HistoryCNF.BinarySAT x := by
  rw [raw_value] at close
  exact (normalized_robust _ (by positivity : 0<2^(load x).names) g cont close).trans ((trials_iff _).trans (load_sat x))

theorem raw_slope (x : Word) (yes : HistoryCNF.BinarySAT x) (K : ℝ)
    (bound : ∀u∈Icc (0:ℝ) 1,∀v∈Icc (0:ℝ) 1,
      |normalized (raw x).value.2.flags u-normalized (raw x).value.2.flags v|≤K*|u-v|) :
    4*(2:ℝ)^(load x).names≤K := by
  obtain ⟨j,hit⟩:=(trials_iff _).mpr ((load_sat x).mpr yes)
  rw [raw_value] at bound
  simpa using slope_lower _ j hit K bound

end PhysicalPnp.RobustWitness.Mesh
