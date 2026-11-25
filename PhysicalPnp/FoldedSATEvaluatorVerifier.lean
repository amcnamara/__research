import PhysicalPnp.FoldedSATEvaluatorCertificate

/-! A total raw-file verifier for the binary numerator. It forms the
denominator by repeated multiplication by four. The work bound charges
indexed integer operations. At any accepted address the original dense
CNF model can be read by thresholding the stored integer coordinates. -/

namespace PhysicalPnp.FoldedSAT.Evaluator.Certificate

open RobustWitness (Formula Meter)

private def denominatorLoop : ℕ→ℕ
  | 0 => 2
  | n+1 => 4*denominatorLoop n

private theorem loop_eq (n : ℕ) : denominatorLoop n=modulus n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [denominatorLoop,ih]
    unfold modulus
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,pow_add (2:ℕ) (2*n+1) 2]
    ring

/-- A finite numerator is accepted exactly when its actual integer field
value is zero and the numerator lies within the public grid. -/
def trial (F : Formula n) (a : ℕ) : Meter Bool :=
  let d := denominatorLoop n
  if a<d then
    let result := Fixed.report F d a
    ⟨decide (result.value=0),result.work+2*n+4⟩
  else ⟨false,2*n+4⟩

theorem trial_iff (F : Formula n) (a : ℕ) :
    (trial F a).value=true ↔ ∃h : a<modulus n,check F ⟨a,h⟩=true := by
  unfold trial
  rw [loop_eq]
  by_cases h : a<modulus n
  · simp [h,check]
  · simp [h]

def verifier (w : Word) (a : ℕ) : Meter Bool :=
  let p := RobustWitness.prepare w
  let result := trial p.value.source a
  ⟨result.value,p.work+result.work+1⟩

theorem verifier_iff (w : Word) : (∃a,(verifier w a).value=true) ↔ HistoryCNF.BinarySAT w := by
  have input (a : ℕ) : (verifier w a).value=(trial (RobustWitness.load w).source a).value :=
    congrArg (fun b : RobustWitness.Board=>(trial b.source a).value) (RobustWitness.prepare_value w)
  rw [←raw_iff]
  constructor
  · rintro ⟨a,yes⟩
    rw [input,trial_iff] at yes
    obtain ⟨h,hit⟩:=yes
    exact ⟨⟨_,h⟩,hit⟩
  · rintro ⟨p,yes⟩
    exact ⟨p.val,(input _).symm ▸ (trial_iff _ _).mpr ⟨p.isLt,yes⟩⟩

theorem verified_size (w : Word) (a : ℕ) (ok : (verifier w a).value=true) :
    a.size≤2*(RobustWitness.load w).names+1 ∧ a.size≤2*w.length+1 := by
  have input : (verifier w a).value=(trial (RobustWitness.load w).source a).value :=
    congrArg (fun b : RobustWitness.Board=>(trial b.source a).value) (RobustWitness.prepare_value w)
  obtain ⟨h,_⟩:=(trial_iff _ _).mp (input ▸ ok)
  have first:=Nat.size_le.mpr h
  have d:=RobustWitness.dimension w
  exact ⟨first,by omega⟩

theorem trial_work (F : Formula n) (a : ℕ) :
    (trial F a).work≤14+28*n+3*F.length+3*RobustWitness.literals F := by
  unfold trial
  dsimp only
  split
  · dsimp only
    rw [Fixed.report_work]
    omega
  · dsimp only
    omega

theorem verifier_work (w : Word) (a : ℕ) :
    (verifier w a).work≤35*(w.length+1)^3+24*(w.length+1)+8 := by
  have parse_:=RobustWitness.prepare_work w
  have typed:=trial_work (RobustWitness.load w).source a
  have earlier:=prepared_work w (0:ℚ)
  rw [Evaluator.report_work] at earlier
  have d:=RobustWitness.dimension w
  change (RobustWitness.prepare w).work+(trial (RobustWitness.prepare w).value.source a).work+1≤_
  rw [RobustWitness.prepare_value]
  omega

/-- Decode every logical site of an integer zero when its address lies in
the unit interval. The assignment and the orbit are materialized vectors. -/
def decoded (n : ℕ) (d a : ℤ) : Vector Bool n :=
  let bank := Fixed.coordinates d a n
  bank.cells.map (fun z=>decide (d<z))

private theorem threshold (d z : ℤ) (hd : 0<d) :
    decide (d<z)=decide ((1/2:ℝ)<Fixed.ratio (2*d) z) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Fixed.ratio,Int.cast_mul,Int.cast_ofNat]
  have denom : (0:ℝ)<2*d := by exact_mod_cast (show 0<2*d by omega)
  rw [lt_div_iff₀ denom,show (1/2:ℝ)*(2*(d:ℝ))=d by ring]
  exact_mod_cast Iff.rfl

theorem decoded_eq (n : ℕ) {d : ℤ} (hd : 0<d) (a : ℤ) :
    (decoded n d a).get=RobustWitness.decode (values n (Fixed.ratio d a : ℝ)) := by
  funext i
  change ((Fixed.coordinates d a n).cells.map _)[i.val]=_
  rw [Vector.getElem_map]
  change decide (d<(Fixed.coordinates d a n).cells.get i)=decide ((1/2:ℝ)<_)
  rw [threshold d _ hd,Fixed.cells hd]

theorem returned_model (F : Formula n) {d a : ℤ} (hd : 0<d) (lo : 0≤a) (hi : a≤d)
    (zero : (Fixed.report F d a).value=0) : F.eval (decoded n d a).get=true := by
  let x : ℝ := Fixed.ratio d a
  have tip0 : 0≤fold^[n] x := by
    change 0≤fold^[n] (Fixed.ratio d a : ℝ)
    rw [←Fixed.tip hd]
    unfold Fixed.ratio
    exact div_nonneg (by exact_mod_cast (Fixed.tip_range lo hi n).1) (by exact_mod_cast hd.le)
  have z:= (Fixed.report_exact (K:=ℝ) F hd a).symm
  simp only [zero,Fixed.ratio,Int.cast_zero,zero_div] at z
  change 3-4*RobustWitness.score F (values n x)+2*fold^[n] x=0 at z
  rw [decoded_eq n hd]
  exact RobustWitness.decode_model F (values n x) (by linarith)

/-- Reading the midpoint made from a supplied assignment recovers every
original bit, including bits in unsatisfying assignments. -/
theorem recovers (s : Fin n→Bool) : (decoded n (modulus n) (witness s).val).get=s := by
  have pos : 0<(modulus n:ℤ):=by unfold modulus; positivity
  rw [decoded_eq n pos]
  have e : (encode (List.ofFn s)).den=modulus n := by
    simpa only [List.length_ofFn] using denominator (List.ofFn s)
  have address : (Fixed.ratio (modulus n) (witness s).val : ℝ)=(pack n s midpoint).val := by
    change (((encode (List.ofFn s)).num:ℤ):ℝ)/((modulus n:ℤ):ℝ)=_
    rw [←e]
    simpa [point] using agrees s
  rw [address,(itinerary s midpoint).1]
  funext i
  cases h:s i <;> norm_num [RobustWitness.decode,RobustWitness.corner,h]

theorem witness_injective (n : ℕ) : Function.Injective (witness (n:=n)) := by
  intro s t eq
  have h:=congrArg (fun i : Fin (modulus n)=>(decoded n (modulus n) i.val).get) eq
  exact (recovers s).symm.trans (h.trans (recovers t))

theorem check_witness (F : Formula n) (s : Fin n→Bool) :
    check F (witness s)=F.eval s := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun h=>?_,write_model F s⟩
  have pos : 0<(modulus n:ℤ):=by unfold modulus; positivity
  have hi : ((witness s).val:ℤ)≤modulus n:=by exact_mod_cast (witness s).isLt.le
  have model:=returned_model F pos (by positivity) hi (of_decide_eq_true h)
  simpa only [recovers] using model

end PhysicalPnp.FoldedSAT.Evaluator.Certificate
