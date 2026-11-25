import PhysicalPnp.FoldedSATEvaluatorInteger

/-! Exact nominal zeros have short binary certificates. Folding inverse
branches around the midpoint gives a public denominator `2^(2*n+1)`.
The encoder takes a supplied assignment in variable order. Its work
counts integer register operations and bit inspections. -/
namespace PhysicalPnp.FoldedSAT.Evaluator.Certificate

open RobustWitness (Formula)

structure Address where
  num : ℕ
  den : ℕ
  work : ℕ
  deriving Repr

def encode : List Bool→Address
  | [] => ⟨1,2,2⟩
  | b::rest =>
    let tail := encode rest
    let den := 4*tail.den
    ⟨if b then den-tail.num else tail.num,den,tail.work+(if b then 5 else 4)⟩

def modulus (n : ℕ) : ℕ := 2^(2*n+1)

theorem denominator (bits : List Bool) : (encode bits).den=modulus bits.length := by
  induction bits with
  | nil => decide
  | cons b t ih =>
    change 4*(encode t).den=modulus (t.length+1)
    rw [ih]
    unfold modulus
    rw [show 2*(t.length+1)+1=(2*t.length+1)+2 by omega,
      pow_add (2:ℕ) (2*t.length+1) 2]
    ring

theorem interior (bits : List Bool) : 0<(encode bits).num ∧ (encode bits).num<(encode bits).den := by
  induction bits with
  | nil => decide
  | cons b t ih => cases b <;> simp only [encode,Bool.false_eq_true,↓reduceIte] <;> omega

theorem odd (bits : List Bool) : (encode bits).num%2=1 := by
  induction bits with
  | nil => decide
  | cons b t ih =>
    have bounds:=interior t
    cases b <;> simp only [encode,Bool.false_eq_true,↓reduceIte] <;> omega

theorem numerator_bits (bits : List Bool) : (encode bits).num.size≤2*bits.length+1 := by
  apply Nat.size_le.mpr
  simpa only [denominator,modulus] using (interior bits).2

theorem encode_work (bits : List Bool) : (encode bits).work≤5*bits.length+2 := by
  induction bits with
  | nil => decide
  | cons b t ih => cases b <;> simp only [encode,List.length_cons,Bool.false_eq_true,↓reduceIte] <;> omega

noncomputable def point (p : Address) : ℝ := (p.num : ℝ)/(p.den : ℝ)
noncomputable def midpoint : RobustRibbon.Interval := ⟨1/2,by constructor <;> norm_num⟩

private theorem point_step (b : Bool) (bits : List Bool) :
    point (encode (b::bits))=if b then 1-(point (encode bits))/4 else (point (encode bits))/4 := by
  obtain ⟨low,high⟩:=interior bits
  have enough : (encode bits).num≤4*(encode bits).den:=by omega
  have den : ((encode bits).den : ℝ)≠0:=by exact_mod_cast (show (encode bits).den≠0 by omega)
  cases b <;> simp only [encode,point,Bool.false_eq_true,↓reduceIte,Nat.cast_sub enough,Nat.cast_mul,Nat.cast_ofNat]
  · field_simp
    exact Or.inl (mul_comm ..)
  · field_simp
    ring

theorem agrees (s : Fin n→Bool) : point (encode (List.ofFn s))=(pack n s midpoint).val := by
  induction n with
  | zero => simp [point,encode,pack,midpoint]
  | succ n ih =>
    rw [List.ofFn_succ,point_step,pack]
    simp only [branch,←ih (s ∘ Fin.succ)]
    rfl

def check (F : Formula n) (p : Fin (modulus n)) : Bool :=
  decide ((Fixed.report F (modulus n) p.val).value=0)

def witness (s : Fin n→Bool) : Fin (modulus n) :=
  ⟨(encode (List.ofFn s)).num,by simpa only [denominator,List.length_ofFn] using (interior (List.ofFn s)).2⟩

theorem write_model (F : Formula n) (s : Fin n→Bool) (yes : F.eval s=true) :
    check F (witness s)=true := by
  let p:=encode (List.ofFn s)
  have den : p.den=modulus n:=by simpa only [List.length_ofFn] using denominator (List.ofFn s)
  have dpos : 0<(modulus n:ℤ):=by unfold modulus; positivity
  have address : (Fixed.ratio (modulus n) (witness s).val : ℝ)=(pack n s midpoint).val := by
    change ((p.num:ℤ):ℝ)/((modulus n:ℤ):ℝ)=_
    rw [←den]
    simpa [point,p] using agrees s
  have hz:=Fixed.report_exact (K:=ℝ) F dpos ((witness s).val:ℤ)
  rw [address,live F s yes midpoint] at hz
  rw [show 2*midpoint.val-1=(0:ℝ) by norm_num [midpoint]] at hz
  have pos : ((2*(modulus n:ℤ):ℤ):ℝ)≠0:=by exact_mod_cast (show 2*(modulus n:ℤ)≠0 by omega)
  have ret:= (div_eq_zero_iff.mp hz).resolve_right pos
  apply decide_eq_true
  exact_mod_cast ret

theorem check_sound (F : Formula n) (p : Fin (modulus n)) (hit : check F p=true) :
    ∃s,F.eval s=true := by
  have posN : 0<modulus n:=by unfold modulus; positivity
  have posZ : 0<(modulus n:ℤ):=by exact_mod_cast posN
  have posR : 0<(modulus n:ℝ):=by exact_mod_cast posN
  let u : ℝ:=Fixed.ratio (modulus n) p.val
  have inside : u∈Set.Icc (0:ℝ) 1 := by
    change 0≤((p.val:ℤ):ℝ)/((modulus n:ℤ):ℝ) ∧ ((p.val:ℤ):ℝ)/((modulus n:ℤ):ℝ)≤1
    push_cast
    exact ⟨div_nonneg (by positivity) posR.le,(div_le_one posR).mpr (by exact_mod_cast p.isLt.le)⟩
  have ret : (Fixed.report F (modulus n) p.val).value=0:=of_decide_eq_true hit
  have zero : signal F u=0:=by
    change signal F (Fixed.ratio (modulus n) p.val)=0
    rw [←Fixed.report_exact F posZ,ret]
    simp [Fixed.ratio]
  by_contra no
  have bound:=no_signal F no ⟨u,inside⟩
  change 1≤signal F u at bound
  linarith

theorem checked_iff (F : Formula n) : (∃p,check F p=true) ↔ ∃s,F.eval s=true :=
  ⟨fun ⟨p,h⟩=>check_sound F p h,fun ⟨s,h⟩=>⟨witness s,write_model F s h⟩⟩

theorem raw_iff (w : Word) :
    (∃p,check (RobustWitness.load w).source p=true) ↔ HistoryCNF.BinarySAT w :=
  (checked_iff _).trans (RobustWitness.load_sat w)

end PhysicalPnp.FoldedSAT.Evaluator.Certificate
