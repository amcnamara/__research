import PhysicalPnp.ClauseCoverSearchMeter

/-! A complete raw-word work bound for the signed cover search. With a
logarithmic branch depth this is a single polynomial on all inputs. The
completeness proof requires a suitable deletion set on satisfiable inputs. -/

namespace PhysicalPnp.ClauseCoverSearch

open ClauseEnergyPolynomial (Meter)
open LocalReferenceSpin (Formula)
open SpectralRawSearch (Result)

theorem work (k : ℕ) (F : Formula n) (L : ℕ) (names : n≤L) (size : LocalCNF.records F≤L) :
    (report k F).work≤8^k*nodeCost L := by
  induction k generalizing F with
  | zero => simpa only [report,pow_zero,one_mul] using leaf_work F L names size
  | succ k ih =>
    let budget := 8^k*nodeCost L
    have enough : nodeCost L≤budget :=
      Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<8) k)
    have slack : 42*L+70≤nodeCost L := by unfold nodeCost; ring_nf; omega
    have scan := pivot_work F
    have clauses := (LocalCNF.counts_le_records F).1.trans size
    have nextBill : 8^(k+1)*nodeCost L=8*budget := by dsimp [budget]; rw [pow_succ]; ring
    rw [nextBill]
    cases pivoted : pivot F with
    | none =>
      have tail := leaf_work F L names size
      simp only [report,pivot_value,pivoted]
      omega
    | some sites =>
      have perBranch (p : Fin n×Bool) : (branch (report k) F p).work≤budget+5*L+4 := by
        let R := ClausePairBlindRestriction.restrict F p.1 p.2
        have smaller := (ClausePairBlindRestriction.record_bound F p.1 p.2).trans size
        have child : (report k R).work≤budget := ih R smaller
        have parsed := ClausePairBlindRestriction.report_work F p.1 p.2
        simp only [branch,ClausePairBlindRestriction.report_value]
        change _ + (report k R).work + n + 3≤_
        omega
      have tail := first_work (branch (report k) F) (choices sites) (budget+5*L+4)
        (fun p _=>perBranch p)
      rw [choices_count pivoted] at tail
      simp only [report,pivot_value,pivoted]
      omega

def rawReport (k : ℕ) (w : Word) : Meter (Option Result) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+1⟩
  | some p =>
    let job := report k p.formula
    ⟨job.value.map (fun v=>⟨p,v.get⟩),parsed.work+job.work+2⟩

theorem raw_value (k : ℕ) (w : Word) : (rawReport k w).value=search k w := by
  cases h : SpectralRawFormula.parse w <;>
    simp [search,load,rawReport,ClauseLocalBlocks.parsePacked_value,value,h]

theorem raw_work (k : ℕ) (w : Word) : (rawReport k w).work≤1024*8^k*(w.length+1)^3 := by
  let L := w.length
  have parsed := ClauseLocalBlocks.parsePacked_work w
  have one : 1≤8^k := Nat.one_le_pow _ _ (by decide)
  have unit : 1≤(L+1)^3 := Nat.one_le_pow _ _ (by omega)
  have spare : (L+1)^3≤8^k*(L+1)^3 := Nat.le_mul_of_pos_left _ one
  change (ClauseLocalBlocks.parsePacked w).work≤35*(L+1)^3 at parsed
  change _≤1024*8^k*(L+1)^3
  rw [Nat.mul_assoc]
  cases h : SpectralRawFormula.parse w with
  | none =>
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    omega
  | some p =>
    obtain ⟨names,_,size⟩ := SpectralRawFormula.parameter_bounds w p h
    have cost := work k p.formula L names size
    change _≤8^k*(512*(L+1)^3) at cost
    rw [show 8^k*(512*(L+1)^3)=512*(8^k*(L+1)^3) by ring] at cost
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,h]
    omega

def depth (w : Word) := (w.length+1).log2

theorem logarithmic_work (w : Word) : (rawReport (depth w) w).work≤1024*(w.length+1)^6 := by
  have power : 2^(depth w)≤w.length+1 := Nat.log2_self_le (by omega)
  have cubed := Nat.pow_le_pow_left power 3
  have eight : 8^(depth w)=(2^(depth w))^3 := by
    rw [←Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  calc
    _≤1024*8^(depth w)*(w.length+1)^3 := raw_work _ _
    _≤1024*(w.length+1)^3*(w.length+1)^3 := by rw [eight]; gcongr
    _=1024*(w.length+1)^6 := by ring

end PhysicalPnp.ClauseCoverSearch
