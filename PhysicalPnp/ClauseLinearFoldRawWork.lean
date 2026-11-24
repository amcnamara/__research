import PhysicalPnp.ClauseLinearFoldRepair
import PhysicalPnp.ClauseLinearFoldWork
import PhysicalPnp.ClauseCoverSearchBudget

/-! Meter successive scans of the signed rows. Every successful fold removes
20 literal/header records. During reconstruction a vector stores the full
assignment after each restored gadget, so reading an already restored bit
costs one indexed access. The final report begins with the raw public word. -/
namespace PhysicalPnp.ClauseLinearFold

open LocalReferenceSpin (Formula)
open ClauseEnergyPolynomial (Meter)
open SpectralRawSearch (Result)

private theorem split_records (p : Pattern n) (F : Formula n) :
    LocalCNF.records (inside p F)+LocalCNF.records (outside p F)=LocalCNF.records F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    cases h : touches p c <;> simp [inside,outside,LocalCNF.records,h] at ih ⊢ <;> omega

theorem record_drop (p : Pattern n) (F : Formula n) (ok : check F p=true) :
    LocalCNF.records (fold p F)+20=LocalCNF.records F := by
  obtain ⟨_,six,_,actual⟩ := (check_iff ..).mp ok
  have map : (inside p F).map (fun c=>1+c.length)=(inside p F).map (fun _=>4) := by
    apply List.map_congr_left
    intro c hc
    obtain ⟨d,_,same⟩ := actual c hc
    have three : c.length=3 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp same).1).1
    simp [three]
  have total := split_records p F
  have near : LocalCNF.records (inside p F)=24 := by simp [LocalCNF.records,map,List.map_const',six]
  have newLen : (replacement p).length=3 := by simp [replacement]
  change 1+(replacement p).length+LocalCNF.records (outside p F)+20=_
  omega

theorem peel_size (fuel : ℕ) (F : Formula n) : LocalCNF.records (peel fuel F).result≤LocalCNF.records F := by
  induction fuel generalizing F with
  | zero => exact le_refl _
  | succ t ih =>
    cases h : discover F with
    | none => simp [peel,h]
    | some p =>
      have drop := record_drop p F (found h)
      simpa only [peel,h] using (ih (fold p F)).trans (by omega)

def peelReport : ℕ → Formula n → Meter (Folded n)
  | 0,F => ⟨⟨F,[]⟩,1⟩
  | t+1,F =>
    let scan:=scanReport F
    match scan.value with
    | none => ⟨⟨F,[]⟩,scan.work+1⟩
    | some p => let tail:=peelReport t (fold p F)
                ⟨⟨tail.value.result,p::tail.value.patterns⟩,scan.work+tail.work+5*LocalCNF.records F+8⟩

theorem peel_value (fuel : ℕ) (F : Formula n) : (peelReport fuel F).value=peel fuel F := by
  induction fuel generalizing F with
  | zero => rfl
  | succ t ih => cases h : discover F <;> simp [peelReport,peel,scan_value,h,ih]

theorem peel_work (fuel : ℕ) (F : Formula n) (L : ℕ) (h : LocalCNF.records F≤L) :
    (peelReport fuel F).work≤(fuel+1)*(6000016*(L+1)^5) := by
  let B := 6000016*(L+1)^5
  have scan := scan_work F L h
  have overhead : 6000000*(L+1)^5+5*L+8≤B := by dsimp [B]; ring_nf; omega
  induction fuel generalizing F with
  | zero => change 1≤1*B; dsimp [B]; ring_nf; omega
  | succ t ih =>
    have step : (t+1+1)*B=(t+1)*B+B := Nat.succ_mul _ _
    cases hit : discover F with
    | none => simp only [peelReport,scan_value,hit]; change _≤(t+1+1)*B; rw [step]; omega
    | some p =>
      have drop := record_drop _ _ (found hit)
      have tail := ih (fold p F) (by omega) (scan_work _ L (by omega))
      change (peelReport t (fold p F)).work≤(t+1)*B at tail
      simp only [peelReport,scan_value,hit]
      change _≤(t+1+1)*B
      rw [step]; omega

def replay : List (Pattern n) → Vector Bool n → Meter (Vector Bool n)
  | [],v => ⟨v,1⟩
  | p::ps,v => let tail:=replay ps v
               ⟨Vector.ofFn (restore p tail.value.get),tail.work+32*n+1⟩

theorem replay_read (ps : List (Pattern n)) (v : Vector Bool n) :
    (replay ps v).value.get=ps.foldr restore v.get := by
  induction ps with
  | nil => rfl
  | cons p ps ih => funext j; simp [replay,ih,Vector.get]

theorem replay_work (ps : List (Pattern n)) (v : Vector Bool n) : (replay ps v).work=1+ps.length*(32*n+1) := by
  induction ps with
  | nil => simp [replay]
  | cons p ps ih => simp only [replay,ih,List.length_cons,Nat.succ_mul]; omega

def solveReport (k : ℕ) (F : Formula n) : Meter (Option (Vector Bool n)) :=
  let prep:=peelReport (F.length/5) F
  let child:=ClauseCoverSearch.report k prep.value.result
  match child.value with
  | none => ⟨none,prep.work+child.work+1⟩
  | some v => let restored:=replay prep.value.patterns v
              ⟨some restored.value,prep.work+child.work+restored.work+2⟩

theorem solve_value (k : ℕ) (F : Formula n) : (solveReport k F).value.map Vector.get=solve k F := by
  have same : peel (F.length/5) F=preprocess F := rfl
  cases hit : ClauseCoverSearch.run k (preprocess F).result <;>
    simp [solveReport,solve,peel_value,ClauseCoverSearch.value,same,hit,replay_read,recover]

theorem solve_work (k : ℕ) (F : Formula n) (L : ℕ) (names : n≤L) (h : LocalCNF.records F≤L) :
    (solveReport k F).work≤6000100*(L+1)^6+8^k*ClauseCoverSearch.nodeCost L := by
  let z:=preprocess F
  have rows := (LocalCNF.counts_le_records F).1.trans h
  have prep := peel_work (F.length/5) F L h
  have degree : F.length/5+1≤L+1 := by omega
  have total : (peelReport (F.length/5) F).work≤6000016*(L+1)^6 := by
    apply (prep.trans (Nat.mul_le_mul_right _ degree)).trans
    exact le_of_eq (by ring)
  have child := ClauseCoverSearch.work k z.result L names ((peel_size _ F).trans h)
  have sub := accounting (F.length/5) F
  have count : z.patterns.length≤L := by change (preprocess F).patterns.length≤L; unfold preprocess; omega
  have replayMax := Nat.mul_le_mul count (Nat.add_le_add_right (Nat.mul_le_mul_left 32 names) 1)
  have slack : 6000016*(L+1)^6+L*(32*L+1)+3≤6000100*(L+1)^6 := by ring_nf; omega
  have same : peel (F.length/5) F=z := rfl
  cases hit : ClauseCoverSearch.run k z.result with
  | none =>
    simp only [solveReport,peel_value,same,ClauseCoverSearch.value,hit]
    omega
  | some v =>
    simp only [solveReport,peel_value,same,ClauseCoverSearch.value,hit,replay_work]
    omega

def rawReport (k : ℕ) (w : Word) : Meter (Option Result) :=
  let source:=ClauseLocalBlocks.parsePacked w
  match source.value with
  | none => ⟨none,source.work+1⟩
  | some p => let solved:=solveReport k p.formula
              ⟨solved.value.map (fun v=>⟨p,v.get⟩),source.work+solved.work+2⟩

theorem raw_value (k : ℕ) (w : Word) : (rawReport k w).value=search k w := by
  cases hit : SpectralRawFormula.parse w with
  | none => simp [rawReport,search,ClauseLocalBlocks.parsePacked_value,hit]
  | some p =>
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,search,hit,Option.bind_some]
    change _=(solve k p.formula).bind (fun x=>some (⟨p,x⟩ : Result))
    rw [←solve_value]
    cases (solveReport k p.formula).value <;> rfl

theorem raw_work (k : ℕ) (w : Word) :
    (rawReport k w).work≤6000200*(w.length+1)^6+8^k*ClauseCoverSearch.nodeCost w.length := by
  let L:=w.length
  have parse := ClauseLocalBlocks.parsePacked_work w
  change (ClauseLocalBlocks.parsePacked w).work≤35*(L+1)^3 at parse
  have slack : 35*(L+1)^3+6000100*(L+1)^6+2≤6000200*(L+1)^6 := by ring_nf; omega
  cases hit : SpectralRawFormula.parse w with
  | none => simp only [rawReport,ClauseLocalBlocks.parsePacked_value,hit]; change _≤6000200*(L+1)^6+8^k*ClauseCoverSearch.nodeCost L; omega
  | some p =>
    obtain ⟨n,_,r⟩ := SpectralRawFormula.parameter_bounds w p hit
    have work := solve_work k p.formula L n r
    simp only [rawReport,ClauseLocalBlocks.parsePacked_value,hit]
    change _≤6000200*(L+1)^6+8^k*ClauseCoverSearch.nodeCost L
    omega

end PhysicalPnp.ClauseLinearFold
