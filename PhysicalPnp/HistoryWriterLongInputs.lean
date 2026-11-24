import PhysicalPnp.HistoryWriterReduction

/-! Every ordinary NP language reduces to well-formed binary SAT files
beyond any prescribed length. Extra clock padding costs polynomial time. -/
namespace PhysicalPnp.HistoryWriter.Reduction

open private frame from PhysicalPnp.HistoryCNF

theorem depth_lt_file_length (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (w d z : ℕ) :
    d < (Logical.file D e x w d z).length := by
  have framing (F : BinarySATRaw.Formula) : F.length < (frame BinarySATRaw.clauseCode F).length := by
    induction F with
    | nil => simp [frame]
    | cons c cs ih => simp [frame]; omega
  have rows (f : Fin d → Word) : (LocalCNF.each fun i => Logical.unit (f i)).length = d := by
    simp [LocalCNF.each,Logical.unit,List.map_ofFn,Function.comp_def]
  have left : (Logical.left D e d).length = d := rows _
  have lower : d ≤ (Logical.raw D e x w d z).length := by
    simp only [Logical.raw,List.length_append,left]
    omega
  exact lower.trans_lt (framing _)

/-- Adding any polynomial number of idle steps preserves what the file says
about the original verifier deadline. -/
theorem extra_correct (V : Machine) (s t extra : Polynomial ℕ) (x : Word)
    (total : ∀ z : Word, z.length ≤ s.eval x.length →
      ∃ b, (V.run (V.initial x z) (t.eval x.length)).control = .halt b) :
    HistoryCNF.binarySATLanguage (output V s (t+extra) x) = true ↔
      ∃ z : Word, z.length ≤ s.eval x.length ∧ (V.run (V.initial x z) (t.eval x.length)).control = .halt true := by
  have time : t.eval x.length ≤ (t+extra).eval x.length := by simp
  have later (z : Word) (short : z.length ≤ s.eval x.length) : ∃ b,
      (V.run (V.initial x z) ((t+extra).eval x.length)).control = .halt b := by
    obtain ⟨b,stops⟩ := total z short
    exact ⟨b,V.halt_persists _ time stops⟩
  rw [HistoryCNF.binarySATLanguage_correct,output,padded_iff V x _ _ later]
  refine exists_congr (fun z => and_congr_right fun short => ⟨fun yes => ?_,V.halt_persists _ time⟩)
  obtain ⟨b,early⟩ := total z short
  exact (V.halt_unique _ early yes) ▸ early

theorem long_many_one {L : Language} (inNP : InNP L) (B : ℕ) :
    ∃ f : Word → Word, MachineReduction.Writes f ∧ ∀ x,
      B < (f x).length ∧ (HistoryCNF.parse (f x)).isSome ∧ L x = HistoryCNF.binarySATLanguage (f x) := by
  obtain ⟨V,s,t,total,accept⟩ := inNP
  let padded := t + Polynomial.C B
  refine ⟨output V s padded,writes V s padded,fun x => ?_⟩
  let n := x.length
  have time : padded.eval n = t.eval n+B := by simp [padded]
  have reach := depth_lt_file_length V.device (HistoryCNF.siteIndex V) x (s.eval n) (2*(padded.eval n+n+s.eval n+1)+1)
    (2*padded.eval n+n+s.eval n+3)
  refine ⟨lt_trans (by omega) reach,?_,Bool.eq_iff_iff.mpr ((accept x).trans (extra_correct V s t _ x (total x)).symm)⟩
  simp only [output,Logical.parse,Option.isSome_some]

end PhysicalPnp.HistoryWriter.Reduction
