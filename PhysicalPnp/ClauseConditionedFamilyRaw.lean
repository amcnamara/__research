import PhysicalPnp.ClauseConditionedFamily

/-! The one-pin reader on ordinary binary words. Dense packing is allowed to
permute all names, including after an arbitrary sparse injective naming. -/
namespace PhysicalPnp.ClauseConditioned.Family

open Std.Sat (CNF)
open ClauseLocalAffine (Bits)

def names (m : ℕ) : Names m (m+3) := finSumFinEquiv

def word (H : CNF (Fin m)) (want : Bits m) : Word :=
  HistoryCNF.serialize (formula (names m) H want)

theorem full (e : Names m n) (H : CNF (Fin m)) (want : Bits m) :
    ClauseOccurrenceQuotient.Full (formula e H want) := by
  intro v
  obtain ⟨i,rfl⟩ := e.surjective v
  cases i with
  | inl i => exact ⟨_,wide_mem e H want i,by simp [wide,data]⟩
  | inr j => exact ⟨_,guard_mem e H want j,by simp [guard]⟩

theorem relabel (e : Names m n) (f : Fin n ≃ Fin N) (H : CNF (Fin m)) (want : Bits m) :
    (formula e H want).relabel f=formula (e.trans f) H want := by
  simp [formula,guards,wide,data,guard,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def]

theorem raw_decision (e : Names m n) (H : CNF (Fin m)) (want : Bits m) (f : Fin n ↪ ℕ)
    (w : Word) (parsed : HistoryCNF.parse w=some ((formula e H want).relabel f)) :
    (Raw.report w).value.isSome=H.eval want := by
  let G := formula e H want
  let p := SpectralRawFormula.pack (G.relabel f)
  obtain ⟨d,rename,_⟩ := ClauseOccurrenceQuotient.packing_names G (full e H want) f
  have got : SpectralRawFormula.parse w=some p := by simp [SpectralRawFormula.parse,parsed,p,G]
  have shape : p.formula=formula (e.trans d) H want := rename.symm.trans (relabel e d H want)
  have erase (v : Option (ClauseFrontierAffine.Data p.names.length)) :
      (v.map (fun u=>(VerifierMaskHornEmit.emit w p u).value)).isSome=v.isSome := by cases v <;> rfl
  rw [Raw.parsed_value w p got,erase,shape,decision]

theorem canonical (H : CNF (Fin m)) (want : Bits m) :
    (Raw.report (word H want)).value.isSome=H.eval want :=
  raw_decision (names m) H want ⟨Fin.val,Fin.val_injective⟩ _ (HistoryCNF.parse_serialize _)

theorem records (e : Names m n) (H : CNF (Fin m)) (want : Bits m) :
    LocalCNF.records (formula e H want)=LocalCNF.records H+6+5*m := by
  simp [formula,guards,wide,LocalCNF.records,CNF.relabel,CNF.Clause.relabel,
    List.map_map,Function.comp_def,Nat.mul_comm]
  omega

theorem rows (e : Names m n) (H : CNF (Fin m)) (want : Bits m) :
    (formula e H want).length=H.length+3+m := by simp [formula,guards,CNF.relabel,Nat.add_assoc]

theorem word_size (H : CNF (Fin m)) (want : Bits m) :
    (word H want).length≤1+(2*(m+3).size+3)*(LocalCNF.records H+6+5*m) := by
  simpa only [word,records] using HistoryCNF.serialize_length (formula (names m) H want)

end PhysicalPnp.ClauseConditioned.Family
