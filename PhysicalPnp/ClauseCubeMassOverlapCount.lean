import PhysicalPnp.ClauseCubeMassRaw

/-! The compressed overlapping family accepts every assignment except
zero and the n singleton assignments. -/
namespace PhysicalPnp.ClauseCubeMass.Overlap

private def singletonWord (o : Option (Fin n)) : Bits n :=
  fun j=>match o with | none=>false | some i=>decide (j=i)

private theorem injective (n : ℕ) : Function.Injective (singletonWord (n:=n)) := by
  intro a b h
  cases a with
  | none=>cases b with
    | none=>rfl
    | some i=>have got:=congrFun h i;simp [singletonWord] at got
  | some i=>cases b with
    | none=>have got:=congrFun h i;simp [singletonWord] at got
    | some j=>have got:=congrFun h i;simpa [singletonWord] using got

private theorem rejections (n : ℕ) (hn : 0<n) :
    (Finset.univ.filter (fun x : Bits n=>(formula n).eval x=false))=Finset.univ.image singletonWord := by
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · intro no
    by_cases some_ : ∃i,x i=true
    · obtain ⟨i,on_⟩:=some_
      refine ⟨some i,funext fun j=>?_⟩
      by_cases eq:j=i
      · subst j;simp [singletonWord,on_]
      · have off : x j≠true:=by
          intro onJ;have:= (eval_iff x hn).mpr ⟨j,i,eq,onJ,on_⟩;simp [no] at this
        simp [singletonWord,eq,Bool.eq_false_of_not_eq_true off]
    · exact ⟨none,funext fun j=>(Bool.eq_false_of_not_eq_true (fun lim=>some_ ⟨j,lim⟩)).symm⟩
  · rintro ⟨o,rfl⟩
    apply Bool.eq_false_of_not_eq_true
    intro ok
    obtain ⟨i,j,ne,hi,hj⟩:=(eval_iff _ hn).mp ok
    cases o with
    | none=>simp [singletonWord] at hi
    | some a=>simp [singletonWord] at hi hj;exact ne (hi.trans hj.symm)

theorem exact_count (n : ℕ) (hn : 0<n) : count (formula n)=2^n-(n+1) := by
  have negs := congrArg Finset.card (rejections n hn)
  rw [Finset.card_image_of_injective _ (injective n),Finset.card_univ,Fintype.card_option,Fintype.card_fin] at negs
  have total:=Finset.filter_card_add_filter_neg_card_eq_card (s:=Finset.univ) (fun x : Bits n=>(formula n).eval x=true)
  simp only [Bool.not_eq_true,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at total
  rw [count_eq,Fintype.card_subtype];omega

theorem raw_exact (n : ℕ) (hn : 0<n) : raw (file (formula n))=2^n-(n+1) := (file_count _).trans (exact_count n hn)

end PhysicalPnp.ClauseCubeMass.Overlap
