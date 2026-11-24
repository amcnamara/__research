import PhysicalPnp.VerifierMaskHornGraphExcess

/-! Pooling the extra true occurrences of satisfied clauses into one
clause gives a sharp lower bound on the number of compatible masks.
All counts are on the original spelled occurrences. -/
namespace PhysicalPnp.VerifierMaskHornGraph

open Std.Sat
open private excess_relabel from PhysicalPnp.VerifierMaskHornGraphExcess

private theorem merge_factors (a b : ℕ) :
    2^(a+b+1)-1≤(2^(a+1)-1)*(2^(b+1)-1) := by
  obtain ⟨A,ha⟩ : ∃u,2^a=u+1 := ⟨2^a-1,by have := Nat.two_pow_pos a; omega⟩
  obtain ⟨B,hb⟩ : ∃u,2^b=u+1 := ⟨2^b-1,by have := Nat.two_pow_pos b; omega⟩
  have left : 2^(a+1)-1=2*A+1 := by rw [pow_succ,ha]; omega
  have right : 2^(b+1)-1=2*B+1 := by rw [pow_succ,hb]; omega
  rw [left,right,Nat.sub_le_iff_le_add,pow_succ,pow_add,ha,hb]
  nlinarith [Nat.zero_le (A*B)]

theorem product_merge (counts : List ℕ) (positive : ∀t∈counts,0<t) :
    2^((counts.map (fun t=>t-1)).sum+1)-1≤(counts.map (fun t=>2^t-1)).prod := by
  induction counts with
  | nil=>decide
  | cons t ts ih=>
    have pos:=positive t (by simp)
    have increment : t-1+1=t := by omega
    have rest:=ih (fun u hu=>positive u (by simp [hu]))
    simp only [List.map_cons,List.sum_cons,List.prod_cons]
    exact (merge_factors _ _).trans (Nat.mul_le_mul (by rw [increment]) rest)

private theorem true_agrees (a : ℕ→Bool) (c : CNF.Clause ℕ) :
    c.countP (fun l=>l.2 == a l.1)=c.countP (VerifierMaskRigidity.truth a) := by
  apply List.countP_congr
  intro l _
  change (l.2 == a l.1)=true ↔ (a l.1 == l.2)=true
  simp only [beq_iff_eq]
  exact eq_comm

theorem raw_lower_sharp (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F)
    (a : ℕ→Bool) (sat : F.eval a=true) :
    2^(excess F a+1)-1≤Nat.card (VerifierProjectionLine.Fiber x true) := by
  let counts:=F.map (fun c=>c.countP (fun l=>l.2 == a l.1))
  have positive : ∀t∈counts,0<t := by
    intro t ht
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ht
    rw [true_agrees]
    exact List.countP_pos_iff.mpr (List.any_eq_true.mp (List.all_eq_true.mp sat c hc))
  have bound:=product_merge counts positive
  simp only [counts,List.map_map,Function.comp_def] at bound
  change 2^((F.map (fun c=>c.countP (fun l=>l.2 == a l.1)-1)).sum+1)-1≤_
  apply bound.trans
  simp_rw [true_agrees]
  exact VerifierMaskRigidity.product_bound x F parsed a

theorem dense_lower_sharp (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p)
    (a : Fin p.names.length→Bool) (sat : p.formula.eval a=true) :
    2^(excess p.formula a+1)-1≤Nat.card (VerifierProjectionLine.Fiber x true) := by
  obtain ⟨F,raw,rfl⟩:=(SpectralRawFormula.parse_eq x p).mp parsed
  let p:=SpectralRawFormula.pack F
  let A:=SpectralRawFormula.extend p a
  have inverse : A∘p.names.get=a := SpectralRawFormula.restrict_extend F a
  have restored : p.formula.relabel p.names.get=F := SpectralRawFormula.restore F
  have yes : (p.formula.relabel p.names.get).eval A=true := by rw [CNF.eval_relabel,inverse]; exact sat
  rw [restored] at yes
  have qty : excess F A=excess p.formula a := by rw [←restored,excess_relabel,inverse]
  have rawBound:=raw_lower_sharp x F raw A yes
  rwa [qty] at rawBound

theorem dense_cover_sharp (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p)
    (a : Fin p.names.length→Bool) (sat : p.formula.eval a=true) (k : ℕ)
    (small : Nat.card (VerifierProjectionLine.Fiber x true)<2^(k+2)-1) :
    ∃C,Covers (edges p.formula) C ∧ C.card≤p.names.length+k := by
  have bounded : excess p.formula a≤k := by
    by_contra! large
    have next : k+2≤excess p.formula a+1 := by omega
    have power:=Nat.pow_le_pow_right (by decide : 0<2) next
    have pos:=dense_lower_sharp x p parsed a sat
    omega
  obtain ⟨valid,card⟩:=model_cover p.formula a
  exact ⟨_,valid,card.trans (Nat.add_le_add_left bounded _)⟩

end PhysicalPnp.VerifierMaskHornGraph
