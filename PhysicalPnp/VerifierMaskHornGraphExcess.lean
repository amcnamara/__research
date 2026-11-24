import PhysicalPnp.VerifierMaskHornGraph
import PhysicalPnp.VerifierMaskRigidityCount

/-! From a model to a signed-vertex cover whose excess over the perfect
matching is bounded by the logarithm of the accepting-mask count. Each
clause keeps its first true occurrence and nominates the names of the
remaining true occurrences for deletion. A name pays only once. -/
namespace PhysicalPnp.VerifierMaskHornGraph

open Std.Sat

def excess (F : CNF I) (a : I→Bool) : ℕ :=
  (F.map (fun c=>c.countP (fun l=>l.2 == a l.1)-1)).sum

private def extras (a : Fin v→Bool) (c : CNF.Clause (Fin v)) : List (Fin v) :=
  ((c.filter (fun l=>l.2 == a l.1)).tail).map Prod.fst

def dropped (F : CNF (Fin v)) (a : Fin v→Bool) : Finset (Fin v) :=
  (F.flatMap (extras a)).toFinset

theorem dropped_card (F : CNF (Fin v)) (a : Fin v→Bool) : (dropped F a).card≤excess F a := by
  apply (List.toFinset_card_le _).trans
  rw [List.length_flatMap]
  simp [excess,extras,List.countP_eq_length_filter]

private theorem one_outside (D : Finset (Fin v)) (ls : CNF.Clause (Fin v))
    (tail : ∀l∈ls.tail,l.1∈D) : ls.countP (fun l=>decide (l.1∉D))≤1 := by
  cases ls with
  | nil=>simp
  | cons l t=>
    have zero:t.countP (fun l=>decide (l.1∉D))=0 := by simpa [List.countP_eq_zero] using tail
    rw [List.countP_cons,zero,Nat.zero_add]
    split <;> decide

theorem dropped_horn (F : CNF (Fin v)) (a : Fin v→Bool) (c : CNF.Clause (Fin v)) (hc : c∈F) :
    c.countP (fun l=>decide (l.1∉dropped F a) && (l.2 == a l.1))≤1 := by
  rw [←List.countP_filter]
  apply one_outside
  intro l hl
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨c,hc,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

def modelCover (F : CNF (Fin v)) (a : Fin v→Bool) : Finset (Vertex v) := ofDeletion (dropped F a) a

theorem model_cover (F : CNF (Fin v)) (a : Fin v→Bool) :
    Covers (edges F) (modelCover F a) ∧ (modelCover F a).card≤v+excess F a := by
  have covered:=ofDeletion_covered F (dropped F a) a (dropped_horn F a)
  refine ⟨covered,?_⟩
  rw [modelCover,(cover_decode F _ covered).1,deletions_ofDeletion]
  exact Nat.add_le_add_left (dropped_card F a) _

private theorem product_excess (F : CNF ℕ) (a : ℕ→Bool) (sat : F.eval a=true) :
    2^excess F a≤(F.map (fun c=>2^c.countP (VerifierMaskRigidity.truth a)-1)).prod := by
  induction F with
  | nil=>simp [excess]
  | cons c cs ih=>
    have head : c.eval a=true := List.all_eq_true.mp sat c (by simp)
    have rest : CNF.eval a cs=true := List.all_eq_true.mpr (fun l hl=>List.all_eq_true.mp sat l (by simp [hl]))
    have positive : 0<c.countP (VerifierMaskRigidity.truth a) := List.countP_pos_iff.mpr (List.any_eq_true.mp head)
    have same : c.countP (fun l=>l.2 == a l.1)=c.countP (VerifierMaskRigidity.truth a) := by
      apply List.countP_congr
      intro l _
      change (l.2 == a l.1)=true ↔ (a l.1 == l.2)=true
      simp only [beq_iff_eq]
      exact eq_comm
    have one_factor (t : ℕ) (pos : 0<t) : 2^(t-1)≤2^t-1 := by
      cases t with
      | zero=>omega
      | succ t=>simp only [Nat.succ_sub_one,pow_succ]; have := Nat.two_pow_pos t; omega
    change 2^((c.countP (fun l=>l.2 == a l.1)-1)+excess cs a)≤_
    rw [same,pow_add,List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (one_factor _ positive) (ih rest)

theorem raw_lower (x : Word) (F : CNF ℕ) (parsed : HistoryCNF.parse x=some F)
    (a : ℕ→Bool) (sat : F.eval a=true) : 2^excess F a≤Nat.card (VerifierProjectionLine.Fiber x true) :=
  (product_excess F a sat).trans (VerifierMaskRigidity.product_bound x F parsed a)

private theorem excess_relabel (F : CNF I) (s : I→J) (a : J→Bool) : excess (F.relabel s) a=excess F (a∘s) := by
  simp [excess,CNF.relabel,CNF.Clause.relabel,List.map_map,List.countP_map,Function.comp_def]

theorem dense_lower (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p)
    (a : Fin p.names.length→Bool) (sat : p.formula.eval a=true) :
    2^excess p.formula a≤Nat.card (VerifierProjectionLine.Fiber x true) := by
  obtain ⟨F,raw,rfl⟩:=(SpectralRawFormula.parse_eq x p).mp parsed
  let p:=SpectralRawFormula.pack F
  let A:=SpectralRawFormula.extend p a
  have inverse : A∘p.names.get=a := SpectralRawFormula.restrict_extend F a
  have restored : p.formula.relabel p.names.get=F := SpectralRawFormula.restore F
  have yes : (p.formula.relabel p.names.get).eval A=true := by rw [CNF.eval_relabel,inverse]; exact sat
  rw [restored] at yes
  have qty : excess F A=excess p.formula a := by rw [←restored,excess_relabel,inverse]
  have rawBound:=raw_lower x F raw A yes
  rwa [qty] at rawBound

theorem dense_cover (x : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse x=some p)
    (a : Fin p.names.length→Bool) (sat : p.formula.eval a=true) (k : ℕ)
    (small : Nat.card (VerifierProjectionLine.Fiber x true)<2^(k+1)) :
    ∃C,Covers (edges p.formula) C ∧ C.card≤p.names.length+k := by
  have bounded : excess p.formula a≤k := by
    by_contra! large
    have power:=Nat.pow_le_pow_right (by decide : 0<2) large
    have pos:=dense_lower x p parsed a sat
    omega
  obtain ⟨valid,card⟩:=model_cover p.formula a
  exact ⟨_,valid,card.trans (Nat.add_le_add_left bounded _)⟩

end PhysicalPnp.VerifierMaskHornGraph
