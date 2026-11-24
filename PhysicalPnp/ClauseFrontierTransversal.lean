import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! Choose one value at each of t positions. A listed set of width w
forbids at most (w choose k) times B^(t−k) complete choices: a consistent
set of k specified pairs fixes k distinct positions. -/
namespace PhysicalPnp.ClauseFrontier

private def extensions (p : Finset (Fin t×Fin B)) : Finset (Fin t→Fin B) :=
  Finset.univ.filter fun h=>∀a∈p,h a.1=a.2

private theorem extends_iff (p : Finset (Fin t×Fin B)) (h : Fin t→Fin B) :
    h∈extensions p ↔ ∀a∈p,h a.1=a.2 := by simp [extensions]

private theorem extensions_card (p : Finset (Fin t×Fin B)) :
    (extensions p).card ≤ B^(t-p.card) := by
  classical
  by_cases live : (extensions p).Nonempty
  · obtain ⟨base,yes⟩ := live
    have obey := (extends_iff _ _).mp yes
    let dom := p.image Prod.fst
    have inj : Set.InjOn Prod.fst (p : Set (Fin t×Fin B)) := by
      intro a ha b hb eq
      exact Prod.ext eq ((obey a ha).symm.trans ((congrArg base eq).trans (obey b hb)))
    have size : dom.card=p.card := Finset.card_image_of_injOn inj
    let f (h : ↥(extensions p)) (j : ↥domᶜ) := h.val j.val
    have inject : Function.Injective f := by
      intro a b same
      apply Subtype.ext
      funext i
      by_cases used : i∈dom
      · obtain ⟨v,mem,rfl⟩ := Finset.mem_image.mp used
        exact ((extends_iff ..).mp a.property v mem).trans ((extends_iff ..).mp b.property v mem).symm
      · exact congrFun same ⟨i,Finset.mem_compl.mpr used⟩
    simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Finset.card_compl,size] using
      Fintype.card_le_of_injective f inject
  · simp [Finset.not_nonempty_iff_eq_empty.mp live]

def forbiddenTransversals (s : Finset (Fin t×Fin B)) (k : ℕ) : Finset (Fin t→Fin B) :=
  (s.powersetCard k).biUnion extensions

theorem mem_forbiddenTransversals (s : Finset (Fin t×Fin B)) (k : ℕ) (h : Fin t→Fin B) :
    h∈forbiddenTransversals s k ↔ k≤(s.filter (fun p=>h p.1=p.2)).card := by
  constructor
  · intro hit
    obtain ⟨p,choice,ext⟩ := Finset.mem_biUnion.mp hit
    obtain ⟨inside,weight⟩ := Finset.mem_powersetCard.mp choice
    rw [←weight]
    exact Finset.card_le_card (fun i hi=>Finset.mem_filter.mpr ⟨inside hi,(extends_iff ..).mp ext i hi⟩)
  · intro many
    obtain ⟨p,sub,weight⟩ := Finset.exists_subset_card_eq many
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_powersetCard.mpr ⟨sub.trans (Finset.filter_subset ..),weight⟩,
      (extends_iff ..).mpr (fun i hi=>(Finset.mem_filter.mp (sub hi)).2)⟩

private theorem forbidden_count (s : Finset (Fin t×Fin B)) (k : ℕ) :
    (forbiddenTransversals s k).card ≤ s.card.choose k*B^(t-k) := by
  have card := Finset.card_biUnion_le_card_mul (s.powersetCard k) extensions (B^(t-k))
    (fun p mem=> (Finset.mem_powersetCard.mp mem).2 ▸ extensions_card p)
  simpa only [forbiddenTransversals,Finset.card_powersetCard] using card

/-- Lists and their members may repeat positions or overlap arbitrarily.
Bounds the number of complete transversals hitting k or more cells of
at least one listed set. -/
theorem transversal_bad_count (S : List (Finset (Fin t×Fin B))) (k : ℕ) (width : ∀s∈S,s.card≤w) :
    (S.toFinset.biUnion (fun s=>forbiddenTransversals s k)).card ≤ S.length*w^k*B^(t-k) := by
  have bound (s) (mem : s∈S.toFinset) : (forbiddenTransversals s k).card≤w^k*B^(t-k) :=
    (forbidden_count s k).trans (Nat.mul_le_mul_right _
      ((Nat.choose_le_pow s.card k).trans (Nat.pow_le_pow_left (width _ (List.mem_toFinset.mp mem)) _)))
  calc
    _ ≤ S.toFinset.card*(w^k*B^(t-k)) := Finset.card_biUnion_le_card_mul _ _ _ bound
    _ ≤ S.length*(w^k*B^(t-k)) := Nat.mul_le_mul_right _ (List.toFinset_card_le S)
    _ = _ := (Nat.mul_assoc ..).symm

theorem transversal_exists (S : List (Finset (Fin t×Fin B))) (width : ∀s∈S,s.card≤w)
    (_positive : 0<k) (fits : k≤t) (alphabet : 0<B) (few : S.length*w^k<B^k) :
    ∃h : Fin t→Fin B,∀s∈S,(s.filter (fun p=>h p.1=p.2)).card<k := by
  classical
  by_contra! no
  let allBad := S.toFinset.biUnion (fun s=>forbiddenTransversals s k)
  have covers : allBad=Finset.univ := Finset.eq_univ_of_forall fun h=>by
    obtain ⟨s,mem,tooMany⟩ := no h
    exact Finset.mem_biUnion.mpr ⟨s,List.mem_toFinset.mpr mem,(mem_forbiddenTransversals ..).mpr tooMany⟩
  have cnt := transversal_bad_count S k width
  change allBad.card≤_ at cnt
  rw [covers,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at cnt
  have strict := Nat.mul_lt_mul_of_pos_right few (Nat.pow_pos alphabet (n:=t-k))
  rw [←Nat.pow_add,Nat.add_sub_of_le fits] at strict
  omega

end PhysicalPnp.ClauseFrontier
