import SafeFindRemoval
import SafeFindPresented

/-! Terminal certification applies to the *actual output list*. The
caller never constructs the entire family to obtain its cardinality. -/
namespace SafeFind
open Finset

variable {n s d : ℕ} {g : Graph} {h : History} {l : List Word}

def ones (n : ℕ) (w : Word) := univ.filter fun i : Fin n => bit w i = true

theorem encode_count (dup : l.Nodup) (len : ∀ w ∈ l, w.length = n) :
    (l.toFinset.image (ones n)).card = l.length := by
  suffices Set.InjOn (ones n) ↑l.toFinset by
    rw [card_image_of_injOn this,List.toFinset_card_of_nodup dup]
  intro u hu v hv eq
  have a := len _ (List.mem_toFinset.mp hu)
  have b := len _ (List.mem_toFinset.mp hv)
  apply List.ext_getElem (a.trans b.symm)
  intro i hi hj
  have K : (⟨i,by omega⟩ : Fin n) ∈ ones n u ↔ (⟨i,by omega⟩ : Fin n) ∈ ones n v := by
    rw [eq]
  simpa [ones,bit,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,← Bool.eq_iff_iff] using K

theorem shatter_pair {s : Finset (Fin n)}
    (ok : ∀ w ∈ l, OpenAt n h w)
    (sh : (l.toFinset.image (ones n)).Shatters s)
    (i : Fin n) (hi : i ∈ s) (j : Fin n) (hj : j ∈ s) (lt : i < j) :
    Full n h (i.val,j.val) := by
  refine ⟨⟨lt,j.isLt⟩,?_⟩
  rintro ⟨u,v⟩
  let mark := fun k : Fin n => if k = i then u else v
  obtain ⟨U,hU,hit⟩ := sh (filter_subset (fun k => mark k = true) s)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hU
  have atBit (k : Fin n) (hk : k ∈ s) : bit w k.val = mark k := by
    apply Bool.eq_iff_iff.mpr
    have e : k ∈ s ∩ ones n w ↔ k ∈ s.filter (fun k => mark k = true) := by rw [hit]
    simpa only [ones,mem_inter,mem_filter,mem_univ,hk,true_and] using e
  refine ⟨w,ok w (List.mem_toFinset.mp hw),?_⟩
  simp only [observe,atBit i hi,atBit j hj,mark,if_pos rfl,if_neg (ne_of_gt lt)]

theorem terminal_count (ok : ∀ w ∈ l, OpenAt n h w) (dup : l.Nodup)
    (all : ∀ e, Full n h e → e ∈ g) (dead : eligible n d g = []) :
    l.length ≤ 1 + n * 2^d := by
  rw [← encode_count dup (n:=n) (fun w hw => (ok w hw).1)]
  apply peeled_bound _ dead
  intro t ht i hi j hj ne
  apply (linked_iff ..).mpr
  rcases lt_or_gt_of_ne ne with a|b
  · exact Or.inl (all _ (shatter_pair ok ht i hi j hj a))
  · exact Or.inr (all _ (shatter_pair ok ht j hj i hi b))

def limit (n d : ℕ) := 1 + n * 2^d

theorem terminal_complete (ok : InRange n h) (all : ∀ e, Full n h e → e ∈ g)
    (dead : eligible n d g = []) (w : Word) :
    w ∈ words n (limit n d + 1) h [] ↔ OpenAt n h w := by
  have a := base_sample ok (limit n d + 1)
  have upper := terminal_count a.sound a.unique all dead
  exact ⟨a.sound w,a.covers (Nat.lt_succ_of_le upper) w⟩

#print axioms terminal_complete
end SafeFind
