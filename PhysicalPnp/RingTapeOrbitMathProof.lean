import PhysicalPnp.RingTapeOrbitMath
import PhysicalPnp.WiringTripleRouting

/-! The native key search walks the very same cycle as the typed routing
permutation, including the singleton and wraparound cases. -/
namespace PhysicalPnp.RingTapeOrbitMath
open WiringTripleRouting

theorem seek_map (xs : List V) (key ordinal : V→ℕ) (base : ℕ) (test : ℕ→ℕ→Bool)
    (ordered : ∀j : Fin xs.length,ordinal (xs.get j)=base+j.val) :
    seek (xs.map key) base test=(xs.find? (fun s=>test (ordinal s) (key s))).map ordinal := by
  induction xs generalizing base with
  | nil => rfl
  | cons a xs ih =>
    have first : ordinal a=base := by simpa using ordered ⟨0,by simp⟩
    have tail (j : Fin xs.length) : ordinal (xs.get j)=(base+1)+j.val := by
      simpa [Nat.add_assoc,Nat.add_comm 1 j.val] using ordered j.succ
    simp only [List.map_cons,seek,List.find?_cons,first]
    cases h:test base (key a)
    · simpa [h] using ih (base+1) tail
    · simp [h,first]

/-- The first larger element of a sorted cyclic list, or its head after its final
element, agrees with mathlib's permutation of that list. -/
theorem next_sorted [DecidableEq V] (ord : V→ℕ) (xs : List V) (o : V)
    (hd : xs.Nodup) (sorted : xs.Pairwise fun a b=>ord a<ord b) (member : o∈xs) :
    ((xs.find? (fun t=>decide (ord o<ord t))).orElse (fun _=>xs.head?))=some (xs.formPerm o) := by
  obtain ⟨front,back,rfl⟩:=List.mem_iff_append.mp member
  have order:=List.pairwise_append.mp sorted
  have skipped : front.find? (fun t=>decide (ord o<ord t))=none := List.find?_eq_none.mpr (by
    intro t ht
    have before:=order.2.2 t ht o List.mem_cons_self
    simpa only [decide_eq_true_eq,not_lt] using before.le)
  rw [List.find?_append,skipped]
  cases back with
  | nil =>
    have idx:=List.formPerm_apply_getElem (front++[o]) hd front.length (by simp)
    have item : (front++[o])[front.length]=o := by simp
    rw [item] at idx
    have mod0 : (front.length+1)%(front++[o]).length=0 := by simp
    simp only [Fin.getElem_fin,mod0] at idx
    cases front with
    | nil => simp [List.find?_cons,idx]
    | cons a ls => simp [List.find?_cons,idx]
  | cons a back =>
    have more : ord o<ord a := (List.pairwise_cons.mp order.2.1).1 a List.mem_cons_self
    have idx:=List.formPerm_apply_lt_getElem (front++o::a::back) hd front.length (by simp)
    rw [List.getElem_append_right (Nat.le_refl _),List.getElem_append_right (by omega)] at idx
    simpa [List.find?_cons,more] using congrArg some idx.symm

abbrev ordinal (s : Occ m) := (finProdFinEquiv s).val

theorem ordered_occurrences (m : ℕ) (j : Fin (occurrences m).length) :
    ordinal ((occurrences m).get j)=j.val := by
  simp [occurrences,ordinal,List.get_eq_getElem,Nat.mod_add_div]

private theorem map_next (a b : Option V) (f : V→T) :
    ((a.map f).orElse (fun _=>b.map f))=(a.orElse (fun _=>b)).map f := by cases a <;> rfl

theorem nextKey_eq (key : Occ m→ℕ) (s : Occ m) :
    nextKey ((occurrences m).map key) (ordinal s) (key s)=ordinal (next key s) := by
  let xs:=occurrences m
  let ids:=fiber key (key s)
  have aligned (j : Fin xs.length) : ordinal (xs.get j)=0+j.val := by
    simpa using ordered_occurrences m j
  have first := seek_map xs key ordinal 0 (fun j a=>decide (ordinal s<j ∧ a=key s)) aligned
  have second := seek_map xs key ordinal 0 (fun _ a=>decide (a=key s)) aligned
  have cut : ids.find? (fun a=>decide (ordinal s<ordinal a))=
    xs.find? (fun a=>decide (ordinal s<ordinal a ∧ key a=key s)) := by
    simp [ids,xs,fiber,List.find?_filter,and_comm]
  have head : ids.head?=xs.find? (fun a=>decide (key a=key s)) := List.head?_filter
  have hd : ids.Nodup := (unique_occurrences m).filter _
  have sorted : xs.Pairwise (fun a b=>ordinal a<ordinal b) := by
    refine List.pairwise_iff_getElem.mpr (fun i j hi hj lt=>?_)
    change ordinal ((occurrences m).get ⟨i,hi⟩)<ordinal ((occurrences m).get ⟨j,hj⟩)
    rw [ordered_occurrences,ordered_occurrences];exact lt
  have ordIds : ids.Pairwise (fun a b=>ordinal a<ordinal b) :=
    sorted.sublist List.filter_sublist
  have cycle:=next_sorted ordinal ids s hd ordIds ((mem_fiber ..).mpr rfl)
  unfold nextKey
  rw [first,second,←cut,←head]
  rw [map_next,cycle]
  rfl

theorem nextKey_name (F : List (SharingCircle.Triple ℕ)) (s : Occ F.length) :
    nextKey ((occurrences F.length).map (name F)) (finProdFinEquiv s).val (name F s)=
      (finProdFinEquiv (next (name F) s)).val := nextKey_eq _ _

end PhysicalPnp.RingTapeOrbitMath
