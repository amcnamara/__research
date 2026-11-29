import DistantStarDeletion
import DistantStarProductLaw

/-! From selected lists of actual exterior names to every normalized projected
atom, with explicit forest certificates on the residual small pieces. -/
namespace DistantStar
open AffineProjection ShortParity Classical

def namesMask (n : Nat) (xs : List Nat) : Mask n :=
  fun i => decide (boundary xs i.val = 1)

private theorem mask_append (xs ys : List Nat) :
    namesMask n (xs ++ ys) = sx (namesMask n xs) (namesMask n ys) := by
  funext i
  simp only [namesMask, boundary, List.count_append, sx]
  by_cases a : xs.count i.val % 2 = 1 <;> by_cases b : ys.count i.val % 2 = 1 <;>
    simp [a,b] <;> omega

theorem mask_span (rows : List (List Nat)) (a : Mask n) :
    Spanned (rows.map (namesMask n)) a ↔
      ∃ picked : List (List Nat), picked.Sublist rows ∧ namesMask n picked.flatten = a := by
  induction rows generalizing a with
  | nil =>
    change a = emptyMask ↔ _
    constructor
    · rintro rfl; exact ⟨[],.slnil,rfl⟩
    · rintro ⟨xs,sub,eq⟩; cases sub; exact eq.symm
  | cons r rs ih =>
    change (Spanned (rs.map _) a ∨ Spanned (rs.map _) (sx a (namesMask n r))) ↔ _
    constructor
    · rintro (old|new)
      · obtain ⟨xs,sub,same⟩ := (ih a).mp old; exact ⟨xs,sub.cons r,same⟩
      · obtain ⟨xs,sub,same⟩ := (ih _).mp new
        refine ⟨r::xs,sub.cons₂ r,?_⟩
        rw [List.flatten_cons, mask_append, same, sx_comm (namesMask n r), sx_twice]
    · rintro ⟨xs,sub,same⟩
      rcases List.sublist_cons_iff.mp sub with old | ⟨rest,rfl,new⟩
      · exact Or.inl ((ih a).mpr ⟨xs,old,same⟩)
      · apply Or.inr; apply (ih _).mpr
        refine ⟨rest,new,?_⟩
        rw [List.flatten_cons,mask_append,sx_comm (namesMask n r)] at same
        rw [←same,sx_twice]

theorem padded_read (a : Mask v) (i : Fin (h+v)) :
    join a (emptyMask : Mask h) i = if ok : i.val<v then a ⟨i.val,ok⟩ else false := by
  induction v with
  | zero => simp [join,emptyMask]
  | succ v ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [join]
    · by_cases ok : j.val<v
      · simp [join,ih,Fin.val_succ,ok,Nat.succ_lt_succ ok,tailMask]
      · have large : ¬j.val+1 < v+1 := by omega
        simp [join,ih,Fin.val_succ,ok,large]

private theorem local_mask (xs : List Nat) (inside : ∀ z ∈ xs, z<v) :
    namesMask (h+v) xs = join (namesMask v xs) (emptyMask : Mask h) := by
  funext i; rw [padded_read]
  by_cases near : i.val<v
  · simp [near,namesMask]
  · have miss : i.val ∉ xs := fun m => near (inside _ m)
    simp [near,namesMask,boundary,List.count_eq_zero_of_not_mem miss]

private theorem pad_injective {a b : Mask v} (eq : join a (emptyMask : Mask h) =
    join b (emptyMask : Mask h)) : a=b := by
  funext i; have p := congrFun eq ⟨i.val,by omega⟩
  simpa [padded_read,i.isLt] using p

private theorem supported_of_pad (xs : List Nat) (a : Mask v)
    (bounded : ∀ x ∈ xs, x<h+v) (eq : namesMask (h+v) xs = join a (emptyMask : Mask h)) :
    Enclosed xs (· < v) := by
  intro x out
  by_cases mem : x ∈ xs
  · have p := congrFun eq ⟨x,bounded x mem⟩
    simp [namesMask,padded_read,out] at p
    unfold boundary at *; omega
  · simp [boundary,List.count_eq_zero_of_not_mem mem]

structure SmallWitness (v : Nat) (names : List Nat) where
  marks : List Mark
  stars : List Star
  outside : List Nat
  hit : List Nat
  names_eq : marks.flatMap Mark.sites = names
  complete : ∀ s ∈ stars, s.rows.length = 30
  forest : ForestOrder (marks.flatMap Mark.edges ++ stars.flatMap Star.edges)
    (marks.flatMap Mark.inside ++ stars.flatMap Star.nodes ++ outside.map Node.exterior)
  distinct : (outside ++ hit).Nodup
  hit_count : hit.length = stars.length
  used : ∀ x ∈ outside, x ∈ marks.flatMap Mark.sites
  away : ∀ x ∈ outside, ¬x<v
  hit_used : ∀ x ∈ hit, x ∈ marks.flatMap Mark.sites
  few : stars.length < 2*marks.length+2

private theorem small_leaks (s : SmallWitness v xs) : ¬Enclosed xs (· < v) := by
  rw [←s.names_eq]
  exact sparse_piece_escapes _ _ _ _ _ s.complete s.forest s.distinct s.hit_count s.used
    s.away s.hit_used s.few

private theorem flat_subset {xs ys : List (List Nat)} (sub : xs.Sublist ys)
    (mem : a ∈ xs.flatten) : a ∈ ys.flatten := by
  obtain ⟨part,hpart,h⟩ := List.mem_flatten.mp mem
  exact List.mem_flatten.mpr ⟨part,sub.subset hpart,h⟩

/-- Each supported selected mask has its own residual decomposition. No
preselected representative or independence of ignored components is assumed. -/
theorem certified_projection (retained center : List (List Nat)) (h v : Nat)
    (base : Mask (h+v)) (sub : center.Sublist retained)
    (roster : ∀ x ∈ retained.flatten, x<h+v) (visible : ∀ x ∈ center.flatten, x<v)
    (decompose : ∀ picked : List (List Nat), picked.Sublist retained →
      Enclosed picked.flatten (· < v) → ∃ central : List (List Nat), ∃ pieces : List (List Nat),
        central.Sublist center ∧ picked.flatten.Perm (central.flatten ++ pieces.flatten) ∧
        pieces.Pairwise Separate ∧ ∀ p ∈ pieces, (∀ x ∈ p, ¬x<v) ∨ Nonempty (SmallWitness v p)) :
    ∀ z, projected (atom (retained.map (namesMask (h+v))) base) (front (h:=h) (v:=v)) z *
        cube (atom (center.map (namesMask v)) (front base)) =
      atom (center.map (namesMask v)) (front base) z *
        cube (atom (retained.map (namesMask (h+v))) base) := by
  apply (projected_fiber_iff _ _ _).mpr
  intro a
  rw [mask_span,mask_span]
  constructor
  · rintro ⟨picked,sel,eq⟩
    have enc := supported_of_pad picked.flatten a (fun x hx => roster x (flat_subset sel hx)) eq
    obtain ⟨central,pieces,take,perm,sep,cert⟩ := decompose picked sel enc
    have enc' : Enclosed (central.flatten ++ pieces.flatten) (· < v) := by
      intro x away; unfold boundary; rw [←perm.count_eq]; exact enc x away
    have localNames (x) (hx : x ∈ central.flatten) := visible x (flat_subset take hx)
    have same := central_projection central.flatten pieces (· < v) localNames enc' sep (by
      intro p hp; rcases cert p hp with away | witness
      · exact Or.inl away
      · exact Or.inr (small_leaks (Classical.choice witness)))
    have masks : namesMask (h+v) picked.flatten = namesMask (h+v) central.flatten := by
      funext i; unfold namesMask
      have par : boundary picked.flatten i.val = boundary central.flatten i.val := by
        unfold boundary; rw [perm.count_eq]; exact same i.val
      rw [par]
    refine ⟨central,take,pad_injective (h:=h) ?_⟩
    rw [←local_mask central.flatten localNames,←masks,eq]
  · rintro ⟨central,take,eq⟩
    refine ⟨central,take.trans sub,?_⟩
    rw [local_mask central.flatten (fun x hx => visible x (flat_subset take hx)),eq]

#print axioms mask_span
#print axioms certified_projection
end DistantStar
