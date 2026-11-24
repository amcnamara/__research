import PhysicalPnp.ClauseCubicGaugeFace
import PhysicalPnp.ClauseWalsh

/-! Each two-coordinate face of a cubic Walsh energy is affine in the signs of
the other coordinates. Coefficients of repeated copies of a support are
added before taking absolute values. -/

namespace PhysicalPnp.ClauseCubicGauge

open CubicEncoding (sign)
open ClauseWalsh (Terms coeff evaluate character)
open private by_support from PhysicalPnp.ClauseWalsh
open private coeff_absent from PhysicalPnp.ClauseEnergyPolynomial

abbrev Support (n : ℕ) := Finset (Fin n)

def Cubic (ts : Terms n) := ∀ t∈ts,t.1.card≤3

def other (i j : Fin n) := Finset.univ.filter (fun k=> k≠i ∧ k≠j)

def pair (ts : Terms n) (i j : Fin n) : ℤ := coeff ts {i,j}

def triple (ts : Terms n) (i j k : Fin n) : ℤ := coeff ts (insert k {i,j})

def radius (ts : Terms n) (i j : Fin n) : ℤ :=
  ∑ k ∈ other i j, |triple ts i j k|

def affineFace (ts : Terms n) (i j : Fin n) (x : Bits n) : ℤ :=
  pair ts i j + ∑ k ∈ other i j, triple ts i j k * sign (x k)

@[simp] theorem mem_other (i j k : Fin n) : k∈other i j ↔ k≠i ∧ k≠j := by simp [other]

private theorem character_congr (s : Support n) (x y : Bits n) (h : ∀ k∈s,x k=y k) :
    character s x=character s y := by
  simp only [ClauseWalsh.character_product]
  exact Finset.prod_congr rfl (fun k hk=>congrArg sign (h k hk))

private theorem absent_face (s : Support n) (i j : Fin n) (x : Bits n) (missing : i∉s ∨ j∉s) :
    curvature (character s) i j x=0 := by
  rcases missing with hi|hj
  · have eq (a b : Bool) : character s (pin x i j a b)=character s (Function.update x j b) := by
      apply character_congr
      intro k hk
      have ki : k≠i := fun h=>hi (h ▸ hk)
      by_cases kj : k=j
      · subst k; simp [pin]
      · simp [pin,Function.update_of_ne kj,Function.update_of_ne ki]
    simp only [curvature,eq]
    ring
  · have eq (a b : Bool) : character s (pin x i j a b)=character s (Function.update x i a) := by
      apply character_congr
      intro k hk
      have kj : k≠j := fun h=>hj (h ▸ hk)
      exact Function.update_of_ne kj ..
    simp only [curvature,eq]
    ring

private theorem pair_character (i j : Fin n) (ne : i≠j) (y : Bits n) :
    character {i,j} y=sign (y i)*sign (y j) := by
  simp [ClauseWalsh.character_product,Finset.prod_insert,ne]

private theorem pair_face (i j : Fin n) (ne : i≠j) (x : Bits n) :
    curvature (character {i,j}) i j x=4 := by
  simp [curvature,pair_character i j ne,pin,Function.update_of_ne ne,sign]

private theorem triple_face (i j k : Fin n) (ne : i≠j) (fresh : k∈other i j) (x : Bits n) :
    curvature (character (insert k {i,j})) i j x=4*sign (x k) := by
  obtain ⟨ki,kj⟩ := (mem_other i j k).mp fresh
  have tripleChar (y : Bits n) :
      character (insert k {i,j}) y=sign (y k)*(sign (y i)*sign (y j)) := by
    simp [ClauseWalsh.character_product,Finset.prod_insert,ki,kj,ne]
  simp [curvature,tripleChar,pin,Function.update_of_ne ki,Function.update_of_ne kj,
    Function.update_of_ne ne,sign]
  split <;> decide

private def family (i j : Fin n) : Finset (Support n) :=
  insert {i,j} ((other i j).image (fun k=>insert k {i,j}))

private theorem covered (s : Support n) (small : s.card≤3) (i j : Fin n) (ne : i≠j)
    (hi : i∈s) (hj : j∈s) : s∈family i j := by
  have sub : ({i,j} : Support n)⊆s := by
    intro k hk
    obtain rfl|rfl := (show k=i ∨ k=j by simpa using hk)
    · exact hi
    · exact hj
  have count := Finset.card_sdiff_add_card_eq_card sub
  have two : ({i,j} : Support n).card=2 := by simp [ne]
  rw [two] at count
  have join := Finset.sdiff_union_of_subset sub
  by_cases empty : s \ {i,j} = ∅
  · have eq : s={i,j} := by simpa only [empty,Finset.empty_union] using join.symm
    simp [family,eq]
  · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
    obtain ⟨k,hk⟩ := Finset.card_eq_one.mp (show (s \ {i,j}).card=1 by omega)
    have mem : k∈s \ {i,j} := by simp [hk]
    have outside := (Finset.mem_sdiff.mp mem).2
    have eq : insert k {i,j}=s := by
      rw [hk] at join
      exact (show insert k ({i,j} : Support n)={k}∪{i,j} by ext t; simp [or_assoc,or_left_comm]).trans join
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨k,(mem_other i j k).mpr (by simpa using outside),eq⟩

private theorem pair_missing (i j : Fin n) :
    {i,j}∉(other i j).image (fun k=>insert k ({i,j} : Support n)) := by
  rintro mem
  obtain ⟨k,other_k,h⟩ := Finset.mem_image.mp mem
  have present : k∈({i,j} : Support n) := h ▸ Finset.mem_insert_self k _
  simp [(mem_other i j k).mp other_k |>.1,(mem_other i j k).mp other_k |>.2] at present

private theorem triple_inj (i j : Fin n) : Set.InjOn (fun k=>insert k ({i,j} : Support n)) (other i j) := by
  intro k hk l _ eq
  change insert k ({i,j} : Support n)=insert l {i,j} at eq
  have present : k∈insert l ({i,j} : Support n) := by rw [←eq]; exact Finset.mem_insert_self k _
  simpa [(mem_other i j k).mp hk |>.1,(mem_other i j k).mp hk |>.2] using present

/-- Four evaluations on each two-dimensional face equal four times an explicit
affine function of the unpinned signs. -/
theorem curvature_eq (ts : Terms n) (small : Cubic ts) (i j : Fin n) (ne : i≠j) (x : Bits n) :
    curvature (fun y=>evaluate y ts) i j x=4*affineFace ts i j x := by
  let f (s : Support n) := coeff ts s*curvature (character s) i j x
  have expand : curvature (fun y=>evaluate y ts) i j x=∑ s : Support n,f s := by
    simp only [curvature,by_support,f,mul_add,mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [expand,← Finset.sum_subset (Finset.subset_univ (family i j)) (f:=f) (by
    intro s _ outside
    by_cases large : 3<s.card
    · have zero : coeff ts s=0 := by
        apply coeff_absent
        rintro mem
        obtain ⟨t,ht,hts⟩ := List.mem_map.mp mem
        exact (Nat.not_lt_of_ge (small t ht)) (hts ▸ large)
      simp [f,zero]
    · have missing : i∉s ∨ j∉s := by
        by_contra! both
        exact outside (covered s (by omega) i j ne both.1 both.2)
      simp [f,absent_face s i j x missing])]
  rw [family,Finset.sum_insert (pair_missing i j),Finset.sum_image (triple_inj i j)]
  simp only [f,pair_face i j ne,affineFace,pair,triple,mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro k hk
    rw [triple_face i j k ne hk]
    ring

end PhysicalPnp.ClauseCubicGauge
