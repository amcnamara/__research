import PhysicalPnp.WiringSoftGround
import Mathlib.Data.Finset.Lattice.Fold

/-! Boolean restriction of the unit-strength squared-residual Hamiltonian.
Each row contributes three unordered pairs of port occurrences. Distinct
rows or port pairs can induce identical couplings, and a repeated site can
induce a loop. All occurrences keep their multiplicity. -/
namespace PhysicalPnp.WiringSoftGround.Packing

open SharingCircle (Order word)

abbrev Pair (n : ℕ) := Fin n × Fin 3

def endpoints (e p : Order n) (t : Pair n) : Fin n × Fin n :=
  ![(t.1,e t.1),(t.1,p t.1),(e t.1,p t.1)] t.2

def active (e p : Order n) (S : Finset (Fin n)) : Finset (Pair n) :=
  Finset.univ.filter (fun t => (endpoints e p t).1∈S ∧ (endpoints e p t).2∈S)

@[simp] theorem mem_active (e p : Order n) (S : Finset (Fin n)) (t : Pair n) :
    t∈active e p S ↔ (endpoints e p t).1∈S ∧ (endpoints e p t).2∈S := by simp [active]

def collisions (e p : Order n) (S : Finset (Fin n)) := (active e p S).card
def Free (e p : Order n) (S : Finset (Fin n)) : Prop := active e p S=∅
instance (e p : Order n) (S : Finset (Fin n)) : Decidable (Free e p S) :=
  inferInstanceAs (Decidable (active e p S=∅))

def selected (S : Finset (Fin n)) (i : Fin n) : Bool := decide (i∈S)
def support (a : Fin n → Bool) := Finset.univ.filter (fun i => a i=true)

@[simp] theorem selected_support (a : Fin n → Bool) : selected (support a)=a := by
  funext i
  cases h:a i <;> simp [selected,support,h]

private theorem value (S : Finset (Fin n)) (i : Fin n) :
    bits (selected S) i = if i∈S then 1 else 0 := by by_cases h:i∈S <;> simp [bits,selected,h]

private theorem mass (S : Finset (Fin n)) : (∑i, bits (selected S) i)=(S.card:ℤ) := by
  simp [value]

private theorem bits_sq (a : Fin n → Bool) (i : Fin n) : (bits a i)^2=bits a i := by
  cases h:a i <;> simp [bits,h]

private def pairsAt (e p : Order n) (a : Fin n → Bool) (i : Fin n) : ℤ :=
  bits a i*bits a (e i)+bits a i*bits a (p i)+bits a (e i)*bits a (p i)

private theorem collision_sum (e p : Order n) (S : Finset (Fin n)) :
    (collisions e p S : ℤ) = ∑ i,pairsAt e p (selected S) i := by
  simp only [collisions,active,Finset.card_filter,Nat.cast_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_three]
  change ((if i∈S ∧ e i∈S then 1 else 0 : ℕ):ℤ)+
    ((if i∈S ∧ p i∈S then 1 else 0 : ℕ):ℤ)+
    ((if e i∈S ∧ p i∈S then 1 else 0 : ℕ):ℤ) = _
  by_cases hi:i∈S <;> by_cases he:e i∈S <;> by_cases hp:p i∈S <;> simp [pairsAt,value,hi,he,hp]

private theorem row_square (e p : Order n) (a : Fin n → Bool) (i : Fin n) :
    (row e p (bits a) i)^2 =
      1-bits a i-bits a (e i)-bits a (p i)+2*pairsAt e p a i := by
  unfold row pairsAt
  linear_combination bits_sq a i + bits_sq a (e i) + bits_sq a (p i)

/-- The same energy as the integer and real experiments, restricted to
binary settings. Its quadratic interaction count includes port multiplicity. -/
theorem energy_set (e p : Order n) (S : Finset (Fin n)) :
    energy e p (bits (selected S))=(n:ℤ)-2*(S.card:ℤ)+2*(collisions e p S:ℤ) := by
  simp only [energy,WiringIntegerGround.energy,penalty,bits_sq,row_square,
    Finset.sum_add_distrib,Finset.sum_sub_distrib,Equiv.sum_comp,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_one,←Finset.mul_sum,mass,collision_sum]
  ring

theorem energy_bits (e p : Order n) (a : Fin n → Bool) :
    energy e p (bits a)=(n:ℤ)-2*((support a).card:ℤ)+2*(collisions e p (support a):ℤ) := by
  simpa only [selected_support] using energy_set e p (support a)

/-- The six incident port-pair occurrences, listed from the direct slot,
the incoming rail slot, and the incoming copy slot. A loop can appear twice. -/
def around (e p : Order n) (i : Fin n) : List (Pair n) :=
  [(i,0),(i,1),(e.symm i,0),(e.symm i,2),(p.symm i,1),(p.symm i,2)]

def incident (e p : Order n) (i : Fin n) : Finset (Pair n) :=
  Finset.univ.filter (fun t => (endpoints e p t).1=i ∨ (endpoints e p t).2=i)

theorem incident_eq (e p : Order n) (i : Fin n) :
    incident e p i=(around e p i).toFinset := by
  ext ⟨j,k⟩
  fin_cases k <;> simp [incident,endpoints,around,e.apply_eq_iff_eq_symm_apply,
    p.apply_eq_iff_eq_symm_apply,Prod.ext_iff,or_comm,or_left_comm,or_assoc]

theorem incident_bound (e p : Order n) (i : Fin n) : (incident e p i).card ≤ 6 := by
  rw [incident_eq]
  exact (around e p i).toFinset_card_le

/-- Distinct port-pair occurrences inducing one specified unordered coupling. -/
def bonds (e p : Order n) (u v : Fin n) : Finset (Pair n) :=
  Finset.univ.filter (fun t => endpoints e p t=(u,v) ∨ endpoints e p t=(v,u))

def Proper (e p : Order n) := ∀ i, i≠e i ∧ i≠p i ∧ e i≠p i

private theorem one_bond (e p : Order n) (proper : Proper e p) (u v i : Fin n) (s t : Fin 3)
    (a : (i,s)∈bonds e p u v) (b : (i,t)∈bonds e p u v) : s=t := by
  obtain ⟨h1,h2,h3⟩ := proper i
  simp only [bonds,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq] at a b
  fin_cases s <;> fin_cases t <;> first | rfl |
    (simp [endpoints,Prod.ext_iff] at a b
     rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all [Ne.symm])

/-- In three distinct ports, the pair appears at most once per row. Each
site occurs in at most three different rows, so its pair coefficient is at most six. -/
theorem proper_coupling (e p : Order n) (proper : Proper e p) (u v : Fin n) :
    2*(bonds e p u v).card ≤ 6 := by
  let rows : Finset (Fin n) := [u,e.symm u,p.symm u].toFinset
  have sizes : rows.card≤3 := List.toFinset_card_le [u,e.symm u,p.symm u]
  have injection : Set.InjOn Prod.fst (bonds e p u v : Set (Pair n)) := by
    rintro ⟨i,s⟩ a ⟨j,t⟩ b eq
    change i=j at eq
    subst j
    exact congrArg (Prod.mk i) (one_bond e p proper u v i s t a b)
  have subset : (bonds e p u v).image Prod.fst ⊆ rows := by
    rintro i h
    obtain ⟨⟨j,k⟩,a,rfl⟩:=Finset.mem_image.mp h
    obtain a := (Finset.mem_filter.mp a).2
    fin_cases k <;> simp [endpoints,Prod.ext_iff] at a <;>
      rcases a with ⟨a,b⟩|⟨a,b⟩ <;>
      simp only [rows,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] <;>
      simp_all [e.apply_eq_iff_eq_symm_apply,p.apply_eq_iff_eq_symm_apply]
  have bound := (Finset.card_le_card subset).trans sizes
  rw [Finset.card_image_of_injOn injection] at bound
  omega

theorem coupling_six : 2*(bonds (SharingCircle.rot 3) (SharingCircle.rot 3).symm 0 1).card=6 := by
  decide

/-- Removing an endpoint of one active port-pair removes at least that
occurrence, including when the other endpoint denotes the very same site. -/
theorem erase_decreases (e p : Order n) (S : Finset (Fin n)) (t : Pair n) (hit : t∈active e p S) :
    collisions e p (S.erase (endpoints e p t).1) < collisions e p S := by
  have subset : active e p (S.erase (endpoints e p t).1) ⊆ (active e p S).erase t := by
    intro u h
    obtain ⟨left,right⟩ := (mem_active ..).mp h
    apply Finset.mem_erase.mpr
    refine ⟨?_,(mem_active ..).mpr ⟨Finset.mem_of_mem_erase left,Finset.mem_of_mem_erase right⟩⟩
    rintro rfl
    exact Finset.not_mem_erase _ _ left
  have strict := Finset.card_le_card subset
  rw [Finset.card_erase_of_mem hit] at strict
  have pos := Finset.card_pos.mpr ⟨t,hit⟩
  unfold collisions
  omega

theorem erase_energy_le (e p : Order n) (S : Finset (Fin n)) (t : Pair n) (hit : t∈active e p S) :
    energy e p (bits (selected (S.erase (endpoints e p t).1))) ≤ energy e p (bits (selected S)) := by
  have selectedSite := ((mem_active ..).mp hit).1
  rw [energy_set,energy_set,Finset.card_erase_of_mem selectedSite]
  have drop := erase_decreases e p S t hit
  have pos := Finset.card_pos.mpr ⟨_,selectedSite⟩
  omega

/-- Delete one chosen endpoint of each initially active pair, with shared
deleted endpoints charged only once. -/
def repair (e p : Order n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S \ ((active e p S).image (fun t => (endpoints e p t).1))

theorem repair_subset (e p : Order n) (S : Finset (Fin n)) : repair e p S ⊆ S :=
  Finset.sdiff_subset

theorem repair_free (e p : Order n) (S : Finset (Fin n)) : Free e p (repair e p S) := by
  apply Finset.eq_empty_of_forall_not_mem
  intro t both
  obtain ⟨left,right⟩ := (mem_active ..).mp both
  have old := (mem_active e p S t).mpr ⟨repair_subset e p S left,repair_subset e p S right⟩
  exact (Finset.mem_sdiff.mp left).2 (Finset.mem_image_of_mem _ old)

theorem repair_size (e p : Order n) (S : Finset (Fin n)) :
    S.card ≤ (repair e p S).card + collisions e p S := by
  apply Finset.card_le_card_sdiff_add_card.trans
  exact Nat.add_le_add_left Finset.card_image_le _

def family (e p : Order n) := Finset.univ.filter (fun S : Finset (Fin n) => Free e p S)
def alpha (e p : Order n) : ℕ := (family e p).sup Finset.card

theorem pack_le (e p : Order n) (S : Finset (Fin n)) (h : Free e p S) : S.card≤alpha e p :=
  Finset.le_sup (f:=Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)

theorem max_pack (e p : Order n) :
    ∃ S : Finset (Fin n), Free e p S ∧ S.card=alpha e p := by
  have nonempty : (family e p).Nonempty := ⟨∅,by simp [family,Free,active]⟩
  obtain ⟨S,mem,eq⟩ := Finset.exists_mem_eq_sup (family e p) nonempty Finset.card
  exact ⟨S,(Finset.mem_filter.mp mem).2,eq.symm⟩

/-- Finite Boolean minimum, including the empty station layout. -/
def ground (e p : Order n) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun a : Fin n → Bool => energy e p (bits a))

theorem ground_le (e p : Order n) (a : Fin n → Bool) : ground e p≤energy e p (bits a) :=
  Finset.inf'_le _ (Finset.mem_univ a)

theorem ground_attained (e p : Order n) : ∃ a : Fin n → Bool, energy e p (bits a)=ground e p := by
  obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_inf' (s:=Finset.univ) Finset.univ_nonempty
    (fun a : Fin n → Bool => energy e p (bits a))
  exact ⟨a,h.symm⟩

theorem ground_eq (e p : Order n) : ground e p=(n:ℤ)-2*(alpha e p:ℤ) := by
  apply le_antisymm
  · obtain ⟨S,free,h⟩ := max_pack e p
    have zero : collisions e p S=0 := Finset.card_eq_zero.mpr free
    simpa [energy_set,h,zero] using ground_le e p (selected S)
  · obtain ⟨a,ha⟩ := ground_attained e p
    rw [←ha,energy_bits]
    have h := (repair_size e p (support a)).trans
      (Nat.add_le_add_right (pack_le _ _ _ (repair_free e p (support a))) _)
    omega

theorem packed_ground (e p : Order n) : ∃ S : Finset (Fin n),
    Free e p S ∧ S.card=alpha e p ∧ energy e p (bits (selected S))=ground e p := by
  obtain ⟨S,free,size⟩ := max_pack e p
  have zero : collisions e p S=0 := Finset.card_eq_zero.mpr free
  exact ⟨S,free,size,by simp [energy_set,ground_eq,size,zero]⟩

theorem sat_iff (e p : Order n) :
    3*ground e p=(n:ℤ) ↔ HistoryCNF.BinarySAT (word e p) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := ground_attained e p
    exact (min_iff e p).mp ⟨bits a,by rwa [ha]⟩
  · intro yes
    obtain ⟨a,good⟩ := (SharingCircle.word_iff e p).mp yes
    obtain ⟨b,hb⟩ := ground_attained e p
    have low := lower e p (bits b)
    have high := ground_le e p a
    have exactLevel := attains e p a good
    omega

theorem packing_sat_iff (e p : Order n) :
    3*alpha e p=n ↔ HistoryCNF.BinarySAT (word e p) := by
  rw [←sat_iff,ground_eq]
  omega

end PhysicalPnp.WiringSoftGround.Packing
