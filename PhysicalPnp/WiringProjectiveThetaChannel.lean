import PhysicalPnp.WiringProjectiveTheta

/-! A single use of the classical station channel reports one of the three
stations incident to the selected site. Disjoint output supports characterize
exact decoding. This is the confusability-graph model of L. Lovász, *On the
Shannon Capacity of a Graph* (1979), https://doi.org/10.1109/TIT.1979.1055985. -/

namespace PhysicalPnp.WiringProjective.Theta

open SharingCircle (Order)
open WiringSoftGround

/-- The direct, incoming rail, and incoming copy stations for a site. -/
def station (e p : Order n) (u : Fin n) (port : Fin 3) : Fin n :=
  ![u,e.symm u,p.symm u] port

def reads (e p : Order n) (i u : Fin n) := u=i ∨ u=e i ∨ u=p i

private theorem can_report (e p : Order n) (u i : Fin n) :
    (∃ a, station e p u a=i) ↔ reads e p i u := by
  constructor
  · rintro ⟨a,h⟩
    fin_cases a
    · exact Or.inl h
    · exact Or.inr (Or.inl ((e.symm_apply_eq).mp h))
    · exact Or.inr (Or.inr ((p.symm_apply_eq).mp h))
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,e.symm_apply_apply _⟩
    · exact ⟨2,p.symm_apply_apply _⟩

theorem cooccur_iff (e p : Order n) (proper : Packing.Proper e p) {u v : Fin n} (ne : u≠v) :
    (∃ i, reads e p i u ∧ reads e p i v) ↔ (graph e p).Adj u v := by
  constructor
  · rintro ⟨i,hu,hv⟩
    have ab : (graph e p).Adj i (e i) := same_row_edge e p proper (i,0)
    have ac : (graph e p).Adj i (p i) := same_row_edge e p proper (i,1)
    have bc : (graph e p).Adj (e i) (p i) := same_row_edge e p proper (i,2)
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (ne rfl).elim | exact ab | exact ac | exact bc |
        exact ab.symm | exact ac.symm | exact bc.symm
  · rintro ⟨_,⟨i,k⟩,hit⟩
    have ports : reads e p i (Packing.endpoints e p (i,k)).1 ∧
        reads e p i (Packing.endpoints e p (i,k)).2 := by
      fin_cases k <;> simp [Packing.endpoints,reads]
    rcases hit with h|h
    · exact ⟨i,by simpa only [h] using ports⟩
    · exact ⟨i,by simpa only [h] using ports.symm⟩

/-- Two distinct inputs have a possible common output exactly on a conflict edge. -/
theorem common_output_iff (e p : Order n) (proper : Packing.Proper e p) {u v : Fin n}
    (ne : u≠v) : (∃ a b,station e p u a=station e p v b) ↔ (graph e p).Adj u v := by
  rw [←cooccur_iff e p proper ne]
  constructor
  · rintro ⟨a,b,eq⟩
    exact ⟨_,(can_report e p _ _).mp ⟨a,eq⟩,(can_report e p _ _).mp ⟨b,rfl⟩⟩
  · rintro ⟨i,hu,hv⟩
    obtain ⟨a,ha⟩ := (can_report e p _ _).mpr hu
    obtain ⟨b,hb⟩ := (can_report e p _ _).mpr hv
    exact ⟨a,b,ha.trans hb.symm⟩

/-- A codebook permits zero-error recovery of one use of this channel when
every two distinct inputs have disjoint sets of receiver observations. -/
def ZeroError (e p : Order n) (S : Finset (Fin n)) : Prop :=
  ∀ u∈S, ∀ v∈S, u≠v → ∀ a b, station e p u a≠station e p v b

theorem zeroError_iff (e p : Order n) (proper : Packing.Proper e p) (S : Finset (Fin n)) :
    ZeroError e p S ↔ Packing.Free e p S := by
  rw [←independent_iff e p proper S]
  constructor
  · intro decode u hu v hv ne edge
    obtain ⟨a,b,eq⟩ := (common_output_iff e p proper ne).mpr edge
    exact decode u hu v hv ne a b eq
  · intro independent u hu v hv ne a b eq
    exact independent hu hv ne ((common_output_iff e p proper ne).mp ⟨a,b,eq⟩)

theorem largest_codebook (e p : Order n) (proper : Packing.Proper e p) :
    IsGreatest {k : ℕ | ∃ S,ZeroError e p S ∧ S.card=k} (graph e p).indepNum := by
  rw [indepNum_eq_alpha e p proper]
  constructor
  · obtain ⟨S,free,size⟩ := Packing.max_pack e p
    exact ⟨S,(zeroError_iff e p proper S).mpr free,size⟩
  · rintro _ ⟨S,code,rfl⟩
    exact Packing.pack_le e p S ((zeroError_iff e p proper S).mp code)

end PhysicalPnp.WiringProjective.Theta
