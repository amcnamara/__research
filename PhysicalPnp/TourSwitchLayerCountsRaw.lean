import PhysicalPnp.TourSwitchLayerCounts
import PhysicalPnp.TourSwitchPresentation
import PhysicalPnp.TourSwitchParseBounds
import PhysicalPnp.TourSwitchParseCovers

/-! The number of large switch factors is intrinsic to a raw three-lane
instance. Any representing pair of complementary matchings, under any
vertex relabeling, gives one large factor per layer and no transpositions. -/
namespace PhysicalPnp.TourSwitchLayerCounts

open TourSwitchThree TourSwitchPresentation
open TourSwitchParse (Board Directory Represents)

variable {A : TourSwitchParse.Matrix n} {e : Fin n ≃ Vertex m} {f : Fin (m+1) → Local}

theorem raw_count (present : Presents A e f) : Nat.card {p // TourSwitchParse.Cover A p}=2^(m+1) :=
  (Nat.card_congr (e.permCongr.subtypeEquiv (fun p => (conjugate_cover present p).symm))).trans (cover_count f)

theorem no_two_step {B : Board n} (raw : Represents B A) (present : Presents A e f) (u : Fin n) :
    B.switch (B.switch u)≠u := by
  intro two
  have inject := (recover_addresses raw e f present u).1.1
  have same : ((0 : Fin (m+1)),(2 : Lane))=((0 : Fin (m+1)),(0 : Lane)) := by
    apply inject
    change (B.base^0) ((B.switch^2) u)=(B.base^0) ((B.switch^0) u)
    simpa [pow_two,Equiv.Perm.mul_apply] using two
  exact (by decide : (2 : Lane)≠0) (congrArg Prod.snd same)

theorem no_small {B : Board n} (D : Directory B) (raw : Represents B A) (present : Presents A e f) :
    D.small=[] := by
  have empty : D.shortSites=[] := List.filter_eq_nil_iff.mpr (fun r _ h =>
    no_two_step raw present r (of_decide_eq_true h))
  simp [Directory.small,empty]

/-- With no short factors every cover belongs to the list of subproducts of
the large factors. The list may repeat a permutation; the bound still holds. -/
theorem cover_upper {B : Board n} (D : Directory B) (raw : Represents B A) (empty : D.small=[]) :
    Nat.card {p // TourSwitchParse.Cover A p}≤2^D.large.length := by
  classical
  let ls := D.large.sublists.map (fun s => B.base*s.prod)
  have inc : (Finset.univ.filter (TourSwitchParse.Cover A)) ⊆ ls.toFinset := by
    intro p hp
    obtain ⟨big,little,hb,hl,eq⟩ := (D.cover_iff_subproducts raw p).mp (Finset.mem_filter.mp hp).2
    rw [empty,List.sublist_nil] at hl
    subst little
    have member := (List.mem_sublists).mpr hb
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨big,member,by simpa using eq.symm⟩)
  have cap := (Finset.card_le_card inc).trans (List.toFinset_card_le ls)
  simpa [ls,List.length_sublists,Nat.card_eq_fintype_card,Fintype.card_subtype] using cap

theorem directory_counts {B : Board n} (D : Directory B) (raw : Represents B A) (present : Presents A e f) :
    D.large.length=m+1 ∧ D.small=[] := by
  have none := no_small D raw present
  have many := cover_upper D raw none
  rw [raw_count present] at many
  have lo : m+1≤D.large.length := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp many
  have hi := D.width_bound
  have dim : n=(m+1)*3 := by simpa [Vertex,Lane] using Fintype.card_congr e
  rw [none] at hi
  exact ⟨by simp at hi; omega,none⟩

end PhysicalPnp.TourSwitchLayerCounts
