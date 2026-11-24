import PhysicalPnp.ClauseSyndromeIndependent
import PhysicalPnp.ClauseSyndromeFiberWork

/-! Shorten any legal syndrome witness without changing its target. A retained
rail is needed modulo all later rails, even before the other dependent choices
are switched off. Separately, test whether one supplied rail per cell spans
every public column. -/
namespace PhysicalPnp.ClauseSyndrome.Transversal

open scoped symmDiff
open Independent (Free)

theorem span_le {xs ys : List (Signal r)} (h : ∀c∈xs,c∈span ys) : span xs ⊆ span ys := by
  induction xs with
  | nil => simpa only [span,Finset.singleton_subset_iff] using zero_span ys
  | cons a xs ih =>
    intro t ht
    have tail := ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))
    rcases (mem_span_cons ..).mp ht with small|changed
    · exact tail small
    · simpa using span_add ys a (a ∆ t) (h a List.mem_cons_self) (tail changed)

theorem span_of_sublist {xs ys : List (Signal r)} (h : xs.Sublist ys) : span xs ⊆ span ys :=
  span_le (fun c hc=>generator ys c (h.subset hc))

def retained : List α → List Bool → List α
  | x::xs,true::bs => x::retained xs bs
  | _::xs,false::bs => retained xs bs
  | _,_ => []

theorem retained_sublist (xs : List α) (bs : List Bool) : (retained xs bs).Sublist xs := by
  induction xs generalizing bs with
  | nil => simp [retained]
  | cons a xs ih =>
    cases bs with
    | nil => simp [retained]
    | cons b bs => cases b
                   · exact (ih bs).cons a
                   · exact (ih bs).cons₂ a

theorem retained_map (f : α→β) (xs : List α) (bs : List Bool) :
    retained (xs.map f) bs=(retained xs bs).map f := by
  induction xs generalizing bs with
  | nil => simp [retained]
  | cons a xs ih => cases bs with
    | nil => rfl
    | cons b bs => cases b <;> simp [retained,ih]

/-- The existing polynomial Boolean decoder chooses a linearly independent
sublist of columns for every feasible target, even if its input is dependent. -/
theorem chosen_free (xs : List (Signal r)) (t : Signal r) (bs : List Bool)
    (hit : (Rails.chooseBits xs t).value=some bs) : Free (retained xs bs) := by
  induction xs generalizing t bs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    cases live : gauss xs t with
    | true =>
      simp only [live,Bool.not_true,Bool.false_eq_true,if_false,retained] at found ⊢
      exact ih t tail found
    | false =>
      simp only [live,Bool.not_false,if_true,retained] at found ⊢
      have reached := (Rails.possible xs (a ∆ t)).mp (Option.isSome_iff_exists.mpr ⟨tail,found⟩)
      refine ⟨fun h=>?_,ih _ _ found⟩
      have ha := span_of_sublist (retained_sublist xs tail) h
      have original : t∈span xs := by simpa using span_add xs a (a ∆ t) ha reached
      exact Bool.noConfusion (live.symm.trans ((gauss_iff xs t).mpr original))

abbrev Step (r : ℕ) := Cell r × Choice

def rail (p : Step r) := p.1.read p.2

def keptChoices (ps : List (Step r)) (bs : List Bool) :=
  ps.zipWith (fun p b=>if b then p.2 else Choice.off) bs

def active : List (Cell r) → List Choice → List (Signal r)
  | c::cs,.left::ks => c.left :: active cs ks
  | c::cs,.right::ks => c.right :: active cs ks
  | _::cs,.off::ks => active cs ks
  | _,_ => []

private theorem active_sublist (ps : List (Step r)) (bs : List Bool) :
    (active (ps.map Prod.fst) (keptChoices ps bs)).Sublist (retained (ps.map rail) bs) := by
  induction ps generalizing bs with
  | nil => simp [active,retained]
  | cons p ps ih =>
    cases bs with
    | nil => simp [keptChoices,active,retained]
    | cons b bs =>
      obtain ⟨c,k⟩:=p
      cases b
      · exact ih bs
      · cases k
        · exact (ih bs).cons _
        · exact (ih bs).cons₂ _
        · exact (ih bs).cons₂ _

private theorem free_sublist {xs ys : List (Signal r)} (h : xs.Sublist ys) (free : Free ys) : Free xs := by
  induction h with
  | slnil => trivial
  | cons _ _ ih => exact ih free.2
  | cons₂ _ sub ih => exact ⟨fun h=>free.1 (span_of_sublist sub h),ih free.2⟩

private theorem kept_reading (ps : List (Step r)) (bs : List Bool) (t : Signal r)
    (h : Rails.bitReading (ps.map rail) bs=some t) :
    reading (ps.map Prod.fst) (keptChoices ps bs)=some t := by
  induction ps generalizing bs t with
  | nil =>
    cases bs with
    | nil => exact h
    | cons b bs => simp [Rails.bitReading] at h
  | cons p ps ih =>
    cases bs with
    | nil => simp [Rails.bitReading] at h
    | cons b bs =>
      obtain ⟨s,hs,rfl⟩:=Option.map_eq_some_iff.mp h
      have q := ih bs s hs
      obtain ⟨c,k⟩:=p
      cases b <;> simp [keptChoices,reading,rail,Cell.read] at q ⊢ <;> simp [q]

/-- A source setting is specified by one choice on every cell. The compiler
only replaces a supplied action by off. Its Gaussian writer accounts for one
membership test per cell. -/
def shorten (ps : List (Step r)) (t : Signal r) : Counted (Option (List Choice)) :=
  let bits := Rails.chooseBits (ps.map rail) t
  ⟨bits.value.map (keptChoices ps),bits.calls⟩

theorem shorten_calls (ps : List (Step r)) (t : Signal r) : (shorten ps t).calls=ps.length := by
  simp [shorten,Rails.calls]

theorem shorten_sound (ps : List (Step r)) (t : Signal r) (ks : List Choice)
    (hit : (shorten ps t).value=some ks) :
    reading (ps.map Prod.fst) ks=some t ∧ Free (active (ps.map Prod.fst) ks) := by
  obtain ⟨bs,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨kept_reading _ _ _ (Rails.bits_sound _ _ _ found),
    free_sublist (active_sublist ps bs) (chosen_free _ _ _ found)⟩

private theorem matched_span (ps : List (Step r)) (t : Signal r)
    (h : reading (ps.map Prod.fst) (ps.map Prod.snd)=some t) : t∈span (ps.map rail) := by
  induction ps generalizing t with
  | nil => simpa [reading,span,eq_comm] using h
  | cons p ps ih =>
    obtain ⟨s,ok,rfl⟩:=Option.map_eq_some_iff.mp h
    exact (mem_span_cons ..).mpr (Or.inr (by simpa [rail] using ih s ok))

theorem shorten_exists (ps : List (Step r)) (t : Signal r)
    (h : reading (ps.map Prod.fst) (ps.map Prod.snd)=some t) : (shorten ps t).value.isSome=true := by
  simpa [shorten,Rails.possible] using matched_span ps t h

private theorem same_length (cs : List (Cell r)) (ks : List Choice) (t : Signal r)
    (hit : reading cs ks=some t) : cs.length=ks.length := by
  induction cs generalizing ks t with
  | nil => cases ks <;> simp_all [reading]
  | cons c cs ih =>
    cases ks with
    | nil => simp [reading] at hit
    | cons k ks =>
      obtain ⟨u,got,_⟩ := Option.map_eq_some_iff.mp hit
      exact congrArg Nat.succ (ih ks u got)

/-- Each reachable target has a legal witness supported on independent
nonzero columns from distinct cells. -/
theorem independent_witness (cs : List (Cell r)) (t : Signal r) :
    t∈outputs cs ↔ ∃ks, reading cs ks=some t ∧ Free (active cs ks) := by
  constructor
  · intro live
    obtain ⟨ks,hit⟩ := (reachable cs t).mp live
    have len := same_length cs ks t hit
    have fst : (cs.zip ks).map Prod.fst=cs := List.map_fst_zip len.le
    have snd : (cs.zip ks).map Prod.snd=ks := List.map_snd_zip len.ge
    obtain ⟨out,known⟩ := Option.isSome_iff_exists.mp
      (shorten_exists (cs.zip ks) t (by rwa [fst,snd]))
    exact ⟨out,by simpa only [fst] using shorten_sound (cs.zip ks) t out known⟩
  · rintro ⟨ks,hit,_⟩
    exact (reachable cs t).mpr ⟨ks,hit⟩

/-- Universal certification refers to a single fixed choice of side per cell.
It suffices to test the original columns individually. -/
def covers (ps : List (Cell r × Bool)) : Bool :=
  let fixed := ps.map Rails.column
  (columns (ps.map Prod.fst)).all (gauss fixed)

theorem covers_iff (ps : List (Cell r × Bool)) : covers ps=true ↔
    span (columns (ps.map Prod.fst)) ⊆ span (ps.map Rails.column) := by
  simp only [covers,List.all_eq_true,gauss_iff]
  exact ⟨span_le,fun h c hc=>h (generator _ c hc)⟩

theorem universal (ps : List (Cell r × Bool)) (ok : covers ps=true) (t : Signal r) :
    (Rails.write ps t).isSome=true ↔ t∈outputs (ps.map Prod.fst) := by
  constructor
  · intro hit
    obtain ⟨ks,h⟩:=Option.isSome_iff_exists.mp hit
    exact (reachable ..).mpr ⟨ks,Rails.write_sound _ _ _ h⟩
  · intro h
    exact (Rails.write_iff ..).mpr ((covers_iff _).mp ok (outputs_span _ h))

end PhysicalPnp.ClauseSyndrome.Transversal
