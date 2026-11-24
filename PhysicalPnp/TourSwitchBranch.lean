import PhysicalPnp.TourSwitchBranchTables

/-! Branch only on the large factors. At each leaf the two-source
switches are decided by the polynomial cycle merger. Each taken factor
is composed into a single dense table before continuing. -/
namespace PhysicalPnp.TourSwitchBranch
open TourSwitchMerge

private def mark (b : Bool) (w : Witness n) : Witness n := {w with flags:=b::w.flags}

def search (v : Table n) (small : List (Pair n)) : List (Table n)→Meter (Option (Witness n))
  | []=>leaf v small
  | q::qs=>
    let skip:=search v small qs
    match skip.value with
    | some w=>⟨some (mark false w),skip.work+3⟩
    | none=>
      let take:=search (compose v q) small qs
      ⟨take.value.map (mark true),skip.work+take.work+3*n+7⟩

private theorem mark_skip (q : Permutation n) {p : Permutation n} {qs small w} (h : Valid p qs small w) :
    Valid p (q::qs) small (mark false w) := by
  exact ⟨congrArg Nat.succ h.arity,h.available,
    by simpa [mark,candidate,select] using h.stored,by simpa [mark,candidate,select] using h.tour⟩

private theorem mark_take (p q : Permutation n) {qs small w} (h : Valid (p*q) qs small w) :
    Valid p (q::qs) small (mark true w) := by
  exact ⟨congrArg Nat.succ h.arity,h.available,by simpa [mark,candidate,select,mul_assoc] using h.stored,
    by simpa [mark,candidate,select,mul_assoc] using h.tour⟩

theorem search_sound (p : Permutation n) (v : Table n) (h : Stores v p)
    (large : List (Permutation n)) (small : List (Pair n)) (w : Witness n)
    (hit : (search v small (large.map initial)).value=some w) : Valid p large small w := by
  induction large generalizing p v w with
  | nil=>exact leaf_sound v p h small w hit
  | cons q qs ih=>
    cases off : (search v small (qs.map initial)).value with
    | some a=>
      have eq : mark false a=w := by simpa [search,off] using hit
      exact eq ▸ mark_skip q (ih p v h a off)
    | none=>
      cases on_ : (search (compose v (initial q)) small (qs.map initial)).value with
      | none=>simp [search,off,on_] at hit
      | some a=>
        have eq : mark true a=w := by simpa [search,off,on_] using hit
        exact eq ▸ mark_take p q (ih _ _ (compose_stores h (initial_stores q)) a on_)

def Possible (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n)) : Prop :=
  ∃(big : List (Permutation n)) (little : List (Pair n)),big.Sublist large ∧ little.Sublist small ∧
    ((p*big.prod)*(little.map transposition).prod).IsCycleOn Set.univ

private theorem possible_cases (p q : Permutation n) (qs : List (Permutation n)) (small : List (Pair n)) :
    Possible p (q::qs) small → Possible p qs small ∨ Possible (p*q) qs small := by
  rintro ⟨big,little,sb,sl,cycle⟩
  rcases List.sublist_cons_iff.1 sb with sub|⟨r,rfl,sub⟩
  · exact Or.inl ⟨big,little,sub,sl,cycle⟩
  · exact Or.inr ⟨r,little,sub,sl,by simpa [mul_assoc] using cycle⟩

theorem search_complete (p : Permutation n) (v : Table n) (h : Stores v p)
    (large : List (Permutation n)) (small : List (Pair n)) (yes : Possible p large small) :
    (search v small (large.map initial)).value.isSome=true := by
  induction large generalizing p v with
  | nil=>
    obtain ⟨big,little,sb,sl,cycle⟩:=yes
    rw [List.sublist_nil.mp sb] at cycle
    exact leaf_complete v p h small little sl (by simpa using cycle)
  | cons q qs ih=>
    cases off : (search v small (qs.map initial)).value with
    | some a=>simp [search,off]
    | none=>
      rcases possible_cases p q qs small yes with yes|yes
      · have found:=ih p v h yes
        simp [off] at found
      · have found:=ih _ _ (compose_stores h (initial_stores q)) yes
        simpa [search,off] using found

/-- The input permutations are each read once per vertex into separate
dense tables. All subsequent factor accesses use these stored vectors. -/
def report (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n)) : Meter (Option (Witness n)) :=
  let run:=search (initial p) small (large.map initial)
  ⟨run.value,run.work+(2*n+2)*(large.length+1)+3⟩

def solve (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n)) :=
  (report p large small).value

theorem sound (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n)) (w : Witness n)
    (hit : solve p large small=some w) : Valid p large small w :=
  search_sound p _ (initial_stores p) large small w hit

theorem complete (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n)) :
    (solve p large small).isSome=true ↔ ∃(big : List (Permutation n)) (little : List (Pair n)),
      big.Sublist large ∧ little.Sublist small ∧
      ((p*big.prod)*(little.map transposition).prod).IsCycleOn Set.univ := by
  constructor
  · intro hit
    obtain ⟨w,returned⟩:=Option.isSome_iff_exists.mp hit
    have h:=sound p large small w returned
    exact ⟨_,_,select_sublist w.flags large,h.available,h.tour⟩
  · exact search_complete p _ (initial_stores p) large small

end PhysicalPnp.TourSwitchBranch
