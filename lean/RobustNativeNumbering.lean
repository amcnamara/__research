import RobustNativePositivePartition

/-! Positive integer source, anchor and private names of both complete printers. -/
namespace RobustLift.Positive.Native
open RobustLift

private def three (P : α → Prop) (s : Triple α) := P s.1 ∧ P s.2.1 ∧ P s.2.2

private theorem clean_bounded (q B : Nat) (num : Nat → Nat) (inside : ∀ i, i<3*q → num i<B)
    (g : Group) (hg : g ∈ cleanGroups q num) : three (·<B) g.fibers := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨a,ha,more⟩ := List.mem_flatMap.mp hs
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp more
  have la := List.mem_range.mp ha
  have lb := List.mem_range.mp (List.mem_filter.mp hb).1
  have lm := Nat.mod_lt (2*b+q-a) (by omega : 0<q)
  exact ⟨inside a (by omega),inside (q+b) (by omega),inside (2*q+(2*b+q-a)%q) (by omega)⟩

private theorem group_bounded (F : Formula n) (c : Colors n) (g : Group) (hg : g ∈ allGroups F c) :
    three (·<(roster F c).length) g.fibers := by
  rcases List.mem_append.mp hg with gatesHit|hubsHit
  · obtain ⟨j,hj,member⟩ := List.mem_flatMap.mp gatesHit
    have inside (m : Fin 6) (i : Nat) (hi : i<15) : gateNames F c j m i<(roster F c).length :=
      List.idxOf_lt_length (gate_listed F c _ (occ_mem F j hj m) _ hi)
    rcases List.mem_append.mp member with localHit|crossHit
    · obtain ⟨m,_,hit⟩ := List.mem_flatMap.mp localHit
      exact clean_bounded 5 _ _ (inside m) _ hit
    · have port (m : Fin 6) (t : Bool) : gateNames F c j m (activeIndex m t)<(roster F c).length :=
        inside m _ ((by decide : ∀ (i : Fin 6) (b : Bool), activeIndex i b<15) m t)
      simp only [crossGroups,List.mem_cons,List.not_mem_nil,or_false] at crossHit
      rcases crossHit with rfl|rfl|rfl|rfl <;> exact ⟨port _ _,port _ _,port _ _⟩
  · obtain ⟨h,hh,member⟩ := List.mem_flatMap.mp hubsHit
    exact clean_bounded 13 _ _ (fun i hi => List.idxOf_lt_length (hub_listed F c h hh i hi)) _ member

private def valid (q j : Nat) := 0<j ∧ j≤q

private theorem signed_bounded (B start : Nat) (gs : List Group)
    (cap : ∀ g ∈ gs, three (·<B) g.fibers) (r : Signed) (hr : r ∈ numberedRows start gs) :
    three (valid (2*B)) r.names := by
  induction gs generalizing start with
  | nil => cases hr
  | cons g gs ih =>
    rcases List.mem_append.mp hr with hit|later
    · obtain ⟨t,_,rfl⟩ := List.mem_map.mp hit
      have address (i : Nat) (small : i<B) (bit : Bool) : valid (2*B) (name i bit) := by
        cases bit <;> simp [valid,name] <;> omega
      obtain ⟨one,two,last⟩ := cap g (by simp)
      exact ⟨address _ one _,address _ two _,address _ last _⟩
    · exact ih (start+1) (fun h hh => cap h (List.mem_cons_of_mem _ hh)) later

private theorem source_bounded (F : Formula n) (c : Colors n) (row : FiveRow.Row Nat)
    (member : row ∈ orClauses (rows F c)) :
    three (valid (width F c)) (row.first.site,row.second.site,row.third.site) := by
  obtain ⟨r,hr,found⟩ := List.mem_flatMap.mp member
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp found
  exact signed_bounded _ 0 _ (group_bounded F c) r hr

private def indexLiteral (q : Nat) (l : FiveRow.Literal Nat) (h : valid q l.site) : FiveRow.Literal (Fin q) :=
  ⟨⟨l.site-1,by obtain ⟨_,_⟩ := h; omega⟩,l.negative⟩

def sourceAt (F : Formula n) (c : Colors n) (i : Fin (orClauses (rows F c)).length) :
    FiveRow.Row (Fin (width F c)) :=
  let cs := orClauses (rows F c)
  let r := cs.get i
  have bounds := source_bounded F c r (List.get_mem cs i)
  ⟨indexLiteral _ r.first bounds.1,indexLiteral _ r.second bounds.2.1,indexLiteral _ r.third bounds.2.2⟩

private theorem literal_index (q : Nat) (l : FiveRow.Literal Nat) (h : valid q l.site) (w : Raw) :
    (indexLiteral q l h).truth (fun j => w (j.val+1))=l.truth w := by
  obtain ⟨pos,_⟩ := h
  simp only [indexLiteral,FiveRow.Literal.truth,show l.site-1+1=l.site by omega]

theorem indexed_truth (F : Formula n) (c : Colors n) (i : Fin (orClauses (rows F c)).length) (w : Raw) :
    FiveRow.Thermal.trueCount (sourceAt F c i) (fun j => w (j.val+1))=
      FiveRow.Thermal.trueCount ((orClauses (rows F c)).get i) w := by
  simp only [sourceAt,FiveRow.Thermal.trueCount,literal_index]

/-- Sum all private sites in the integer-addressed printer at a fixed source and anchor. -/
def numberedAnchor (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) (root : Bool) :=
  let cs := orClauses (rows F c)
  ((IndependentBlockSum.tuples (fun _ => FiveRow.Thermal.sections d) (List.finRange cs.length)).map
    (fun v => FiveRow.Thermal.rowsWeight 1 (2^256)
      (FiveRow.Thermal.numberedWord (s := cs.length) (fun j : Fin (width F c) => w (j.val+1)) root
        (FiveRow.Thermal.readTuple v)) (FiveRow.numbered d (sourceAt F c)))).sum

theorem numbered_anchor_eq (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) (root : Bool) :
    numberedAnchor F c d w root = fixedAnchor d (rows F c) w root := by
  unfold numberedAnchor fixedAnchor
  rw [FiveRow.Thermal.numberedPartition,FiveRow.Thermal.printedPartition]
  simp only [indexed_truth]

def numberedMass (F : Formula n) (c : Colors n) (d : FiveRow.Printer) (w : Raw) :=
  numberedAnchor F c d w false+numberedAnchor F c d w true

theorem numbered_partition_comparison (gap : MGGGap) (F : Formula n) (c : Colors n) (d : FiveRow.Printer)
    (u v : Nat) (uv : u≤v) (vp : 0<v)
    (root : bad (activityTable d)*v^2≤good (activityTable d)*u^2) :
    let intact := sliceMass F c (zeroMask F c) (numberedMass F c d)
    let all := total (fun xs => numberedMass F c d (unpack xs)) (cube (width F c))
    intact≤all ∧ v^(cleanRows F c).length*all≤intact*(v+u)^(cleanRows F c).length := by
  have same : numberedMass F c d=nativeMass F c d := by
    funext w; simp only [numberedMass,nativeMass,numbered_anchor_eq]
  rw [same]
  exact native_partition_comparison gap F c d u v uv vp root

end RobustLift.Positive.Native
