import SafeFindAddress

/-! The public assignment includes two fresh helpers for each prescribed
upper short. The later measurements remain actual signed literals. -/
namespace SafeFind.Print
open Strip

def period (a l : ℕ) (p : Source) := spacing (2*names a) (chart a l p).length

def location (a l : ℕ) (p : Source) (t : Tap) :=
  address (period a l p) (printed a l p).length t

def helpers (a l : ℕ) (p : Source) :=
  let m := (chart a l p).length
  2 * (3*period a l p*m - 5*(2*names a)*m)

def expand (a l : ℕ) (p : Source) (v : Word) :=
  concatenate (period a l p) v true (chart a l p) ++
    (List.range (helpers a l p)).map (fun _ => false)

def Signed (a l : ℕ) (p : Source) (w : Word) :=
  ∃ orig extra, w=orig++extra ∧ extra.length=helpers a l p ∧
    Body (period a l p) (2*names a) (chart a l p) orig

structure Labelled (a l : ℕ) (p : Source) (v w : Word) : Prop where
  printed : Signed a l p w
  valid : Covers (names a) (chart a l p) v
  literal : ∀ t, Interior (names a) t →
    (bit w (location a l p t)=true ↔ fires v t)

structure Match (a l : ℕ) (p : Source) (h : History) (j : ℕ) (w : Word) : Prop where
  printed : Signed a l p w
  zeros : ∀ i, i<l → i≠j → bit w (location a l p (releaseKey i))=true
  history : ∀ b∈h, bit w (location a l p (banKey a (names a) b))=false

variable {a l j i : ℕ} {p : Source} {h : History} {v w : Word}

theorem active (a l : ℕ) (p : Source) : 0<(chart a l p).length := by
  have := name_limit a
  rw [chart,frame_length]
  omega

theorem room (a l : ℕ) (p : Source) : 18*(2*names a)+10 ≤ period a l p :=
  (spacing_ok _ _ (active a l p)).1

theorem labelled {orig extra : Word} (bits : Signed a l p (orig++extra))
    (len : v.length=2*names a)
    (arr : Result (period a l p) (2*names a) v (chart a l p) orig) :
    Labelled a l p v (orig++extra) := by
  refine ⟨bits,⟨len,arr.rows⟩,?_⟩
  intro t ht
  have lt := slot_limit (room a l p) ht (printed a l p).length
  have bound : location a l p t < orig.length := by
    rw [arr.size,chart,frame_length]
    exact lt
  rw [before bound]
  exact arr.read (room ..) len ht

theorem Signed.readings (raw : Signed a l p w) : ∃ v, Labelled a l p v w := by
  obtain ⟨orig,extra,rfl,sz,rows⟩ := raw
  obtain ⟨v,sat,ob⟩ := rows.target (room ..)
  exact ⟨_,labelled ⟨_,_,rfl,sz,rows⟩ sat.1 ob⟩

theorem fills (shape : Padding.Shape p) (d : Layout p.1 a l)
    (ok : Covers (names a) (chart a l p) v) : Labelled a l p v (expand a l p v) := by
  have wide : Narrow (2*names a) (chart a l p) :=
    frame_width (print_sizes shape d.square d.pos).2
  obtain ⟨body,cert⟩ := produce wide ok (room a l p)
  exact labelled ⟨_,_,rfl,by simp,body⟩ ok.1 cert

theorem Labelled.same (visible : Labelled a l p v w)
    (d : Layout p.1 a l) (legal : InRange p.1 h) :
    Match a l p h j w ↔ Witness a l p h j v := by
  have z (i) (hi : i<l) := visible.literal _ (release_in d hi)
  have b (u) (hu : u∈h) :=
    visible.literal _ (ban_in (a:=a) (d.square ▸ legal _ hu))
  constructor
  · intro test
    refine ⟨visible.valid,fun i hi he => (z i hi).mp (test.zeros i hi he),?_⟩
    intro u hu hit
    have := (b u hu).mpr hit
    rw [test.history u hu] at this
    contradiction
  · intro has
    refine ⟨visible.printed,fun i hi he => (z i hi).mpr (has.zeros i hi he),?_⟩
    intro u hu
    exact Bool.eq_false_iff.mpr fun e => has.history _ hu ((b u hu).mp e)

theorem realizes (shape : Padding.Shape p) (d : Layout p.1 a l)
    (legal : InRange p.1 h) :
    (∃ w, Match a l p h j w) ↔ ∃ v, Witness a l p h j v := by
  constructor
  · rintro ⟨w,hit⟩
    obtain ⟨v,visible⟩ := hit.printed.readings
    exact ⟨_,(visible.same d legal).mp hit⟩
  · rintro ⟨v,hit⟩
    exact ⟨_,((fills shape d hit.rows).same d legal).mpr hit⟩

#print axioms fills
#print axioms realizes
end SafeFind.Print
