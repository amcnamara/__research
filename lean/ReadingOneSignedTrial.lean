import ReadingTheLastTrial
import SafeFindUnmarked

/-! Two data sources in the same earlier assignment. The first reading
needs only the base clauses. The second uses the caller's tie break. -/

namespace SafeFind.Feedback
open Strip Print Raw TwoIndependentStripReadings
open ProgrammedMatchingStrip (code)

variable {k b i j a l m : ℕ} {r : Row} {rs : Matrix} {s : Lineup}
  {f : Bool} {p : Source} {w : Word} {h : History}

def cellPosition (k i j : ℕ) := 3*k*i+(5+18*j+1)
def probe (k i j : ℕ) := 108*cellPosition k i j+63

theorem selectA (le : 18*b+10≤k) (hj : j<b) (r : Row) (f : Bool) :
    (Raw.entry (one k b r f) (5+18*j+1)).2.2.2.2 =
      some (code r.1 (enabled r j)) := by
  obtain ⟨a,z,_⟩ := widths le r f
  rw [one,part_left _ (by rw [List.length_append,a,z]; omega),
    part_left _ (by rw [a]; omega)]
  let block := fun i => trackA r.1 (enabled r i)
  have size (u) : ((List.range u).flatMap block).length=18*u :=
    chunk_len u 18 block (fun _ => rfl)
  have lead : (header f).length=5 := by cases f <;> rfl
  have cut := @List.range_add (j+1) (b-(j+1))
  rw [Nat.add_sub_of_le hj,List.range_succ] at cut
  change (Raw.entry (header f ++ (List.range b).flatMap block ++ quiet _) _).2.2.2.2=_
  rw [part_left _ (by rw [List.length_append,lead,size]; omega),
    part_right _ (by rw [lead]; omega),lead,show 5+18*j+1-5=18*j+1 by omega,cut,
    List.flatMap_append,List.flatMap_append,List.flatMap_singleton,
    part_left _ (by rw [List.length_append,size,show (block j).length=18 from rfl]; omega),
    part_right _ (by rw [size]; omega),size,Nat.add_sub_cancel_left]
  rfl

theorem selectRow (le : 18*b+10≤k) (row : rs[i]?=some r) (hj : j<b) (f : Bool) :
    cellPosition k i j < (rows k b f rs).length ∧
    (Raw.entry (rows k b f rs) (cellPosition k i j)).2.2.2.2 =
      some (code r.1 (enabled r j)) := by
  induction rs generalizing i f with
  | nil => simp at row
  | cons x xs ih =>
    have size : (one k b x f).length = 3*k := by
      obtain ⟨u,v,z⟩ := widths le x f
      rw [one,List.length_append,List.length_append,u,v,z]
      omega
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at row
      subst x
      simp only [rows,cellPosition,Nat.mul_zero,zero_add]
      exact ⟨by rw [List.length_append,size]; omega,by
        rw [part_left _ (by rw [size]; omega),selectA le hj]⟩
    | succ i =>
      obtain ⟨len,eq⟩ := ih (by simpa using row : xs[i]?=some r) false
      rw [rows,show cellPosition k (i+1) j = 3*k+cellPosition k i j by
        simp only [cellPosition,Nat.mul_succ]; omega]
      rw [part_right _ (by rw [size]; omega),size,Nat.add_sub_cancel_left]
      exact ⟨by rw [List.length_append,size]; omega,eq⟩

theorem sourceEntry (hi : i<sites a) (p : Source) (l : ℕ) :
    (chart a l p)[i]?=some (sourceRow (names a) (toll a p i)) := by
  have t : i < (entries a p).length := by simp [entries]; omega
  have raw : i < (printed a l p).length := by simp only [printed,List.length_append]; omega
  rw [chart,frame,List.getElem?_append_left (by simp only [List.length_append,List.length_map]; omega),
    List.getElem?_append_left (by simpa),List.getElem?_map,printed,
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left (by simp only [List.length_append]; omega),
    List.getElem?_append_left t,entries,List.getElem?_append_left
      (by simp only [List.length_append,List.length_map,List.length_range]; omega),
    List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_range hi]
  rfl

theorem signedSource (hi : i<sites a) (hj : j<2*names a)
    (signed : Signed a l p w) :
    bit w (probe (period a l p) i j) =
      enabled (sourceRow (names a) (toll a p i)) j := by
  obtain ⟨v,u,rfl,_,body⟩ := signed
  obtain ⟨len,test,marks⟩ := (body_iff (room ..)
    (List.ne_nil_of_length_pos (active a l p))).mp body
  let k := period a l p
  let x := cellPosition k i j
  obtain ⟨lt,eq⟩ := selectRow (room a l p) (sourceEntry hi p l) hj true
  have bound : probe k i j<v.length := by unfold probe k; omega
  have ok := direct_outputs ((plated ..).mp test x lt)
  have val := (fixed (fun u t => direct_outputs ((plated ..).mp test u t))).mp marks x lt _ eq
  rw [before bound,Bool.eq_iff_iff]
  have yes : probe k i j=(peg x 1).1 := rfl
  rw [yes,tap_iff ok,val]
  change code true _ = _ ↔ _
  cases enabled (sourceRow (names a) (toll a p i)) j <;> decide

theorem toll_member (shape : Padding.Shape p) (dim : p.1=sites a)
    (hi : i<sites a) (hj : j<sites a) (v : Bool) :
    enabled (sourceRow (names a) (toll a p i))
      (rail (names a) (rename a (j,v))) = true ↔ (j,v) ∈ clauseAt p i := by
  have b := target_bound hj
  have q := (pay_lt hi).trans (name_limit a)
  have apart : rail (names a) (rename a (j,v)) ≠ rail (names a) (Strip.up (pay a i)) := by
    cases v <;> simp only [rename,rail,Strip.up,Bool.false_eq_true,if_false,if_true]
    · omega
    · unfold pay startT; omega
  simp only [enabled,sourceRow,List.any_eq_true,List.mem_map,beq_iff_eq,toll]
  constructor
  · rintro ⟨k,⟨t,ht,rfl⟩,e⟩
    rcases List.mem_cons.mp ht with e'|ht
    · subst t; exact (apart e).elim
    obtain ⟨⟨z,u⟩,hz,rfl⟩ := List.mem_map.mp ht
    have hz' : z < sites a := (source_info shape dim i).2 _ hz
    have c := target_bound hz'
    have d : (j,v)=(z,u) := by
      cases v <;> cases u <;> simp only [rename,rail,Bool.false_eq_true,if_false,if_true] at e
      all_goals unfold startT at *; first | omega | exact Prod.ext (show j=z by omega) rfl
    rwa [d]
  · intro u
    exact ⟨_,⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,u,rfl⟩),rfl⟩,rfl⟩

theorem sameTwoReads {z : ℕ} {x : Word}
    (shape : Padding.Shape p) (d : Layout p.1 a l) (legal : InRange p.1 h)
    (lt : z<l) (ok : OpenAt p.1 h x)
    (hi : i<sites a) (hj : j<sites a) (v : Bool) :
    let w := presented a l p h z x
    (bit w (probe (period a l p) i (rail (names a) (rename a (j,v)))) = true ↔
      (j,v) ∈ clauseAt p i) ∧
    bit w (location a l p (targetKey a j 1)) = bit x j := by
  obtain ⟨sat,_,pick⟩ := earlier_signed shape d legal lt ok
  let t := rail (names a) (rename a (j,v))
  have lt' : t<2*names a := by
    have := target_bound hj
    simp only [t,rail,rename]
    split <;> omega
  obtain ⟨bound,_⟩ := selectRow (room a l p) (sourceEntry hi p l) lt' true
  have pre : probe (period a l p) i t < (earlier a l p z x).length := by
    obtain ⟨v,u,eq,_,body⟩ := sat.printed
    obtain ⟨len,_⟩ := (body_iff (room ..)
      (List.ne_nil_of_length_pos (active a l p))).mp body
    rw [eq,List.length_append]
    unfold probe; omega
  constructor
  · rw [presented,complete,addBits,before pre,signedSource hi lt' sat.printed]
    exact toll_member shape d.square hi hj v
  · rw [presented,prev_bit sat.printed (target_in hj (by decide))]
    exact (get_range_map hj _ _).symm.trans (congrArg (fun y => bit y j) pick)

#print axioms sameTwoReads
end SafeFind.Feedback
