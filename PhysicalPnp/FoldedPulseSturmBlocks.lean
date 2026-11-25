import PhysicalPnp.FoldedPulseSturm

/-! Independent exact rational block elimination for a tridiagonal matrix.
Each nonzero scalar pivot is completed to a square. At an internal zero
pivot the next two coordinates make one positive and one negative square,
with the untouched tail. The final zero is neutral. The executable integer
Sturm scan has the same count for every diagonal and nonzero bond. -/

namespace PhysicalPnp.FoldedSAT.Pulse.Sturm

def blockCount (e : ℚ) : List ℤ→ℚ→ℕ
  | [],_=>0
  | a::as,shift=>
    let q:=(a:ℚ)-shift
    if q=0 then match as with
      | []=>0
      | _::tail=>1+blockCount e tail 0
    else (decide (q<0)).toNat+blockCount e as (e^2/q)

/-- The scalar pivot changes the next diagonal by minus e²/q. -/
theorem square_pivot (q e x y : ℝ) (pq : q≠0) :
    q*x^2+2*e*x*y=q*(x+e*y/q)^2-e^2/q*y^2 := by
  field_simp
  ring

noncomputable def plusCoord (e d x y z : ℝ) := e*x+(d*y)/2+e*z+y/2
noncomputable def minusCoord (e d x y z : ℝ) := e*x+(d*y)/2+e*z-y/2

/-- At a zero pivot the coupling to the third site is also absorbed by
a change of the first coordinate. The third coordinate is preserved. -/
theorem zero_pivot (e d x y z : ℝ) : 2*e*x*y+d*y^2+2*e*y*z =
    (plusCoord e d x y z)^2-(minusCoord e d x y z)^2 := by
  unfold plusCoord minusCoord
  ring

theorem zero_coordinates (e d z : ℝ) (edge : e≠0) :
    Function.Bijective (fun p : ℝ×ℝ=>(plusCoord e d p.1 p.2 z,minusCoord e d p.1 p.2 z)) := by
  let back (u : ℝ×ℝ) := ((u.1+u.2-d*(u.1-u.2)-2*e*z)/(2*e),u.1-u.2)
  refine Function.bijective_iff_has_inverse.mpr ⟨back,?_,?_⟩
  · rintro ⟨x,y⟩
    apply Prod.ext
    · dsimp [back,plusCoord,minusCoord];field_simp;ring
    · dsimp [back,plusCoord,minusCoord];ring
  · rintro ⟨u,v⟩
    apply Prod.ext
    all_goals dsimp [back,plusCoord,minusCoord];field_simp;ring

private theorem toggled (a b : ℤ) (na : a≠0) (nb : b≠0) :
    (decide (a<0) != decide (b<0))=decide ((a:ℚ)/b<0) := by
  have positive (k : ℤ) (h : 0<k) : 0<(k:ℚ):=by exact_mod_cast h
  have negative (k : ℤ) (h : k<0) : (k:ℚ)<0:=by exact_mod_cast h
  rcases lt_or_gt_of_ne na with ha|ha <;> rcases lt_or_gt_of_ne nb with hb|hb <;>
    simp_all [div_neg_iff,not_lt.mpr ha.le,not_lt.mpr hb.le,ha.le,hb.le]

private theorem block_cons (e : ℚ) (a : ℤ) (rows : List ℤ) (shift : ℚ) :
    blockCount e (a::rows) shift =
      if (a:ℚ)-shift=0 then (match rows with | []=>0 | _::tail=>1+blockCount e tail 0)
      else (decide ((a:ℚ)-shift<0)).toNat+blockCount e rows (e^2/((a:ℚ)-shift)) := by
  rw [blockCount.eq_def]

private theorem remaining (e : ℤ) (edge : e≠0) (rows : List ℤ) (s : Scan)
    (live : s.curr≠0) (lastSign : s.negative=decide (s.curr<0)) :
    (rows.foldl (fun st a=>advance (e^2) a st) s).changes =
      s.changes+blockCount e rows ((e:ℚ)^2*s.prev/s.curr) := by
  cases rows with
  | nil => simp [blockCount]
  | cons a rows =>
    let t:=advance (e^2) a s
    have prev : t.prev=s.curr:=prev_minor ..
    have curr : t.curr=a*s.curr-e^2*s.prev:=next_minor ..
    have nonzero : (s.curr:ℚ)≠0:=by exact_mod_cast live
    have q : (a:ℚ)-(e:ℚ)^2*s.prev/s.curr=(t.curr:ℚ)/s.curr := by
      rw [curr];push_cast;field_simp
    change (rows.foldl _ t).changes=_
    by_cases centerZero:t.curr=0
    · have atZero : a*s.curr-e^2*s.prev=0:=curr.symm.trans centerZero
      have first : t.negative=s.negative ∧ t.changes=s.changes := by simp [t,advance,atZero]
      rw [block_cons,q,centerZero]
      simp only [Int.cast_zero,zero_div,ite_true]
      cases rows with
      | nil => simp [first.2]
      | cons b rest =>
        let u:=advance (e^2) b t
        have uz : u.curr= -(e^2)*s.curr := (zero_followed (by assumption) centerZero (prev.symm ▸ live) b).1.trans (by rw [prev])
        have un : u.curr≠0:=by rw [uz];exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ edge)) live
        have uprev : u.prev=0:=(prev_minor ..).trans centerZero
        have zneg : decide (u.curr<0)= !s.negative := by
          rw [uz,lastSign]
          have positive : 0<e^2 := sq_pos_of_ne_zero edge
          rcases lt_or_gt_of_ne live with h|h
          · simp [not_lt.mpr (mul_pos_of_neg_of_neg (neg_neg_of_pos positive) h).le,h,mul_nonpos_of_nonneg_of_nonpos positive.le h.le]
          · simp [mul_neg_of_neg_of_pos (neg_neg_of_pos positive) h,not_lt.mpr h.le,mul_pos positive h]
        have stepped : b*t.curr-e^2*t.prev≠0:=by rwa [←next_minor]
        have sign : u.negative=decide (u.curr<0) := by simp [u,advance,stepped,next_minor]
        have changes : u.changes=s.changes+1 := by
          change (advance _ _ _).changes=_
          simp only [advance,stepped,if_false,first.1,first.2]
          rw [←show u.curr=b*t.curr-e^2*t.prev from next_minor ..,zneg]
          cases s.negative <;> rfl
        change (rest.foldl _ u).changes=_
        rw [remaining e edge rest u un sign,changes,uprev]
        simp [Nat.add_assoc]
    · have next : a*s.curr-e^2*s.prev≠0:=fun h=>centerZero (curr.trans h)
      have sign : t.negative=decide (t.curr<0):=by simp [t,advance,next,next_minor]
      have ct : (t.curr:ℚ)≠0:=by exact_mod_cast centerZero
      have pivotNonzero : (t.curr:ℚ)/s.curr≠0:=div_ne_zero ct nonzero
      have delta : t.changes=s.changes+(decide ((t.curr:ℚ)/s.curr<0)).toNat := by
        change (advance _ _ _).changes=_
        simp only [advance,next,if_false,lastSign]
        rw [←curr,toggled _ _ centerZero live]
      rw [remaining e edge rows t centerZero sign,delta,prev,block_cons,q,if_neg pivotNonzero]
      have ratioNext : (e:ℚ)^2*(s.curr:ℚ)/t.curr=(e:ℚ)^2/((t.curr:ℚ)/s.curr) := by field_simp
      rw [ratioNext,Nat.add_assoc]
termination_by rows.length

theorem sturm_eq_blocks (e : ℤ) (edge : e≠0) (rows : List ℤ) :
    (run e rows).changes=blockCount e rows 0 := by
  simpa [run,start] using remaining e edge rows start (by decide) (by decide)

end PhysicalPnp.FoldedSAT.Pulse.Sturm
