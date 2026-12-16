import SafeFindFlags

namespace SafeFind.Strip

theorem take_known {v : Word} {n i : ℕ} (hi : i<n) :
    bit (v.take n) i = bit v i := by
  simp only [bit,List.getD_eq_getElem?_getD,List.getElem?_take,if_pos hi]

theorem reconstruct {v : Word} {n : ℕ} {p : Formula} (ok : Covers n (frame n p) v) :
    (v.take n).length=n ∧ rails (v.take n) = v := by
  have len : (v.take n).length=n := by
    rw [List.length_take,ok.1,Nat.min_eq_left (by omega)]
  refine ⟨len,List.ext_getElem (by rw [rails_len,len,ok.1]) ?_⟩
  intro i s t
  have e : bit (rails (v.take n)) i = bit v i := by
    by_cases h : i<n
    · rw [first_pos (by omega), take_known h]
    · have lim := ok.1
      have lt : i-n<n := by omega
      have q := dual_read (show i-n<(v.take n).length by omega)
      rw [len,show n+(i-n)=i by omega,take_known lt] at q
      exact q.trans ((show bit v i = !bit v (i-n) by
        simpa [Nat.add_sub_of_le (Nat.le_of_not_lt h)] using forced_complement ok lt).symm)
  simpa only [bit,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem s,
    List.getElem?_eq_getElem t,Option.getD_some] using e

theorem recover_rail {v : Word} {n : ℕ} {p : Formula} (ok : Covers n (frame n p) v)
    (b : Sized n p) : Holds (v.take n) p :=
  (along_frame (reconstruct ok).1 b).mp (by rwa [(reconstruct ok).2])

/-- Positive complementary row for the first index, disabled rail for
the second index. The third component encodes 1 minus the physical trit. -/
abbrev Tap := ℕ × ℕ × ℕ

def Interior (n : ℕ) (t : Tap) :=
  t.1 < n ∧ t.1 < t.2.1 ∧ t.2.1 < n+t.1 ∧ t.2.2<3

def fires (v : Word) (t : Tap) :=
  (bit v t.1).toNat + (bit v t.2.1).toNat = t.2.2

def unitRead (a b : Bool) : TwoIndependentStripReadings.F :=
  (if a then 1 else 0) + if b then 1 else 0

theorem no_wrap (a b : Bool) : ↑(unitRead a b) = a.toNat + b.toNat := by
  cases a <;> cases b <;> rfl

theorem observed_at {v : Word} {n : ℕ} {p : Formula} {t : Tap} {x : ℕ → Bool}
    (ok : Covers n (frame n p) v) (atTap : Interior n t)
    (go : Runs v (dual n t.1 true) x) :
    let u := bit v t.1
    let j := t.2.1
    x j = u ∧ x (j+1) = u ∧ enabled (dual n t.1 true) j = false ∧
    ∀ z, (ProgrammedMatchingStrip.observed (x j) (bit v j)).contains z = true →
      (z.val = t.2.2 ↔ fires v t) := by
  obtain ⟨hi,lt,mid,_⟩ := atTap
  have q := forced ok hi go lt mid.le
  refine ⟨q,forced ok hi go (by omega) mid,?_,?_⟩
  · rw [Bool.eq_false_iff,ne_eq,enabled_iff]
    simp only [dual,List.mem_cons,List.not_mem_nil,or_false]
    omega
  · intro z hz
    rw [q,ProgrammedMatchingStrip.exactObservation] at hz
    change z = unitRead (bit v t.1) (bit v t.2.1) at hz
    rw [hz,no_wrap]
    rfl

def releaseKey (j : ℕ) : Tap := (4*j,4*j+2,0)
def targetKey (a i z : ℕ) : Tap := (startT a i,startT a i+1,z)

def banKey (a n : ℕ) (b : Ban) : Tap :=
  let i := startT a b.1.1
  let j := startT a b.1.2
  let t := if b.2.2 then 2 else 0
  if b.2.1 == b.2.2 then (i,j,t) else (j,n+i,t)

variable {a n h l i j : ℕ} {u : Ban} {x : Word}

theorem release_in (d : Layout h a l) (lj : j<l) :
    Interior (names a) (releaseKey j) := by
  have := d.fits.trans d.square.le
  have := constant_bound a
  have := name_limit a
  simp only [Interior,releaseKey]
  omega

theorem target_in (hi : i<sites a) (hj : j<3) :
    Interior (names a) (targetKey a i j) := by
  have := target_bound hi
  have := constant_bound a
  have := name_limit a
  simp only [Interior,targetKey]
  omega

theorem ban_in (hu : Valid (sites a) u.1) :
    Interior (names a) (banKey a (names a) u) := by
  obtain ⟨lt,hi⟩ := hu
  have := target_bound hi
  have := target_bound (lt.trans hi)
  simp only [startT] at *
  simp only [banKey,Interior,startT]
  split_ifs <;> dsimp only <;> omega

theorem releaseKey.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => releaseKey (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => releaseKey p) ?_ hx1
  unfold releaseKey
  find_prog

theorem targetKey.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => targetKey (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × ℕ => targetKey p.1 p.2.1 p.2.2) := by
    unfold targetKey
    find_prog
  exact via3 targetKey localCode hx1 hx2 hx3

theorem banKey.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Ban}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => banKey (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Ban => banKey p.1 p.2.1 p.2.2) := by
    unfold banKey
    find_prog
  exact via3 banKey localCode hx1 hx2 hx3

end SafeFind.Strip
