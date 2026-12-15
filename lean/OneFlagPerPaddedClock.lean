import Std.Tactic

/-!
A simultaneous oracle construction. Each length carries no string or one
string, encoded by 0 or its one-based index. Tests "pos" quantify over all
payloads and accepting paths. Their use must be strictly below their flag.
Only the explicit machine/clock interpretation is external to this file.
-/
namespace PaddedClock

abbrev Tape := Nat → Nat
def Safe (a : Tape) : Prop := ∀ r, a r ≤ 2 ^ r
def Same (p : Nat) (a b : Tape) : Prop := ∀ r, r < p → a r = b r
def put (a : Tape) (p y : Nat) : Tape := fun r => if r = p then y else a r
def truncate (a : Tape) (p : Nat) : Tape := fun r => if r < p then a r else 0

structure Interface where
  -- Distinct reserved lengths for all (verifier, length) pairs.
  row : Nat → Nat → Nat
  inc : ∀ i n m, n < m → row i n < row i m
  unique : ∀ i n j m, row i n = row j m → i = j ∧ n = m
  testRow : Nat → Prop
  disjoint : ∀ i n, ¬ testRow (row i n)
  -- The second argument is the selected clock label, indexed by a delay.
  pos : Nat → Nat → Nat → Tape → Prop
  early : ∀ i k n a b, Same (row i n) a b → (pos i k n a ↔ pos i k n b)
  delay : ∀ i k n a, pos i k n a → k ≤ row i n
  -- Deterministic deciders at unary inputs, with an exclusive use bound.
  read : Nat → Nat → Tape → Prop
  use : Nat → Nat → Nat
  stable : ∀ i m a b, Same (use i m) a b → (read i m a ↔ read i m b)
  fresh : ∀ i p, ∃ m, p ≤ m ∧ testRow m ∧
    ∀ a, Safe a → a m = 0 →
      ∃ y, y ≠ 0 ∧ y ≤ 2 ^ m ∧ (read i m a ↔ read i m (put a m y))

namespace Interface
variable (W : Interface)

def First (k : Tape) (a : Tape) (i n : Nat) : Prop :=
  W.pos i (k i) n a ∧ ∀ m, m < n → ¬ W.pos i (k i) m a

noncomputable def flag (s : Nat) (k a : Tape) (i n : Nat) : Nat := by
  classical
  exact if i < s ∧ W.First k a i n then 1 else 0

def Valid (s : Nat) (k : Tape) (p : Nat) (a : Tape) : Prop :=
  ∀ i n, W.row i n < p → a (W.row i n) = W.flag s k a i n

def Lit (p : Nat) (a : Tape) (i : Nat) : Prop :=
  ∃ n, W.row i n < p ∧ a (W.row i n) = 1

theorem first_unique (k a : Tape) (i n m : Nat)
    (hn : W.First k a i n) (hm : W.First k a i m) : n = m := by
  rcases Nat.lt_trichotomy n m with h | h | h
  · exact False.elim (hm.2 _ h hn.1)
  · exact h
  · exact False.elim (hn.2 _ h hm.1)

theorem flag_eq {s i n p : Nat} {k l a b : Tape}
    (h : Same p a b) (hle : W.row i n ≤ p) (hk : k i = l i) :
    W.flag s k a i n = W.flag s l b i n := by
  have f : W.First k a i n ↔ W.First l b i n := by
    have he : ∀ m, m ≤ n → (W.pos i (k i) m a ↔ W.pos i (l i) m b) := by
      intro m hm
      rw [hk]
      apply W.early
      intro r hr
      apply h
      rcases Nat.eq_or_lt_of_le hm with rfl | lt
      · omega
      · have := W.inc i m n lt
        omega
    exact ⟨fun ⟨e,u⟩ => ⟨(he n (Nat.le_refl n)).mp e,
          fun m hl v => u m hl ((he m (Nat.le_of_lt hl)).mpr v)⟩,
      fun ⟨e,u⟩ => ⟨(he n (Nat.le_refl n)).mpr e,
          fun m hl v => u m hl ((he m (Nat.le_of_lt hl)).mp v)⟩⟩
  unfold flag
  split
  · next h => exact (if_pos ⟨h.1,f.mp h.2⟩).symm
  · next h => exact (if_neg fun h' => h ⟨h'.1,f.mpr h'.2⟩).symm

theorem transfer {s p : Nat} {k a b : Tape}
    (v : W.Valid s k p a) (h : Same p a b) : W.Valid s k p b := by
  intro i n hr
  exact (h _ hr).symm.trans ((v i n hr).trans
    (W.flag_eq h (Nat.le_of_lt hr) rfl))

/-- Fill the next interval with all first positive flags that it calls for.
Whenever the fresh background changes, one previously unused verifier fires. -/
theorem fill {p q s : Nat} {k a : Tape} (hpq : p ≤ q) (v : W.Valid s k p a)
    (sa : Safe a) (empty : ∀ i n, p ≤ W.row i n → a (W.row i n) = 0) :
    ∃ b, Safe b ∧ W.Valid s k q b ∧ Same p a b ∧
      (b = a ∨ ∃ i, i < s ∧ W.Lit q b i ∧ ¬ W.Lit p a i) := by
  classical
  suffices aux : ∀ t, p ≤ t → ∃ b, Safe b ∧ W.Valid s k t b ∧ Same p a b ∧
      (∀ r, t ≤ r → b r = a r) ∧
      (b = a ∨ ∃ i, i < s ∧ W.Lit t b i ∧ ¬ W.Lit p a i) by
    obtain ⟨b, sb, vb, h, _, alt⟩ := aux q hpq
    exact ⟨b, sb, vb, h, alt⟩
  intro t ht
  induction t with
  | zero =>
    have : p = 0 := by omega
    subst p
    exact ⟨a,sa,v,fun _ _ => rfl,fun _ _ => rfl,.inl rfl⟩
  | succ t ih =>
    by_cases hpt : p ≤ t
    · obtain ⟨b,sb,vb,ab,future,alt⟩ := ih hpt
      by_cases add : ∃ i n, W.row i n = t ∧ i < s ∧ W.First k b i n
      · obtain ⟨i,n,rfl,is,hit⟩ := add
        let r := W.row i n
        let c := put b r 1
        have bc : Same r b c := by
          intro j hj
          simp [c, put, Nat.ne_of_lt hj]
        have vc : W.Valid s k (r+1) c := by
          intro j m hm
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hm) with eq | lt
          · obtain ⟨rfl,rfl⟩ := W.unique j m i n eq
            rw [← W.flag_eq (s:=s) (k:=k) bc (Nat.le_refl _) rfl]
            simp [c,put,r,flag,is,hit]
          · exact W.transfer vb bc j m lt
        have ac : Same p a c := fun j hj => (ab j hj).trans (bc j (by omega))
        refine ⟨c, ?_, vc, ac, ?_, .inr ⟨i,is,⟨n, by omega, ?_⟩, ?_⟩⟩
        · intro j
          by_cases h : j = r
          · subst j
            simpa [c,put] using Nat.pow_pos (n:=r) (show 0 < 2 by decide)
          · simpa only [c,put,if_neg h] using sb j
        · intro j hj
          have ne : j ≠ r := by omega
          simpa only [c,put,if_neg ne] using future j (by omega)
        · simp [c,put,r]
        · rintro ⟨m,hm,on⟩
          have h1 : b (W.row i m) = 1 := (ab _ hm).symm.trans on
          rw [vb i m (by omega)] at h1
          have em : W.First k b i m := by
            apply Classical.byContradiction
            intro h
            simp [flag,h] at h1
          have := W.first_unique k b i m n em hit
          subst m
          omega
      · refine ⟨b,sb,?_,ab,fun j h => future j (by omega),?_⟩
        · intro i n hr
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with eq | lt
          · have h : ¬ (i < s ∧ W.First k b i n) :=
              fun z => add ⟨i,n,eq,z.1,z.2⟩
            rw [future _ (by omega), empty _ _ (by omega)]
            simp only [flag, if_neg h]
          · exact vb i n lt
        · rcases alt with h | ⟨i,is,⟨n,r,on⟩,was⟩
          · exact .inl h
          · exact .inr ⟨i,is,⟨n,by omega,on⟩,was⟩
    · have : p = t+1 := by omega
      subst p
      exact ⟨a,sa,v,fun _ _ => rfl,fun _ _ => rfl,.inl rfl⟩

/-- Count the live flags. A new flag strictly increases the count. -/
noncomputable def total (P : Nat → Prop) : Nat → Nat := by
  classical
  exact Nat.rec 0 (fun i t => t + if P i then 1 else 0)

theorem total_le (P : Nat → Prop) (s : Nat) : total P s ≤ s := by
  classical
  induction s with
  | zero => exact Nat.le_refl _
  | succ s ih =>
    change total P s + (if P s then 1 else 0) ≤ _
    split <;> omega

theorem total_mono {P Q : Nat → Prop} {s : Nat} (h : ∀ j, j < s → P j → Q j) :
    total P s ≤ total Q s ∧
    ((∃ j, j < s ∧ Q j ∧ ¬ P j) → total P s < total Q s) := by
  classical
  induction s with
  | zero =>
    exact ⟨Nat.le_refl _, fun ⟨_,h,_,_⟩ => (Nat.not_lt_zero _ h).elim⟩
  | succ s ih =>
    obtain ⟨mn,lt⟩ := ih (fun j hj => h j (by omega))
    let a := fun (R : Nat → Prop) => if R s then 1 else 0
    have le : a P ≤ a Q := by
      have := h s (by omega)
      unfold a
      split
      · next h => simp only [if_pos (this h), Nat.le_refl]
      · exact Nat.zero_le _
    change total P s + a P ≤ total Q s + a Q ∧
      (_ → total P s + a P < total Q s + a Q)
    refine ⟨by omega, ?_⟩
    rintro ⟨j,hj,on,off⟩
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with eq | ltj
    · subst j
      have inc : a P < a Q := by simp [a,on,off]
      omega
    · have := lt ⟨j,ltj,on,off⟩
      omega

def Wrong (i p : Nat) (a : Tape) : Prop :=
  ∃ m, m < p ∧ W.testRow m ∧ W.use i m ≤ p ∧ (W.read i m a ↔ a m = 0)

theorem wrong_preserved {i p q : Nat} {a b : Tape}
    (h : Same p a b) (le : p ≤ q) (f : W.Wrong i p a) :
    W.Wrong i q b := by
  obtain ⟨m,hm,free,u,dis⟩ := f
  refine ⟨m,by omega,free,by omega,?_⟩
  rw [← h _ hm, ← W.stable i m a b (fun r hr => h r (by omega))]
  exact dis

/-- A failed trial commits a new flag. Starting after any legal prefix,
at most s minus the number of already lit flags can fail. -/
theorem attack {s p : Nat} {k a : Tape} (i : Nat)
    (sa : Safe a) (v : W.Valid s k p a) :
    ∃ q b, p < q ∧ Same p a b ∧ Safe b ∧ W.Valid s k q b ∧ W.Wrong i q b := by
  classical
  suffices ind : ∀ fuel p a, Safe a → W.Valid s k p a →
      s ≤ fuel + total (W.Lit p a) s →
      ∃ q b, p < q ∧ Same p a b ∧ Safe b ∧ W.Valid s k q b ∧ W.Wrong i q b by
    have := total_le (W.Lit p a) s
    exact ind (s - total (W.Lit p a) s) p a sa v (by omega)
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro p a sa v budget
    obtain ⟨m,big,free,miss⟩ := W.fresh i p
    let q := m + 1 + W.use i m
    have mq : m < q := by omega
    have uq : W.use i m ≤ q := by omega
    let goal := ∃ q b, p < q ∧ Same p a b ∧ Safe b ∧ W.Valid s k q b ∧ W.Wrong i q b
    have trial (x : Tape) (sx : Safe x) (h : Same p a x)
        (off : ∀ j n, p ≤ W.row j n → x (W.row j n) = 0) :
        goal ∨ W.Valid s k q x := by
      obtain ⟨b,sb,vb,xb,alt⟩ := W.fill (p:=p) (q:=q) (by omega) (W.transfer v h) sx off
      rcases alt with rfl | ⟨j,js,hit,new⟩
      · exact .inr vb
      have ab : Same p a b := fun r hr => (h r hr).trans (xb r hr)
      have incr : total (W.Lit p a) s < total (W.Lit q b) s := by
        apply (total_mono ?_).2
        · refine ⟨j,js,hit,?_⟩
          rintro ⟨n,r,on⟩
          exact new ⟨n,r,(h _ r).symm.trans on⟩
        · rintro l _ ⟨n,r,on⟩
          exact ⟨n,by omega,(ab _ r).symm.trans on⟩
      have := total_le (W.Lit q b) s
      obtain ⟨u,c,qu,bc,sc,vc,done⟩ :=
        ih (fuel - 1) (by omega) q b sb vb (by omega)
      exact .inl ⟨u,c,by omega,fun r hr => (ab _ hr).trans (bc r (by omega)),sc,vc,done⟩
    let x := truncate a p
    have ax : Same p a x := fun r hr => by simp [x,truncate,hr]
    have sx : Safe x := by
      intro r
      simp only [x,truncate]
      split
      · exact sa r
      · exact Nat.zero_le _
    have zeros : ∀ r, p ≤ r → x r = 0 := fun r hr => by
      simp [x,truncate,Nat.not_lt.mpr hr]
    rcases trial x sx ax (fun j n => zeros _) with done | clean
    · exact done
    by_cases accepts : W.read i m x
    · exact ⟨q,x,by omega,ax,sx,clean,m,mq,free,uq,
        ⟨fun _ => zeros m big,fun _ => accepts⟩⟩
    obtain ⟨y,nz,small,same⟩ := miss x sx (zeros _ big)
    let z := put x m y
    have sz : Safe z := by
      intro r
      by_cases e : r = m
      · subst r
        simpa [z,put] using small
      · simpa [z,put,e] using sx r
    have az : Same p a z := by
      intro r hr
      have ne : r ≠ m := by omega
      simpa [z,put,ne] using ax r hr
    have off : ∀ j n, p ≤ W.row j n → z (W.row j n) = 0 := by
      intro j n hi
      have ne : W.row j n ≠ m := fun eq => W.disjoint j n (eq.symm ▸ free)
      simp [z,put,ne,zeros _ hi]
    rcases trial z sz az off with done | clean'
    · exact done
    · refine ⟨q,z,by omega,az,sz,clean',m,mq,free,uq,?_,?_⟩
      · exact fun h => (accepts (same.mpr h)).elim
      · intro h
        exact (nz (by simpa [z,put] using h)).elim

structure Stage where
  len : Nat
  labels : Tape
  tape : Tape

def Good (s : Nat) (x : Stage) : Prop :=
  Safe x.tape ∧ W.Valid s x.labels x.len x.tape ∧
    ∀ i, i < s → W.Wrong i x.len x.tape

def Ext (s : Nat) (x y : Stage) : Prop :=
  x.len < y.len ∧ Same s x.labels y.labels ∧ Same x.len x.tape y.tape

theorem next_stage (s : Nat) (x : Stage) (ok : W.Good s x) :
    ∃ y, W.Good (s + 1) y ∧ Ext s x y := by
  let k := put x.labels s x.len
  have keep : Same s x.labels k := fun j hj => by
    simp [k,put,Nat.ne_of_lt hj]
  have legal : W.Valid (s+1) k x.len x.tape := by
    intro i n hr
    rw [ok.2.1 i n hr]
    by_cases h : i < s
    · rw [W.flag_eq (a:=x.tape) (b:=x.tape) (p:=x.len) (n:=n)
         (fun _ _ => rfl) (Nat.le_of_lt hr) (keep i h)]
      by_cases e : W.First k x.tape i n
      · unfold flag
        rw [if_pos ⟨h,e⟩,if_pos ⟨show i < s+1 by omega,e⟩]
      · simp [flag,e]
    by_cases hi : i = s
    · subst i
      have delay : ¬ W.First k x.tape s n := by
        intro v
        have := W.delay s (k s) n x.tape v.1
        simp [k,put] at this
        omega
      simp [flag,delay]
    · simp [flag,h,show ¬ i < s+1 by omega]
  obtain ⟨q,a,h,xa,sa,va,hit⟩ := W.attack s ok.1 legal
  refine ⟨⟨q,k,a⟩, ⟨sa,va,?_⟩,h,keep,xa⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with e | lt
  · subst i
    exact hit
  · exact W.wrong_preserved xa (Nat.le_of_lt h) (ok.2.2 i lt)

def start : Stage := ⟨0,fun _ => 0,fun _ => 0⟩

theorem start_good : W.Good 0 start := by
  refine ⟨fun _ => Nat.zero_le _,?_,fun i h => (Nat.not_lt_zero i h).elim⟩
  exact fun i n h => (Nat.not_lt_zero _ h).elim

noncomputable def stages : (s : Nat) → {x : Stage // W.Good s x} :=
  Nat.rec (motive:=fun s => {x : Stage // W.Good s x})
    ⟨start,W.start_good⟩
    (fun s x => ⟨Classical.choose (W.next_stage s x.val x.property),
      (Classical.choose_spec (W.next_stage s x.val x.property)).1⟩)

noncomputable def stage (s : Nat) : Stage := (W.stages s).val

theorem adjacent (s : Nat) : Ext s (W.stage s) (W.stage (s+1)) :=
  (Classical.choose_spec (W.next_stage s (W.stages s).val (W.stages s).property)).2

def limit (v : Nat → Tape) : Tape := fun j => v (j + 1) j

theorem limit_eq {v : Nat → Tape} {len : Nat → Nat}
    (inc : ∀ s, len s < len (s+1)) (copy : ∀ s, Same (len s) (v s) (v (s+1)))
    (s : Nat) : Same (len s) (v s) (limit v) := by
  have big (t : Nat) : t ≤ len t := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have := inc t
      omega
  have follow (i j : Nat) (r : Nat) (h : r < len i) :
      v i r = v (i+j) r ∧ r < len (i+j) := by
    induction j with
    | zero => exact ⟨rfl,h⟩
    | succ j ih =>
      have := inc (i+j)
      exact ⟨ih.1.trans (copy _ r ih.2),Nat.lt_trans ih.2 this⟩
  intro r hr
  unfold limit
  have a := (follow s (r+1) r hr).1
  have b := (follow (r+1) s r (by have := big (r+1); omega)).1
  rw [Nat.add_comm (r+1) s] at b
  exact a.trans b.symm

/-- The step-function decider on a column has one of two outcomes. -/
def Blocked (i k : Nat) (a : Tape) : Prop :=
  ((∀ n, ¬ W.pos i k n a) ∧ ∀ n, ¬ W.Lit (W.row i n + 1) a i) ∨
  (∃ first, W.pos i k first a ∧
    (∀ n, W.pos i k n a → first ≤ n) ∧
    (∀ n, W.Lit (W.row i n + 1) a i ↔ first ≤ n) ∧
    ∀ m, a (W.row i m) = 1 ↔ first = m)

theorem blocks {a k : Tape} (i : Nat) (flags : ∀ n,
    a (W.row i n) = 1 ↔ W.First k a i n) : W.Blocked i (k i) a := by
  classical
  by_cases some : ∃ n, W.pos i (k i) n a
  · right
    have least : ∃ t, W.First k a i t := by
      obtain ⟨n,hn⟩ := some
      induction n using Nat.strongRecOn with
      | ind n ih =>
        by_cases h : ∃ m, m < n ∧ W.pos i (k i) m a
        · obtain ⟨m,lt,pos⟩ := h
          exact ih m lt pos
        · exact ⟨n,hn,fun m lt pos => h ⟨m,lt,pos⟩⟩
    obtain ⟨t,ht⟩ := least
    have eq : ∀ m, a (W.row i m) = 1 ↔ t = m := by
      intro m
      rw [flags]
      exact ⟨fun hit => W.first_unique k a i t m ht hit,
        fun e => e ▸ ht⟩
    refine ⟨t,ht.1,fun n hn => Nat.le_of_not_lt (fun h => ht.2 n h hn),?_,eq⟩
    intro n
    constructor
    · rintro ⟨m,le,v⟩
      obtain rfl := (eq m).mp v
      exact Nat.le_of_not_lt (fun h => by have := W.inc i n t h; omega)
    · intro h
      refine ⟨t,?_,(eq t).mpr rfl⟩
      rcases Nat.eq_or_lt_of_le h with e | lt
      · subst n
        omega
      · have := W.inc i t n lt
        omega
  · left
    refine ⟨fun n hit => some ⟨n,hit⟩,?_⟩
    rintro n ⟨m,_,hit⟩
    exact some ⟨m,((flags m).mp hit).1⟩

/-- A single sparse tape simultaneously preserves every tally error and
blocks the truth requirement at a selected delay for every verifier. -/
theorem simultaneous :
    ∃ a, Safe a ∧
      (∀ i, ∃ m, W.testRow m ∧ (W.read i m a ↔ a m = 0)) ∧
      ∀ i, ∃ k, W.Blocked i k a := by
  let a := limit fun s => (W.stage s).tape
  let k := limit fun s => (W.stage s).labels
  have ext (s : Nat) : Same (W.stage s).len (W.stage s).tape a :=
    limit_eq (fun j => (W.adjacent j).1) (fun j => (W.adjacent j).2.2) s
  have kept (s : Nat) : Same s (W.stage s).labels k :=
    limit_eq (len:=id) (fun j => Nat.lt_succ_self j) (fun j => (W.adjacent j).2.1) s
  have ok (s : Nat) : W.Good s (W.stage s) := (W.stages s).property
  have big (s : Nat) : s ≤ (W.stage s).len := by
    induction s with
    | zero => exact Nat.zero_le _
    | succ s ih =>
      have := (W.adjacent s).1
      omega
  refine ⟨a,fun r => (ok (r+1)).1 r,?_,?_⟩
  · intro i
    obtain ⟨m,r,t,u,dis⟩ := W.wrong_preserved (ext (i+1)) (Nat.le_refl _)
      ((ok (i+1)).2.2 i (Nat.lt_succ_self _))
    exact ⟨m,t,dis⟩
  · intro i
    refine ⟨k i,W.blocks (a:=a) (k:=k) i ?_⟩
    intro n
    let s := W.row i n + i + 1
    have r : W.row i n < (W.stage s).len := by have := big s; omega
    have lt : i < s := by omega
    rw [← ext s _ r, (ok s).2.1 i n r,
      W.flag_eq (ext s) (Nat.le_of_lt r) (kept s i lt)]
    unfold flag
    split
    · next h => exact iff_of_true rfl h.2
    · next h => exact iff_of_false (by decide) (fun hit => h ⟨lt,hit⟩)

end Interface
end PaddedClock

#print axioms PaddedClock.Interface.attack
#print axioms PaddedClock.Interface.simultaneous
