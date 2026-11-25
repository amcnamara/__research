import PhysicalPnp.RingTapeScheduleRows

/-! Rescanning the unordered unary relation recovers both forward neighbors
and the inverse rail neighbor of a requested dense station. The original
table may appear in any permutation of its rows. -/
namespace PhysicalPnp.RingTapeSchedule
open RingTape HistoryWriter HistoryWriter.Stream
open SharingCircle (Order Triple)

def rowAt (e p : Order n) (i : Fin n) : Triple ℕ := ⟨i.val,(e i).val,(p i).val⟩
def input (e p : Order n) (order : List (Fin n)) := bytes (order.map (rowAt e p))

theorem input_fields (e p : Order n) (order : List (Fin n)) :
    input e p order=order.flatMap (fun i=>unary i.val++unary (e i).val++unary (p i).val) := by
  induction order with
  | nil=>rfl
  | cons i is ih=>
    change (unary i.val++(unary (e i).val++(unary (p i).val++input e p is)))=_
    simp only [List.flatMap_cons,List.append_assoc,ih]

def write (z : Visible) (i : Work) (v : ℕ) : Visible := {z with ext:=Function.update z.ext i v}

theorem visible_write (b : Bank R) (i : Work) (v : ℕ) :
    visible (Stream.set b (w i) v)=write (visible b) i v := by
  unfold visible write
  congr 1;funext j;simp [Stream.set,w,Function.update_apply]

def countRow : Program R := inc (w .count)
def cntQuiet : Quiet countRow := by intro i;simp [countRow,inc,s,w]
def census : Program R := seq (clear (w .count)) (eachRow countRow cntQuiet)

private theorem count_fold (rs : List (Triple ℕ)) (z : Visible) :
    rs.foldl (fun q _=>write q .count (q.ext .count+1)) z=write z .count (z.ext .count+rs.length) := by
  induction rs generalizing z with
  | nil=>simp [write]
  | cons r rs ih=>
    rw [List.foldl_cons,ih]
    simp [write,Function.update_idem,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem census_value (rs : List (Triple ℕ)) (b : Bank R) :
    visible (census.run (bytes rs) b)=write (visible b) .count rs.length := by
  have read : Reads countRow (bytes rs) (fun q _=>write q .count (q.ext .count+1)) := by
    intro a r _ _ _ _
    exact visible_write ..
  have h:=eachRow_value _ cntQuiet rs _ read (Stream.set b (w .count) 0)
  rwa [count_fold,visible_write,show ∀z,write (write z .count 0) .count
    ((write z .count 0).ext .count+rs.length)=write z .count rs.length by intro z;simp [write]] at h

def same (a b : R) (yes no : Program R) := lt a b no (lt b a no yes)
theorem same_run (a b : R) (y n : Program R) (x : Word) (q : Bank R) :
    (same a b y n).run x q=if q.reg a=q.reg b then y.run x q else n.run x q := by
  simp only [same,lt_run]
  by_cases eq : q.reg a=q.reg b
  · simp [eq]
  · rcases lt_or_gt_of_ne eq with hab|hba
    · simp [hab,eq]
    · simp [hba,not_lt.mpr hba.le,eq]

def lookup : Program R := seq
  (same (s .u) (w .target)
    (seq (clone (s .v) (w .rail) (by decide)) (clone (s .z) (w .copy) (by decide))) skip)
  (same (s .v) (w .target) (clone (s .u) (w .inverse) (by decide)) skip)

private theorem lookupQuiet : Quiet lookup := by intro i;simp [lookup,same,lt,branch,seq,clone,skip,s,w]

def findRow (q : Visible) (r : Triple ℕ) :=
  let st:=if r.a=q.ext .target then write (write q .rail r.b) .copy r.c else q
  if r.b=q.ext .target then write st .inverse r.a else st

@[simp] theorem s_ne_w (i : Slot) (j : Work) : s i≠w j := by simp [s,w]
@[simp] theorem w_ne_s (i : Work) (j : Slot) : w i≠s j := by simp [s,w]
@[simp] theorem w_eq_w {i j : Work} : w i=w j ↔ i=j := by simp [w]

private theorem lookup_read (x : Word) : Reads lookup x findRow := by
  intro b r hr u v z
  obtain ⟨ha,hb,hc⟩:=hr
  have rk : (visible b).ext .target=b.reg (w .target) := rfl
  by_cases eq1:r.a=b.reg (w .target) <;> by_cases eq2:r.b=b.reg (w .target) <;>
    simp [lookup,seq,same_run,findRow,rk,eq1,eq2,skip,clone,visible_write,
      min_eq_left ha,min_eq_left hb,min_eq_left hc,u,v,z]
  rw [min_eq_left (eq1 ▸ ha)]

def fetch := eachRow lookup lookupQuiet

private theorem find_target (q : Visible) (r : Triple ℕ) :
    (findRow q r).ext .target=q.ext .target := by unfold findRow;split <;> split <;> simp [write]

private theorem find_out (rs : List (Triple ℕ)) (q : Visible) : (rs.foldl findRow q).out=q.out := by
  induction rs generalizing q with
  | nil=>rfl
  | cons a rs ih=>simp only [List.foldl_cons,ih];unfold findRow;split <;> split <;> rfl

private theorem find_rail (q : Visible) (r : Triple ℕ) :
    (findRow q r).ext .rail=if r.a=q.ext .target then r.b else q.ext .rail := by
  unfold findRow;split <;> split <;> simp_all [write]
private theorem find_copy (q : Visible) (r : Triple ℕ) :
    (findRow q r).ext .copy=if r.a=q.ext .target then r.c else q.ext .copy := by
  unfold findRow;split <;> split <;> simp_all [write]
private theorem find_inverse (q : Visible) (r : Triple ℕ) :
    (findRow q r).ext .inverse=if r.b=q.ext .target then r.a else q.ext .inverse := by
  unfold findRow;split <;> split <;> simp_all [write]

private theorem combine [DecidableEq A] (f : A→ℕ) (i a : A) (l : List A) (v : ℕ) :
    (if i∈l then f i else if i=a then f a else v)=(if i=a ∨ i∈l then f i else v) := by
  by_cases yes:i∈l
  · simp [yes]
  · by_cases eq:i=a <;> simp [yes,eq]

private theorem find_fold (e p : Order n) (order : List (Fin n)) (i : Fin n) (q : Visible)
    (key:q.ext .target=i.val) :
    let z:=(order.map (rowAt e p)).foldl findRow q
    z.ext .rail=(if i∈order then (e i).val else q.ext .rail) ∧
    z.ext .copy=(if i∈order then (p i).val else q.ext .copy) ∧
    z.ext .inverse=(if e.symm i∈order then (e.symm i).val else q.ext .inverse) := by
  induction order generalizing q with
  | nil=>simp
  | cons a rs ih=>
    have he:(e a).val=i.val ↔ e.symm i=a := by
      rw [Fin.val_inj,Equiv.symm_apply_eq];exact eq_comm
    have hsame:a.val=i.val ↔ i=a := by rw [Fin.val_inj];exact eq_comm
    have ready:=ih (findRow q (rowAt e p a)) ((find_target ..).trans key)
    simp only [List.map_cons,List.foldl_cons,List.mem_cons]
    simp only [find_rail,find_copy,find_inverse,rowAt,key,hsame,he] at ready
    exact ⟨ready.1.trans (combine (fun j=>(e j).val) i a rs _),
      ready.2.1.trans (combine (fun j=>(p j).val) i a rs _),
      ready.2.2.trans (combine Fin.val (e.symm i) a rs _)⟩

theorem fetch_value (e p : Order n) (order : List (Fin n)) (all : ∀j,j∈order) (i : Fin n)
    (b : Bank R) (target : b.reg (w .target)=i.val) :
    let f:=fetch.run (input e p order) b
    f.reg (w .rail)=(e i).val ∧ f.reg (w .copy)=(p i).val ∧ f.reg (w .inverse)=(e.symm i).val ∧
      f.out=b.out := by
  let rs:=order.map (rowAt e p)
  have actual:=eachRow_value _ lookupQuiet rs findRow (lookup_read _) b
  have spec:=find_fold e p order i (visible b) target
  change visible (fetch.run (input e p order) b)=_ at actual
  change (visible _).ext .rail=_ ∧ (visible _).ext .copy=_ ∧ (visible _).ext .inverse=_ ∧ (visible _).out=_
  rw [actual]
  exact ⟨by simpa only [if_pos (all _)] using spec.1,by simpa only [if_pos (all _)] using spec.2.1,
    by simpa only [if_pos (all _)] using spec.2.2,find_out ..⟩

end PhysicalPnp.RingTapeSchedule
