import PhysicalPnp.WiringTripleRouting
import Mathlib.Tactic.Linarith

/-! Indexed work for comparing identifier digits, filtering occurrences,
applying an adjacent-swap cycle, and materializing output vectors. -/
namespace PhysicalPnp.WiringTripleRouting.Work

structure Meter (α : Type) where
  value : α
  work : ℕ

/-- At each common digit inspect both bits and advance once. -/
def bits : Word→Word→Meter Bool
  | [],[] => ⟨true,1⟩
  | [],_::_ | _::_,[] => ⟨false,1⟩
  | a::as,b::bs => if a=b then
      let next := bits as bs
      ⟨next.value,next.work+3⟩
    else ⟨false,3⟩

theorem bits_ok (a b : Word) : (bits a b).value=decide (a=b) := by
  induction a generalizing b with
  | nil => cases b <;> simp [bits]
  | cons a as ih =>
    cases b with
    | nil => rfl
    | cons b bs => by_cases h:a=b <;> simp [bits,h,ih]

theorem bits_work (a b : Word) : (bits a b).work≤3*a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [bits]
  | cons a as ih =>
    cases b with
    | nil => simp [bits]
    | cons b bs =>
      have step := ih bs
      by_cases h:a=b <;> simp [bits,h] <;> omega

private theorem bits_restore (v : ℕ) : v.bits.foldr Nat.bit 0=v := by
  induction v using Nat.binaryRec' with
  | z => simp
  | f b n hn ih => simp [Nat.bits_append_bit n b hn,ih]

/-- The quadratic digit charge also allows copying an entire remaining numeral
at every right shift when unpacking the two names. -/
def numeric (a b : ℕ) : Meter Bool :=
  let x := a.bits
  let y := b.bits
  let test := bits x y
  ⟨test.value,test.work+(x.length+1)^2+(y.length+1)^2+2⟩

theorem numeric_ok (a b : ℕ) : (numeric a b).value=decide (a=b) := by
  simp only [numeric,bits_ok]
  have eq : a.bits=b.bits ↔ a=b :=
    ⟨fun h => by simpa only [bits_restore] using congrArg (fun z:Word=>z.foldr Nat.bit 0) h,
     fun h=>congrArg Nat.bits h⟩
  simp [eq]

theorem numeric_work (a b B : ℕ) (ha:a.size≤B) (hb:b.size≤B) :
    (numeric a b).work≤8*(B+1)^2 := by
  have h := bits_work a.bits b.bits
  simp only [Nat.size_eq_bits_len] at h
  simp only [numeric,Nat.size_eq_bits_len]
  have aa : (a.size+1)^2≤(B+1)^2 := Nat.pow_le_pow_left (by omega) _
  have bb : (b.size+1)^2≤(B+1)^2 := Nat.pow_le_pow_left (by omega) _
  nlinarith

/-- Inspect one identifier and optionally retain its dense occurrence address. -/
def select (cmp : V→V→Meter Bool) (name : I→V) (v : V) : List I→Meter (List I)
  | []=>⟨[],1⟩
  | o::os=>
    let t := cmp (name o) v
    let r := select cmp name v os
    ⟨if t.value then o::r.value else r.value, t.work+r.work+4⟩

theorem select_value [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct:∀u v,(cmp u v).value=decide (u=v)) (name : I→V) (v : V) (os : List I) :
    (select cmp name v os).value=os.filter (fun o=>decide (name o=v)) := by
  induction os with
  | nil=>rfl
  | cons o os ih=>simp [select,correct,ih,List.filter_cons]

theorem select_work (cmp : V→V→Meter Bool) (name : I→V) (v : V) (os : List I) (U : ℕ)
    (bound : ∀o∈os,(cmp (name o) v).work≤U) :
    (select cmp name v os).work≤(U+4)*os.length+1 := by
  induction os with
  | nil=>simp [select]
  | cons o os ih=>
    have h := ih (fun i hi=>bound i (.tail _ hi))
    have t := bound o (.head _)
    simp only [select,List.length_cons,Nat.mul_succ]
    omega

/-- Forward propagation applies the tail permutation first; the inverse applies
the first swap first. A swap inspects at most two pairs of dense indices. -/
def walk [DecidableEq I] (rev : Bool) : List I→I→Meter I
  | [],i | [_],i => ⟨i,1⟩
  | a::b::bs,i =>
    if rev then
      let t := walk true (b::bs) (Equiv.swap a b i)
      ⟨t.value,t.work+8⟩
    else
      let t := walk false (b::bs) i
      ⟨Equiv.swap a b t.value,t.work+8⟩

theorem walk_value [DecidableEq I] (rev : Bool) (os : List I) (i : I) :
    (walk rev os i).value=if rev then os.formPerm.symm i else os.formPerm i := by
  induction os generalizing rev i with
  | nil=>cases rev <;> rfl
  | cons a os ih=>
    cases os with
    | nil=>cases rev <;> rfl
    | cons b bs=>
      cases rev
      · change Equiv.swap a b (walk false (b::bs) i).value=_
        rw [ih false i]
        rfl
      · change (walk true (b::bs) (Equiv.swap a b i)).value=_
        rw [ih true (Equiv.swap a b i)]
        rfl

theorem walk_work [DecidableEq I] (rev : Bool) (os : List I) (i : I) :
    (walk rev os i).work≤8*os.length+1 := by
  induction os generalizing rev i with
  | nil=>simp [walk]
  | cons a os ih=>
    cases os with
    | nil=>simp [walk]
    | cons b bs=>
      cases rev
      · have h := ih false i
        simp [walk] at *
        omega
      · have h := ih true (Equiv.swap a b i)
        simp [walk] at *
        omega

/-- Compute both keys from the dense table; no loop over the identifier range. -/
def neighbor (cmp : V→V→Meter Bool) (name : Occ m→V) (os : List (Occ m))
    (rev : Bool) (o : Occ m) : Meter (Occ m) :=
  let f := select cmp name (name o) os
  let p := walk rev f.value o
  ⟨p.value,f.work+p.work+3⟩

theorem neighbor_value [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (name : Occ m→V) (rev : Bool) (o : Occ m) :
    (neighbor cmp name (occurrences m) rev o).value =
      if rev then (next name).symm o else next name o := by
  simp only [neighbor,walk_value,select_value cmp correct]
  rfl

theorem neighbor_work [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (name : Occ m→V) (rev : Bool) (o : Occ m)
    (U : ℕ) (bound : ∀s t,(cmp (name s) (name t)).work≤U) :
    (neighbor cmp name (occurrences m) rev o).work≤(U+12)*(m*3)+5 := by
  have a := select_work cmp name (name o) (occurrences m) U (fun s _=>bound s o)
  have b := walk_work rev (select cmp name (name o) (occurrences m)).value o
  rw [select_value cmp correct] at b
  have len := List.length_filter_le (fun s=>decide (name s=name o)) (occurrences m)
  rw [occurrence_count] at a len
  simp only [neighbor,select_value cmp correct]
  rw [Nat.add_mul] at a ⊢
  omega

/-- Eagerly evaluate each coordinate once, then recover the value vector and
sum the recorded charges from that same vector. -/
def gather (n : ℕ) (f : Fin n→Meter I) : Meter (Vector I n) :=
  let samples := Vector.ofFn f
  ⟨samples.map Meter.value,(∑i:Fin n,(samples.get i).work)+6*n+1⟩

theorem gather_value (f : Fin n→Meter I) (i : Fin n) : ((gather n f).value).get i=(f i).value := by
  simp [gather,Vector.get]

theorem gather_work (f : Fin n→Meter I) (U : ℕ) (bound : ∀i,(f i).work≤U) :
    (gather n f).work≤n*(U+6)+1 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ)=>bound i)
  simp [gather,Vector.get,Nat.mul_add] at *
  omega

end PhysicalPnp.WiringTripleRouting.Work
