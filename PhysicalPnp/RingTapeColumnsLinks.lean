import PhysicalPnp.RingTapeColumnsFields

/-! Count the field records, then write the nine link triples for each
occurrence. The inner tape search implements the cyclic neighbor in the
same original word. The proof is uniform in the list of port names. -/
namespace PhysicalPnp.RingTapeColumns
set_option maxRecDepth 4096
open HistoryWriter HistoryWriter.Stream RingTape
open RingTapeOrbit (Reg outer lookup)
open RingTapeOrbitMath (seek nextKey)

private theorem seek_inside (ks : List ℕ) (j : ℕ) (test : ℕ→ℕ→Bool) {v : ℕ}
    (h : seek ks j test=some v) : v<j+ks.length := by
  induction ks generalizing j with
  | nil => simp [seek] at h
  | cons a ks ih =>
    simp only [seek] at h
    split at h
    · simp_all
    · have tail := ih (j+1) h
      simp only [List.length_cons]
      omega

theorem nextKey_bound (ks : List ℕ) (o k : ℕ) : nextKey ks o k≤ks.length := by
  unfold nextKey
  cases a : seek ks 0 (fun j v=>decide (o<j ∧ v=k)) with
  | some u => simpa using (Nat.le_of_lt (seek_inside _ _ _ a))
  | none =>
    cases b : seek ks 0 (fun _ v=>decide (v=k)) with
    | some u => simpa using (Nat.le_of_lt (seek_inside _ _ _ b))
    | none => simp [b]

def census : Program Reg := seq (outer.each skip (by decide)) (clone .outerIndex .count (by decide))

private theorem count_walk (ks : List ℕ) (w : Word) (p j : ℕ) (b : Bank Reg) :
    let t := outer.walk skip w p j ks b
    t.reg .outerIndex=j+ks.length ∧ t.out=b.out := by
  induction ks generalizing p j b with
  | nil => simp [Fields.walk]
  | cons a ks ih =>
    simpa only [Fields.walk,List.length_cons,skip,Fields.out_at,show j+(ks.length+1)=j+1+ks.length by omega]
      using ih (p+a+1) (j+1) (outer.bind b (p+a) a j)

theorem census_value (ks : List ℕ) (b : Bank Reg) :
    let t := census.run (keys ks) b
    t.reg .count=ks.length ∧ t.out=b.out := by
  have eqn := outer.each_keys (skip : Program Reg) (by decide) (by decide) ks b
  have read := count_walk ks (keys ks) 0 0 b
  simp only [Nat.zero_add] at read
  simp only [census,seq,clone,eqn,Stream.set,Function.update_self,read.1,read.2,
    Nat.min_eq_left (RingTapeOrbit.length_le_keys ks),and_self]

def linkBlock : Program Reg := seq lookup (emitFields linkFields)

theorem seq_run {R : Type} [DecidableEq R] (first second : Program R) (w : Word) (b : Bank R) :
    (seq first second).run w b=second.run w (first.run w b) := rfl

private theorem blockSafe {r : Reg} (l : r∉lookup.changed) (s : r≠.scratch) : r∉linkBlock.changed := by
  simp only [linkBlock,seq,List.mem_append,not_or]
  exact ⟨l,emitFields_safe _ s⟩

def linkPass := outer.each linkBlock (blockSafe (by decide) (by decide))

theorem linkBlock_out (ks : List ℕ) (b : Bank Reg) (count : b.reg .count=ks.length)
    (ord : b.reg .outerIndex≤ks.length) :
    (linkBlock.run (keys ks) b).out=b.out++rendering linkFields ks.length
      (b.reg .outerIndex) (nextKey ks (b.reg .outerIndex) (b.reg .outerKey)) := by
  let s := lookup.run (keys ks) b
  have next := RingTapeOrbit.lookup_value ks b
  have countS : s.reg .count=ks.length := (lookup.keeps _ _ _ (by decide)).trans count
  have ordS : s.reg .outerIndex=b.reg .outerIndex := lookup.keeps _ _ _ (by decide)
  have answer : s.reg .answer=nextKey ks (b.reg .outerIndex) (b.reg .outerKey) := next.1
  have room := RingTapeOrbit.length_le_keys ks
  rw [linkBlock,seq_run,emitFields_out]
  rw [show s.out=b.out from next.2]
  dsimp only [s] at countS ordS answer
  simp only [clipped,countS,ordS,answer,Nat.min_eq_right room,Nat.min_eq_right (ord.trans room),
    Nat.min_eq_right ((nextKey_bound _ _ _).trans room)]

def linksAt (all : List ℕ) (j : ℕ) : List ℕ → Word
  | [] => []
  | k::ks => rendering linkFields all.length j (nextKey all j k) ++ linksAt all (j+1) ks

private theorem link_walk (ks : List ℕ) (rest : List ℕ) (p j : ℕ) (b : Bank Reg)
    (count : b.reg .count=ks.length) (room : j+rest.length≤ks.length) :
    (outer.walk linkBlock (keys ks) p j rest b).out=b.out++linksAt ks j rest := by
  induction rest generalizing p j b with
  | nil => simp [Fields.walk,linksAt]
  | cons k rest ih =>
    let here := outer.bind b (p+k) k j
    let t := linkBlock.run (keys ks) here
    have cnt : here.reg .count=ks.length := by simpa [here] using count
    have newCount : t.reg .count=ks.length := (linkBlock.keeps _ _ _ (blockSafe (by decide) (by decide))).trans cnt
    have one := linkBlock_out ks here cnt (by simp [here];simp only [List.length_cons] at room;omega)
    have tail := ih (p+k+1) (j+1) t newCount (by simp only [List.length_cons] at room;omega)
    rw [Fields.walk,tail,show t.out=_ from one]
    simp [here,linksAt,List.append_assoc]

theorem linkPass_out (ks : List ℕ) (b : Bank Reg) (count : b.reg .count=ks.length) :
    (linkPass.run (keys ks) b).out=b.out++linksAt ks 0 ks := by
  unfold linkPass
  rw [outer.each_keys _ _ (blockSafe (by decide) (by decide))]
  exact link_walk _ _ 0 0 b count (by simp)

end PhysicalPnp.RingTapeColumns
