import PhysicalPnp.ProjectionPadding
import PhysicalPnp.ProjectionPaddingReaders

/-! Evaluate the original shrinking light cone without materializing the padded
file. The first three bits are true, each padding pair is true then false,
and only the second bit in the five-bit trailer is true. -/
namespace PhysicalPnp.ProjectionPaddingCompactRead

open HistoryWriter.RecordCode (blank tokens)
open ProjectionPadding (header prepend record)
open private sample from PhysicalPnp.ProjectionPaddingReaders

private def headerBit (k j : ℕ) : Bool :=
  if j<3 then true else if j<3+2*k then decide ((j-3)%2=0) else decide (j=4+2*k)

private theorem blank_length (k : ℕ) : (blank k).length=2*k := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [HistoryWriter.RecordCode.blank_add,List.length_append,ih]; change _+2=_; omega

private theorem blank_at (k j : ℕ) (inside : j<2*k) :
    (blank k)[j]?=some (decide (j%2=0)) := by
  induction k generalizing j with
  | zero=>omega
  | succ k ih=>
    have h : blank (k+1)=true::false::blank k := by simp [blank,tokens,List.replicate_succ]
    rw [h]
    rcases j with _|j
    · rfl
    rcases j with _|j
    · rfl
    exact (ih j (by omega)).trans (by rw [show (j+1+1)%2=j%2 by omega])

private theorem trailer_at (j : ℕ) (h : j<5) :
    ([false,true,false,false,false] : Word)[j]?=some (decide (j=1)) := by
  interval_cases j <;> rfl

private theorem header_at (k j : ℕ) (inside : j<8+2*k) :
    (header k)[j]?=some (headerBit k j) := by
  unfold header headerBit
  rw [List.append_assoc]
  by_cases pre : j<3
  · rw [List.getElem?_append_left pre,if_pos pre]
    interval_cases j <;> rfl
  · rw [List.getElem?_append_right (show 3≤j by omega),if_neg pre]
    change (blank k++[false,true,false,false,false])[j-3]?=_
    by_cases mid : j<3+2*k
    · rw [List.getElem?_append_left (by rw [blank_length]; omega),if_pos mid]
      exact blank_at k _ (by omega)
    · rw [List.getElem?_append_right (by rw [blank_length]; omega),blank_length,if_neg mid,
        trailer_at _ (by omega)]
      by_cases atTrue : j=4+2*k
      · simp [atTrue]; omega
      · simp [atTrue,show j-3-2*k≠1 by omega]

private def data (k : ℕ) (suffix : Array Bool) (j : ℕ) : Option Bool :=
  if j<8+2*k then some (headerBit k j) else suffix[j-(8+2*k)]?

private theorem data_eq (k : ℕ) (x : Word) (j : ℕ) :
    data k x.toArray j=(prepend k x)[j]? := by
  unfold data prepend
  rw [List.getElem?_append,ProjectionPadding.header_length,List.getElem?_toArray]
  split
  · exact (header_at k j (by assumption)).symm
  · rfl

/-- A random-index lookup in the virtual native tape. Only the supplied
suffix is stored in the array. The delimiter follows its final bit. -/
def mark (k : ℕ) (suffix : Array Bool) (p : ℤ) : Mark :=
  if p<0 then .blank
  else if p.toNat=8+2*k+suffix.size then .delimiter
  else ((data k suffix p.toNat).map Mark.bit).getD .blank

theorem mark_eq (k : ℕ) (x : Word) (p : ℤ) :
    mark k x.toArray p=layout (prepend k x) [] p := by
  unfold mark layout
  split
  · rfl
  · simp only [List.map_nil,List.append_nil,List.size_toArray,data_eq,List.getElem?_append,
      List.length_map,List.getElem?_map]
    have size : (prepend k x).length=8+2*k+x.length := by simp [prepend]
    rw [←size]
    by_cases finish : p.toNat=(prepend k x).length
    · simp [finish]
    · rw [if_neg finish]
      by_cases inside : p.toNat<(prepend k x).length
      · rw [if_pos inside]
      · rw [if_neg inside,List.getElem?_eq_none (by omega)]
        have beyond : (prepend k x).length<p.toNat := by omega
        rw [List.getElem?_eq_none (by simp; omega)]
        rfl

private def window (M : Machine) (k : ℕ) (x : Word) (t : ℕ) : Bool × ℕ :=
  let D:=M.device
  let suffix:=x.toArray
  let initial (p : ℤ):=D.load (decide (p=0)) (mark k suffix p)
  let (row,calls):=contract D.tick t (segment initial (0-(t:ℤ)) (2*t+1))
  ((row.head?.map D.read).getD false,calls)

private theorem window_eq (M : Machine) (k : ℕ) (x : Word) (t : ℕ) :
    window M k x t=sample M (prepend k x) t := by
  unfold window sample
  simp only [mark_eq]
  rfl

/-- Compute the full file length numerically to set the same deadline as the
ordinary reader. Only its initial window is expanded for the actual ticks. -/
def report (i d : ℕ) (x : Word) : Bool × ℕ :=
  let e:=OraclePhysical.Catalog.entry i
  let n:=x.length
  let k:=(n+2)^d
  let t:=OraclePhysical.Catalog.ticks e.2.2 (8+2*k+n)
  window (ProjectionPaddingReaders.ordinary e.1) k x (t+t+1)

def read (i d : ℕ) (x : Word) : Bool := (report i d x).1

theorem report_eq (i d : ℕ) (x : Word) :
    report i d x=ProjectionPaddingReaders.report i (record d x) := by
  unfold report ProjectionPaddingReaders.report
  rw [ProjectionPadding.record_length,window_eq]
  rfl

theorem read_eq (i d : ℕ) (x : Word) :
    read i d x=ProjectionPaddingReaders.reader i (record d x) :=
  congrArg Prod.fst (report_eq i d x)

theorem local_work (i d : ℕ) (x : Word) :
    (report i d x).2=(ProjectionPaddingReaders.horizon i (8+2*(x.length+2)^d+x.length))^2 := by
  rw [report_eq,ProjectionPaddingReaders.local_work,ProjectionPadding.record_length]

end PhysicalPnp.ProjectionPaddingCompactRead
