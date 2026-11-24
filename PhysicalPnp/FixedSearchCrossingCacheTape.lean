import PhysicalPnp.FixedSearchCrossingBound

/-! A cache on the native tape follows the delimiter at the end of the
entire raw file. Splicing selects the right donor's entire cache.
A bit jointly prepared from both names gives the verdict directly to
a reader walking from the origin. -/
namespace PhysicalPnp.FixedSearch.Crossing.CacheTape

open Files (Payload file cuts)

private theorem shared_cache (x y cache : Word) (len : x.length=y.length) (i : ℤ)
    (empty : layout x [] i=layout y [] i) : layout x cache i=layout y cache i := by
  by_cases neg : i<0
  · simp [layout,neg]
  by_cases west : i.toNat<x.length
  · have hx : i.toNat<(x.map Mark.bit).length := by simpa using west
    have hy : i.toNat<(y.map Mark.bit).length := by simpa [←len] using west
    simpa only [layout,neg,if_false,List.append_assoc,List.getElem?_append_left hx,
      List.getElem?_append_left hy] using empty
  · have hx : (x.map Mark.bit).length≤i.toNat := by simpa using Nat.le_of_not_lt west
    have hy : (y.map Mark.bit).length≤i.toNat := by simpa [←len] using Nat.le_of_not_lt west
    simp only [layout,neg,if_false,List.append_assoc,List.getElem?_append_right hx,
      List.getElem?_append_right hy,List.length_map,len]

private theorem before_delimiter (x leftCache rightCache : Word) (i : ℤ) (west : i<x.length) :
    layout x leftCache i=layout x rightCache i := by
  by_cases neg : i<0
  · simp [layout,neg]
  · have before : i.toNat<(x.map Mark.bit).length := by simp; omega
    simp only [layout,neg,if_false,List.append_assoc,List.getElem?_append_left before]

theorem cached_splice_right (M : Machine) (a b : Payload n) (leftCache rightCache : Word)
    (k : ℤ) (hk : k∈cuts n) :
    splice M k (side k 0) (M.initial (file a a) leftCache) (M.initial (file b b) rightCache)=
      M.initial (file a b) rightCache := by
  have gap := Finset.mem_Ico.mp hk
  have west : side k 0=false := decide_eq_false (by omega)
  simp only [west,splice,Machine.initial,Machine.Config.mk.injEq,true_and]
  funext i
  by_cases h : i<k
  · simp only [side,not_le.mpr h,decide_false,if_true,Sum.inl.injEq]
    have inside : i<(file a a).length := by rw [Files.file_length]; push_cast; omega
    exact (before_delimiter _ _ rightCache i inside).trans
      (shared_cache _ _ _ (by simp only [Files.file_length]) i (Files.before a b k hk i h).symm)
  · have east := not_lt.mp h
    simp only [side,east,decide_true,Bool.true_eq_false,if_false,Sum.inl.injEq]
    exact shared_cache _ _ rightCache (by simp only [Files.file_length]) i (Files.after a b k hk i east).symm

theorem cached_splice (M : Machine) (a b : Payload n) (cache : Word) (k : ℤ) (hk : k∈cuts n) :
    splice M k (side k 0) (M.initial (file a a) cache) (M.initial (file b b) cache)=
      M.initial (file a b) cache :=
  cached_splice_right M a b cache cache k hk

/-- Two live states and no work symbols. Scan over the file, cross its
delimiter, then return the first supplied bit (or false on a blank). -/
def reader : Machine where
  extraStates := 1
  workSymbols := 0
  transition q s :=
    let next : Direction × Control 1 :=
      if q=0 then
        (.right, if s=.inl .delimiter then .live 1 else .live 0)
      else
        (.stay,.halt (s=.inl (.bit true)))
    ⟨next.1,next.2,s⟩

private theorem scanned (x w : Word) (t : ℕ) (ht : t≤x.length) :
    reader.run (reader.initial x w) t=⟨(t:ℤ),.live 0,(reader.initial x w).tape⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have inside : t<x.length := by omega
    have pre : t<(x.map Mark.bit).length := by simp; omega
    have atHead : layout x w (t:ℤ)=.bit x[t] := by
      simp [layout,List.append_assoc,List.getElem?_append_left pre,List.getElem?_eq_getElem inside]
    rw [Machine.run,ih (by omega)]
    simp [Machine.step,Machine.action,reader,Machine.initial,atHead,Direction.offset]

private theorem past_file (x w : Word) :
    reader.run (reader.initial x w) (x.length+1)=⟨(x.length:ℤ)+1,.live 1,(reader.initial x w).tape⟩ := by
  have delim : layout x w (x.length:ℤ)=.delimiter := by
    simp [layout,List.append_assoc,List.getElem?_append_right (show (x.map Mark.bit).length≤x.length by simp)]
  rw [Machine.run,scanned x w x.length (le_refl _)]
  simp [Machine.step,Machine.action,reader,Machine.initial,delim,Direction.offset]

theorem read_cache (x : Word) (bit : Bool) (tail : Word) :
    (reader.run (reader.initial x (bit::tail)) (x.length+2)).control=.halt bit := by
  have suffix : (x.map Mark.bit).length≤x.length+1 := by simp
  have atHead : layout x (bit::tail) ((x.length:ℤ)+1)=.bit bit := by
    simp [layout,show ¬(x.length:ℤ)+1<0 by omega,List.append_assoc,List.getElem?_append_right suffix,
      show ((x.length:ℤ)+1).toNat=x.length+1 by omega]
  rw [Machine.run,past_file]
  cases bit <;> simp [Machine.step,Machine.action,reader,Machine.initial,atHead]

theorem halts_iff (x : Word) (bit : Bool) (tail : Word) (t : ℕ) (out : Bool) :
    (reader.run (reader.initial x (bit::tail)) t).control=.halt out ↔ x.length+2≤t ∧ out=bit := by
  constructor
  · intro hit
    refine ⟨?_,reader.halt_unique _ hit (read_cache x bit tail)⟩
    by_contra! early
    by_cases small : t≤x.length
    · rw [scanned x _ t small] at hit
      contradiction
    · have last : t=x.length+1 := by omega
      rw [last,past_file] at hit
      contradiction
  · rintro ⟨late,rfl⟩
    exact reader.halt_persists _ late (read_cache x out tail)

/-- The reported bit is handed to the native reader after preparation
from both names. The displayed running time charges the entire read. -/
theorem jointly_prepared (a b : Payload n) :
    (reader.run (reader.initial (file a b) [decide (a≠b)]) ((file a b).length+2)).control=
      .halt (HistoryCNF.binarySATLanguage (file a b)) := by
  rw [Files.sat]
  exact read_cache _ _ []

end PhysicalPnp.FixedSearch.Crossing.CacheTape
