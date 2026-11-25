import PhysicalPnp.IncidenceBagColorSATEmit

/-! Costed compilation from the original bytes to a stored numerical edge
list. This indexed-work clock includes parsing and dense name lookup, one
array conversion per clause, layout allocation and appending actual edges. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Emit

open Std.Sat

def publicPart (n : ℕ) : Segment :=
  let key (u : Common n):= (commonNumber n u).val
  followed (atom [(key (anchor 0),key (anchor 1)),(key (anchor 0),key (anchor 2)),(key (anchor 1),key (anchor 2))])
    (series (fun i : Fin n=>atom [(key (vertex i 0),key (vertex i 1)),
      (key (vertex i 0),key (anchor 2)),(key (vertex i 1),key (anchor 2))]))

theorem public_edges (n : ℕ) :
    (publicPart n).edges=rename (fun u=>(commonNumber n u).val) (frame n) := by
  simp only [publicPart,followed,atom,series_edges,frame,rename_append,rename_blocks]
  rfl

theorem public_work (n : ℕ) : (publicPart n).work≤120*(n+1) := by
  let key (u : Common n):= (commonNumber n u).val
  let per:=fun i : Fin n=>atom [(key (vertex i 0),key (vertex i 1)),
    (key (vertex i 0),key (anchor 2)),(key (vertex i 1),key (anchor 2))]
  have b : (series per).work≤1+n*(97+2*3+3):=series_work per 97 3 (fun _=>⟨le_refl _,le_refl _⟩)
  change 97+(series per).work+2*3+3≤_
  omega

def packed (f : CNF (Fin n)) : Chunk :=
  let pre:=publicPart n
  let tail:=rows (3+n*2) f
  ⟨followed pre tail.toSegment,tail.next⟩

def numeric (B : Board) : Links ℕ := rename Fin.val B.edges

theorem packed_exact (f : CNF (Fin n)) :
    (packed f).next=(compile f).sites ∧ (packed f).edges=numeric (compile f) := by
  obtain ⟨end_,out⟩:=rows_exact f (3+n*2)
  refine ⟨end_,?_⟩
  change (publicPart n).edges++(rows (3+n*2) f).edges=rename Fin.val (rename (number n _) (allLinks f))
  rw [public_edges,out,rename_comp,allLinks,rename_append,rename_comp]
  congr 1
  congr 1
  funext u
  cases u <;> rfl

theorem packed_work (f : CNF (Fin n)) : (packed f).work≤400*(n+occurrences f+f.length+1) := by
  have p:=public_work n
  have r:=rows_work f (3+n*2)
  have count : (publicPart n).edges.length=3+3*n := by
    rw [public_edges,rename,List.length_map,frame,List.length_append,blocks_length _ 3 (fun _=>rfl)]
    change 3+n*3=_; omega
  change (publicPart n).work+(rows (3+n*2) f).work+2*(publicPart n).edges.length+3≤_
  omega

def run (x : Word) : Chunk :=
  let input:=ClauseLocalBlocks.parsePacked x
  let g:=match input.value with
    | none=>packed impossible
    | some p=>packed p.formula
  {g with work:=input.work+g.work+2}

theorem run_exact (x : Word) : (run x).next=(raw x).sites ∧ (run x).edges=numeric (raw x) := by
  cases got:SpectralRawFormula.parse x with
  | none=>simpa [run,ClauseLocalBlocks.parsePacked_value,raw,got] using packed_exact impossible
  | some p=>simpa [run,ClauseLocalBlocks.parsePacked_value,raw,got] using packed_exact p.formula

theorem run_work (x : Word) : (run x).work≤1000*(x.length+1)^3 := by
  have p:=ClauseLocalBlocks.parsePacked_work x
  have cube : x.length+1≤(x.length+1)^3:=by nlinarith [Nat.zero_le (x.length^2),Nat.zero_le (x.length^3)]
  cases got:SpectralRawFormula.parse x with
  | none=>
    have q:=packed_work impossible
    change (packed impossible).work≤800 at q
    simp only [run,ClauseLocalBlocks.parsePacked_value,got]
    omega
  | some z=>
    have q:=packed_work z.formula
    obtain ⟨a,b⟩:=SpectralRawFormula.parse_budget x z got
    simp only [occurrences] at q
    simp only [run,ClauseLocalBlocks.parsePacked_value,got]
    omega

end PhysicalPnp.IncidenceBag.Color.SAT.Emit
