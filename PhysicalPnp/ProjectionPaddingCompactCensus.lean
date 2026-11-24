import PhysicalPnp.ProjectionPaddingCensus
import PhysicalPnp.ProjectionPaddingCompactRead

/-! Replay exactly the same first-error census with a compact description
of each physical file. An optional local-radius budget can defer a stage.
It never skips an earlier expensive source in favor of a later one. -/
namespace PhysicalPnp.ProjectionPadding.CompactCensus

open private firstHit degree fails output from PhysicalPnp.ProjectionPaddingCensus
open OracleCantorCode (unrank)
open ProjectionPaddingReaders (reader horizon)

structure Record where
  exponent : ℕ
  source : Word
  deriving Repr, DecidableEq

def Record.file (r : Record) : Word := record r.exponent r.source
def Record.size (r : Record) := 8+2*(r.source.length+2)^r.exponent+r.source.length
@[simp] theorem Record.file_length (r : Record) : r.file.length=r.size := record_length ..

private def scan (p : ℕ → Option Bool) : ℕ → Option (Option ℕ)
  | 0 => some none
  | b+1 => do
    let older ← scan p b
    match older with
    | some j => return some j
    | none =>
      let hit ← p b
      return if hit then some b else none

private theorem scan_exact (p : ℕ → Bool) (b : ℕ) :
    scan (fun j => some (p j)) b = some (firstHit p b) := by
  induction b with
  | zero => rfl
  | succ b ih => cases prev : firstHit p b <;> simp [scan,ih,prev,firstHit]

private theorem scan_sound {p : ℕ → Option Bool} {f : ℕ → Bool} (agrees : ∀ j v, p j=some v → v=f j)
    {b : ℕ} {o : Option ℕ} (yes : scan p b=some o) : o=firstHit f b := by
  induction b generalizing o with
  | zero => simpa [scan,firstHit] using (Option.some.inj yes).symm
  | succ b ih =>
    cases prev : scan p b with
    | none => simp [scan,prev] at yes
    | some old =>
      have same := ih prev
      cases old with
      | some j => simpa [scan,prev,firstHit,←same] using yes.symm
      | none =>
        cases found : p b with
        | none => simp [scan,prev,found] at yes
        | some bit =>
          have eq := agrees b bit found
          cases bit <;> simp [scan,prev,found,firstHit,←same,←eq] at yes ⊢ <;> exact yes.symm

/-- The native logarithm reads the binary length of a large virtual address
without recursing once per bit on the Lean interpreter stack. -/
def wireBits (n : ℕ) := if n=0 then 0 else n.log2+1

theorem wireBits_eq (n : ℕ) : wireBits n=n.size := by
  by_cases zero : n=0
  · simp [wireBits,zero]
  · rw [wireBits,if_neg zero]
    exact Nat.le_antisymm (Nat.lt_size.mpr (Nat.log2_self_le zero)) (Nat.size_le.mpr Nat.lt_log2_self)

private def ticket (i prior j : ℕ) : Record := ⟨max (i+1) (wireBits prior),unrank j⟩
private def allowed (limit : Option ℕ) (h : ℕ) := limit.elim true (fun cap => decide (h≤cap))

private def query (limit : Option ℕ) (i prior j : ℕ) : Option Bool :=
  let r:=ticket i prior j
  if allowed limit (horizon i.unpair.1 r.size) then
    some (ProjectionPaddingCompactRead.read i.unpair.1 r.exponent r.source != HistoryCNF.binarySATLanguage r.source)
  else none

private theorem query_sound (limit : Option ℕ) (i prior j : ℕ) (b : Bool) (hit : query limit i prior j=some b) :
    b=fails reader i prior j := by
  dsimp only [query] at hit
  split at hit
  · simpa only [ProjectionPaddingCompactRead.read_eq,ticket,wireBits_eq,degree,output,fails,Option.some.injEq] using hit.symm
  · contradiction

private def step (limit : Option ℕ) (b i prior : ℕ) : Option (Option Record) :=
  (scan (query limit i prior) b).map (Option.map (ticket i prior))

private theorem step_sound {limit : Option ℕ} {b i prior : ℕ} {o : Option Record} (ok : step limit b i prior=some o) :
    o.map Record.file=Census.next? reader b i prior := by
  obtain ⟨j,found,rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [Census.next?,←scan_sound (query_sound limit i prior) found]
  cases j <;> simp [Record.file,ticket,wireBits_eq,degree,output]

private theorem step_total (b i prior : ℕ) : ∃ o, step none b i prior=some o := by
  have all : query none i prior=fun j => some (fails reader i prior j) := by
    funext j
    simp [query,allowed,ProjectionPaddingCompactRead.read_eq,ticket,wireBits_eq,degree,fails,output]
  exact ⟨_,by rw [step,all,scan_exact]; rfl⟩

/-- The outer none means the next physical cone exceeds the supplied cap.
The inner none means the bounded source list has been exhausted. -/
def probe (limit : Option ℕ) (bound : ℕ) : ℕ → Option (Option Record)
  | 0 => step limit bound 0 0
  | i+1 => do
    let prior ← probe limit bound i
    match prior with
    | none => return none
    | some r => step limit bound (i+1) r.size

theorem probe_sound {limit : Option ℕ} {bound stage : ℕ} {o : Option Record}
    (ok : probe limit bound stage=some o) : o.map Record.file=Census.sample reader bound stage := by
  induction stage generalizing o with
  | zero => exact step_sound ok
  | succ i ih =>
    cases prev : probe limit bound i with
    | none => simp [probe,prev] at ok
    | some old =>
      have agree := ih prev
      cases old with
      | none =>
        have missing : o=none := by simpa [probe,prev] using ok.symm
        simp [Census.sample,←agree,missing]
      | some r =>
        apply (step_sound (show step limit bound (i+1) r.size=some o by simpa [probe,prev] using ok)).trans
        simp [Census.sample,←agree]

private theorem uncapped (bound stage : ℕ) : ∃ o, probe none bound stage=some o := by
  induction stage with
  | zero => exact step_total _ _ _
  | succ i ih =>
    obtain ⟨old,prev⟩ := ih
    cases old with
    | none => exact ⟨none,by simp [probe,prev]⟩
    | some r =>
      obtain ⟨o,ok⟩ := step_total bound (i+1) r.size
      exact ⟨o,by simp [probe,prev,ok]⟩

def exactSample (bound stage : ℕ) : Option Record := (probe none bound stage).join

theorem exact_file (bound stage : ℕ) :
    (exactSample bound stage).map Record.file=Census.sample reader bound stage := by
  obtain ⟨o,done⟩ := uncapped bound stage
  simpa [exactSample,done] using probe_sound done

end PhysicalPnp.ProjectionPadding.CompactCensus
