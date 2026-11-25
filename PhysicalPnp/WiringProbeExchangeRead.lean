import PhysicalPnp.WiringProbeExchange
import PhysicalPnp.WiringNineReader

/-! An arbitrary trial assigns a ring value to each numerical input name.
The instrument sums weighted discrepancies. Equal weights on the two
exchanged rows erase the change for every possible trial. -/
namespace PhysicalPnp.WiringProbeExchange

open SharingCircle (rot data Site Triple Order)
open WiringCrossingDefect.Reader (parse formula_eq)
open WiringNineReader (windows canonical)

variable {R : Type*} [CommRing R]

def score [Fintype ι] (rail dest : ι → ι) (weight trial : ι → R) : R :=
  ∑ i, weight i*(1-(trial i+trial (rail i)+trial (dest i)))

/-- Changing two destinations changes precisely two terms of the sum. -/
theorem exchange_delta [Fintype ι] [DecidableEq ι] (rail dest : ι → ι) (weight trial : ι → R)
    {a b : ι} (different : a≠b) :
    score rail (dest ∘ Equiv.swap a b) weight trial - score rail dest weight trial =
      (weight a-weight b)*(trial (dest a)-trial (dest b)) := by
  have term (k : ι) :
      weight k*(1-(trial k+trial (rail k)+trial (dest (Equiv.swap a b k)))) -
        weight k*(1-(trial k+trial (rail k)+trial (dest k))) =
        (if k=a then weight a*(trial (dest a)-trial (dest b)) else 0) +
        (if k=b then weight b*(trial (dest b)-trial (dest a)) else 0) := by
    by_cases ha : k=a
    · subst k
      simp [different]
      ring
    by_cases hb : k=b
    · subst k
      simp [different.symm]
      ring
    simp [ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]
  simp only [score,←Finset.sum_sub_distrib,Function.comp_apply,term,Finset.sum_add_distrib]
  simp
  ring

/-- The raw parser verifies the station layout before applying the supplied
row weights and trial values to the reduced junctions. -/
def reply (weight : ℕ → R) (w : Word) (trial : ℕ → R) : Option R :=
  ((HistoryCNF.parse w).bind WiringCrossingDefect.Reader.parse).map fun ss =>
    ((windows ss).zipIdx.map (fun (t,i) => weight i*(1-(trial t.a+trial t.b+trial t.c)))).sum

theorem reply_named (rail dest : Order n) (f : Site n ↪ ℕ) (weight trial : ℕ → R)
    {w : Word} (parsed : HistoryCNF.parse w=some ((SharingCircle.formula rail dest).relabel f)) :
    reply weight w trial=some (score rail dest (fun i => weight i.val) (fun i => trial (f (data i)))) := by
  simp [reply,parsed,formula_eq,WiringNineReader.windows_tab,WiringNineReader.zip_tab,List.sum_ofFn,score]

def key (i : Fin 12) : ℕ := canonical 12 (data i)

private theorem parsed (b : Bool) : HistoryCNF.parse (file b)=some
    ((SharingCircle.formula (rot 12) (wiring b)).relabel (canonical 12)) := by
  simp only [file,SharingCircle.word,HistoryCNF.parse_serialize,SharingCircle.coded,Std.Sat.CNF.relabel_relabel]
  rfl

theorem reply_file (b : Bool) (weight trial : ℕ → R) :
    reply weight (file b) trial=some (score (rot 12) (wiring b) (fun i => weight i.val)
      (fun i => trial (key i))) :=
  reply_named _ _ _ _ _ (parsed b)

private theorem file_delta (weight trial : ℕ → R) :
    score (rot 12) (wiring true) (fun i => weight i.val) (fun i => trial (key i)) -
      score (rot 12) (wiring false) (fun i => weight i.val) (fun i => trial (key i)) =
      (weight 0-weight 10)*(trial (key 2)-trial (key 3)) :=
  exchange_delta (rot 12) (wiring false) (fun i => weight i.val) (fun i => trial (key i))
    (a:=0) (b:=10) (by decide)

/-- If the weights differ, setting just data wire 2 to one separates the
files. If they agree, even the complete function of all trials is identical. -/
theorem response_iff (weight : ℕ → R) :
    reply weight (file true)=reply weight (file false) ↔ weight 0=weight 10 := by
  constructor
  · intro common
    let probe (v : ℕ) : R := if v=key 2 then 1 else 0
    have h := congrFun common probe
    rw [reply_file,reply_file,Option.some.injEq] at h
    have diff := file_delta weight probe
    rw [h,sub_self] at diff
    apply sub_eq_zero.mp
    simpa [probe,show key 3≠key 2 by decide] using diff.symm
  · intro same
    funext trial
    rw [reply_file,reply_file,Option.some.injEq]
    apply sub_eq_zero.mp
    rw [file_delta,same,sub_self,zero_mul]

def nineWeights (i : ℕ) : ZMod 9 := WiringNinePhase.weight (i : Fin 6)

theorem all_nine_probes : reply nineWeights (file true)=reply nineWeights (file false) :=
  (response_iff _).mpr (by decide)

theorem standard_port (b : Bool) : WiringNineReader.port_code (file b)=some 0 := by
  apply (WiringNineReader.port_named (m:=2) (wiring b) (canonical 12) (file b) (parsed b)).trans
  cases b <;> decide

/-- The argument grants the decoder the response to every numerical trial at once. -/
theorem no_decoder : ¬ ∃ decode : ((ℕ → ZMod 9) → Option (ZMod 9)) → Bool,
    ∀ w, HistoryCNF.BinarySAT w ↔ decode (reply nineWeights w)=true := by
  rintro ⟨decode,correct⟩
  have yes := (correct (file true)).mp ((file_iff true).mpr rfl)
  rw [all_nine_probes] at yes
  exact Bool.noConfusion ((file_iff false).mp ((correct (file false)).mpr yes))

end PhysicalPnp.WiringProbeExchange
