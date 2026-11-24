import PhysicalPnp.ClauseThermalHiddenTripleQuery
import PhysicalPnp.UniqueProbeSharp
import PhysicalPnp.ClauseTriplePins

/-! Exact upper protocols for deciding the hidden-triple SAT promise.
An all-false measurement on a particular triple changes by one precisely
when that triple carries the satisfiable parity formula. A fair three-way
seed attains both the optimal expected no cost and optimal worst-case cap. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple

open UniqueProbeTranscript (Tree Mixture scan scan_no scan_result scan_cost)
open ClauseTriplePins (Position positions)

def probe (T : Triple n) : Query n := ⟨ports T,fun _=>false,(ports_card T).le⟩

def detect (T : Triple n) (r : ℚ) := decide (baseline (ports T) (fun _=>false)+1/2 ≤ r)

def label (u : Position n 3) : Triple n := ⟨u.val,Finset.mem_powersetCard_univ.mpr u.property⟩
def labels (n : ℕ) := (positions n 3).map label

theorem labels_length (n : ℕ) : (labels n).length=n.choose 3 := by simp [labels]

theorem labels_full (T : Triple n) : T∈labels n :=
  List.mem_map.mpr ⟨⟨T.val,Finset.mem_powersetCard_univ.mp T.property⟩,ClauseTriplePins.mem_positions _,rfl⟩

theorem labels_nodup (n : ℕ) : (labels n).Nodup :=
  (ClauseTriplePins.positions_nodup n 3).map (fun _ _ h=>Subtype.ext (congrArg (fun v : Triple n=>v.val) h))

theorem measure_at (i j : Triple n) : measure i true (probe j)=
    baseline (ports j) (fun _=>false)+(if j=i then 1 else 0) := by
  by_cases eq : j=i
  · subst j
    simpa [measure,probe] using yes_read_at i
  · have miss : ¬ports i⊆ports j := by
      intro inside
      exact eq (ports_injective (Finset.eq_of_subset_of_card_le inside (by rw [ports_card,ports_card]))).symm
    simpa [eq,measure,probe] using yes_read_of_missing i (ports j) (fun _=>false) miss

private theorem negative (ref j : Triple n) : detect j (measure ref false (probe j))=false := by
  simp [detect,measure,probe,no_read]

private theorem positive (i j : Triple n) : detect j (measure i true (probe j))=decide (j=i) := by
  rw [measure_at]
  by_cases eq : j=i <;> norm_num [detect,eq]

def reader (n : ℕ) := scan probe detect (labels n)

theorem reader_decides (n : ℕ) : Decides (reader n) := by
  intro T b
  rw [verdict]
  cases b with
  | false=>exact (scan_no probe detect (labels n) _ (negative T)).1
  | true=>simpa [labels_full T] using scan_result probe detect (labels n) (fun i=>measure i true) positive T

theorem reader_cost (ref : Triple n) : (reader n).cost (measure ref false)=n.choose 3 :=
  (scan_no probe detect (labels n) _ (negative ref)).2.trans (labels_length n)

noncomputable def randomReader (n : ℕ) : Mixture (Fin 3) (Query n) ℚ ℝ := UniqueProbeTranscript.capReader probe detect (labels n)

theorem random_cost (ref : Triple n) :
    (randomReader n).accept (measure ref false)=1/3 ∧
      (∀i,(randomReader n).accept (measure i true)=2/3) ∧
      (randomReader n).expected (measure ref false)=(n.choose 3:ℝ)/3 ∧
      ∀s oracle,((randomReader n).tree s).cost oracle≤(n.choose 3+1)/2 := by
  simpa only [randomReader,labels_length] using
    UniqueProbeTranscript.cap_attained (𝕜:=ℝ) probe detect (labels n) labels_full (labels_nodup n)
      (measure ref false) (fun i=>measure i true) (negative ref) positive

end PhysicalPnp.ClauseThermalHiddenTriple
