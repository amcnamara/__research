import PhysicalPnp.IncidenceBagColorPoolExact
import PhysicalPnp.IncidenceBagColorSATMenuMass

/-! Whole-pool validation gives an indexed polynomial bound on the original
SAT file, including graph construction, clipping and the supplied generation
charge. On the signed menu the trace visits exactly `3*k+2` search nodes. -/
namespace PhysicalPnp.IncidenceBag.Color.PoolExact

open private full from PhysicalPnp.IncidenceBagColorPoolRead
open private list_card from PhysicalPnp.IncidenceBagColorSATMenuMass

/-- Out-of-range names and repeats disappear when the raw reader clips its list. -/
def Whole (x : Word) (tips : List ℕ) : Prop :=
  Third.Valid (SAT.raw x).edges Finset.univ (PoolRead.clip (SAT.raw x).sites tips)

theorem raw_result (x : Word) (tips : Work.Job (List ℕ)) (good : Whole x tips.value) :
    (PoolRead.run x tips).value=true ∧ (PoolRead.run x tips).work≤
      1000*(x.length+1)^3+tips.work+6*(3*x.length+7)+(2*x.length+5)*(tips.value.length+3)+
      8*(2*x.length+5)^2+((PoolRead.clip (SAT.raw x).sites tips.value).card+1)*(1400*(5*x.length+11)^5)+1 := by
  refine ⟨(PoolRead.run_iff x tips).mpr ⟨_,Finset.Subset.rfl,good⟩,?_⟩
  let B:=PoolRead.board x
  let E:=SAT.Emit.run x
  change E.work+tips.work+6*(E.edges.length+1)+(B.sites+1)*(tips.value.length+3)+
    (Third.search B.edges (PoolRead.all B.sites) (PoolRead.clip B.sites tips.value)).work+1 ≤ _
  have count : E.edges.length=(SAT.raw x).edges.length := by
    simp [E,(SAT.Emit.run_exact x).2,SAT.Emit.numeric,SAT.rename]
  have hB : B=SAT.raw x := PoolRead.board_eq x
  rw [hB,count]
  have pref : E.work≤1000*(x.length+1)^3:=SAT.Emit.run_work x
  have size:=SAT.raw_size x
  have small : (SAT.raw x).sites+1≤2*x.length+5 := by omega
  have edges : (SAT.raw x).edges.length+1≤3*x.length+7 := by omega
  have sum : (SAT.raw x).sites+(SAT.raw x).edges.length+1≤5*x.length+11 := by omega
  have cost := (search_work (SAT.raw x).edges (PoolRead.all _) (PoolRead.clip _ tips.value) (by rw [full];exact good)).2
  calc
    _ ≤ (1000*(x.length+1)^3+tips.work+6*(3*x.length+7)+(2*x.length+5)*(tips.value.length+3))+
      (8*((SAT.raw x).sites+1)^2+((PoolRead.clip _ tips.value).card+1)*
        (1400*((SAT.raw x).sites+(SAT.raw x).edges.length+1)^5))+1 := by gcongr
    _ ≤ _ := by simp only [←Nat.add_assoc];gcongr

/-- The size of the clipped pool is automatically bounded by the public
vertex count. Only the actual length and generation work of the proposal
need a polynomial bound. The conclusion applies to each whole-valid input. -/
theorem raw_polynomial (propose : Word→Work.Job (List ℕ)) (p : Polynomial ℕ)
    (bounded : ∀x,(propose x).work≤p.eval x.length ∧ (propose x).value.length≤p.eval x.length) :
    ∃q : Polynomial ℕ,∀x,Whole x (propose x).value →
      (PoolRead.run x (propose x)).value=true ∧ (PoolRead.run x (propose x)).work≤q.eval x.length := by
  let X:=Polynomial.X (R:=ℕ)
  refine ⟨1000*(X+1)^3+p+6*(3*X+7)+(2*X+5)*(p+3)+8*(2*X+5)^2+
    (2*X+5)*(1400*(5*X+11)^5)+1,?_⟩
  intro x good
  obtain ⟨hit,cost⟩:=raw_result x (propose x) good
  obtain ⟨generation,length⟩:=bounded x
  have bound : (PoolRead.clip (SAT.raw x).sites (propose x).value).card≤(SAT.raw x).sites := by
    simpa using Finset.card_le_univ (PoolRead.clip (SAT.raw x).sites (propose x).value)
  have size:=(SAT.raw_size x).1
  have card : (PoolRead.clip (SAT.raw x).sites (propose x).value).card+1≤2*x.length+5 := by omega
  refine ⟨hit,cost.trans ?_⟩
  simp [X];gcongr

open SAT.Menu

theorem public_valid (s : Bits k) : Whole (file s) (Mass.publicTips (file s)) := by
  let P:=PoolRead.clip (SAT.raw (file s)).sites (Mass.publicTips (file s))
  obtain ⟨⟨H,sub,valid⟩,len⟩:=Mass.public_minimum s
  have card : P.card=3*k+1 := (list_card _).symm.trans len
  have low:=Mass.matched_classes s H valid
  have eq : H=P:=Finset.eq_of_subset_of_card_le sub (by omega)
  change Third.Valid (SAT.raw (file s)).edges Finset.univ P
  rwa [←eq]

/-- Each matched file forces all of its public nominations onto this single
successful path. There are `3*k+1` insertions and one final successful check. -/
theorem public_trace (s : Bits k) :
    let B:=SAT.raw (file s)
    let P:=PoolRead.clip B.sites (Mass.publicTips (file s))
    ∃vs w,Route B.edges (Third.wanted (PoolRead.all B.sites)) P.card ∅ P vs w ∧
      (Third.search B.edges (PoolRead.all _) P).value=some w ∧ w.third=P ∧ vs.length+1=3*k+2 ∧
      (Third.search B.edges (PoolRead.all _) P).work=8*(B.sites+1)^2+charge B.edges (Third.wanted (PoolRead.all _)) ∅ vs := by
  let B:=SAT.raw (file s)
  let P:=PoolRead.clip B.sites (Mass.publicTips (file s))
  have good : Third.Valid B.edges (Third.wanted (PoolRead.all _)) P := by rw [full];exact public_valid s
  have card : P.card=3*k+1 := (list_card _).symm.trans (Mass.public_minimum s).2
  obtain ⟨vs,w,route,hit,work,len⟩:=search_route B.edges (PoolRead.all _) P good
  obtain ⟨sub,valid,_⟩:=Third.search_sound B.edges (PoolRead.all _) P w hit
  rw [full] at valid
  have low:=Mass.matched_classes s w.third valid
  have eq : w.third=P:=Finset.eq_of_subset_of_card_le sub (by omega)
  have seteq : P=vs.toFinset := by simpa [eq] using route.output
  have rev:=List.toFinset_card_le vs
  rw [←seteq] at rev
  exact ⟨vs,w,route,hit,eq,by omega,work⟩

/-- The original raw reader, for any supplied job producing these public
nominations. The generation work of that job appears once in the bound. -/
theorem public_raw (s : Bits k) (tips : Work.Job (List ℕ)) (names : tips.value=Mass.publicTips (file s)) :
    let L:=(file s).length
    (PoolRead.run (file s) tips).value=true ∧ (PoolRead.run (file s) tips).work≤
      1000*(L+1)^3+tips.work+6*(3*L+7)+(2*L+5)*(3*k+4)+8*(2*L+5)^2+
      (3*k+2)*(1400*(5*L+11)^5)+1 := by
  have good : Whole (file s) tips.value := names ▸ public_valid s
  obtain ⟨hit,cost⟩:=raw_result (file s) tips good
  have len:=(Mass.public_minimum s).2
  rw [names,←list_card,len] at cost
  exact ⟨hit,cost⟩

end PhysicalPnp.IncidenceBag.Color.PoolExact
