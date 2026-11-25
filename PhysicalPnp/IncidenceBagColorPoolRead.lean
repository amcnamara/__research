import PhysicalPnp.IncidenceBagColorSATWriter
import PhysicalPnp.IncidenceBagColorTwoThirdSearch
import PhysicalPnp.IncidenceBagWorkRows
import PhysicalPnp.HistoryWriterReduction

/-! An end-to-end indexed reader for the original SAT word. The proposal
contains ordinary numerical vertex names. It can vary with the input. Work
includes parsing, graph generation, validating endpoint ranges, constructing
the nominated pool, searching both branches and observing the bit. -/
namespace PhysicalPnp.IncidenceBag.Color.PoolRead

open SAT (Board Links)
open Work (Job)

def mount (n : ℕ) (es : Links ℕ) : Board := ⟨n,es.filterMap fun (u,v) =>
  if h:u<n ∧ v<n then some (⟨u,h.1⟩,⟨v,h.2⟩) else none⟩

private theorem restore (B : Board) : mount B.sites (SAT.Emit.numeric B)=B := by
  obtain ⟨n,es⟩:=B
  apply congrArg (Board.mk n)
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨u,v⟩:=e
    simp [mount,SAT.Emit.numeric,SAT.rename,u.isLt,v.isLt] at ih ⊢
    exact ih

def board (x : Word) := mount (SAT.Emit.run x).next (SAT.Emit.run x).edges

theorem board_eq (x : Word) : board x=SAT.raw x := by
  rw [board,(SAT.Emit.run_exact x).1,(SAT.Emit.run_exact x).2,restore]

def clip (n : ℕ) (tips : List ℕ) : Third.Sites n := Finset.univ.filter (fun i => i.val∈tips)
def all (n : ℕ) := Vector.replicate n true

private theorem full (n : ℕ) : Third.wanted (all n)=Finset.univ := by ext i; simp [all,Vector.get]

def run (x : Word) (tips : Job (List ℕ)) : Job Bool :=
  let g:=SAT.Emit.run x
  let B:=mount g.next g.edges
  let picked:=clip B.sites tips.value
  let r:=Third.search B.edges (all B.sites) picked
  ⟨r.value.isSome,g.work+tips.work+6*(g.edges.length+1)+(B.sites+1)*(tips.value.length+3)+r.work+1⟩

def Covered (x : Word) (tips : List ℕ) := ∃ H⊆clip (SAT.raw x).sites tips,
  Third.Valid (SAT.raw x).edges Finset.univ H

theorem run_iff (x : Word) (tips : Job (List ℕ)) : (run x tips).value=true ↔ Covered x tips.value := by
  change (Third.search (board x).edges (all _) (clip _ _)).value.isSome=true ↔ _
  rw [board_eq,Third.search_iff,full]
  rfl

theorem sound (x : Word) (tips : Job (List ℕ)) (hit : (run x tips).value=true) :
    HistoryCNF.BinarySAT x := by
  obtain ⟨H,_,works⟩:=(run_iff x tips).mp hit
  have eq : (Third.mask (Finset.univ : Third.Sites (SAT.raw x).sites)).get=(fun _ => true) := by
    funext i
    simp [Third.mask,Vector.get]
  apply (SAT.three_components x).mp
  rw [←eq,Third.three_iff]
  exact ⟨H,works⟩

theorem work (x : Word) (tips : Job (List ℕ)) :
    (run x tips).work ≤ 1000*(x.length+1)^3+tips.work+6*(3*x.length+7)+
      (2*x.length+5)*(tips.value.length+3)+8*(2*x.length+5)^2+
      2^(1+(clip (SAT.raw x).sites tips.value).card)*(1400*(5*x.length+11)^5)+1 := by
  let B:=board x
  let p:=clip B.sites tips.value
  let E:=SAT.Emit.run x
  change E.work+tips.work+6*(E.edges.length+1)+(B.sites+1)*(tips.value.length+3)+
    (Third.search B.edges (all B.sites) p).work+1 ≤ _
  have size:=SAT.raw_size x
  have cost:=Third.search_work B.edges (all B.sites) p
  have count : E.edges.length=(SAT.raw x).edges.length := by
    simp [E,(SAT.Emit.run_exact x).2,SAT.Emit.numeric,SAT.rename]
  have hB : B=SAT.raw x := board_eq x
  dsimp only [p] at cost ⊢
  rw [hB] at cost ⊢
  rw [count]
  have pref:=SAT.Emit.run_work x
  have small : (SAT.raw x).sites+1≤2*x.length+5 := by omega
  have edges : (SAT.raw x).edges.length+1≤3*x.length+7 := by omega
  have sum : (SAT.raw x).sites+(SAT.raw x).edges.length+1≤5*x.length+11 := by omega
  rw [Nat.add_comm 1 (clip _ _).card]
  calc
    _ ≤ (1000*(x.length+1)^3+tips.work+6*(3*x.length+7)+(2*x.length+5)*(tips.value.length+3))+
        (8*((SAT.raw x).sites+1)^2+
          (2^((clip _ tips.value).card+1)-1)*(1400*((SAT.raw x).sites+(SAT.raw x).edges.length+1)^5))+1 := by
            gcongr
    _ ≤ _ := by
      simp only [←Nat.add_assoc]
      gcongr
      exact Nat.sub_le ..

/-- Charge the generation of the list, the length of the list and the
number of subsets of its distinct in-range vertices. A uniform polynomial
for these three quantities yields an indexed polynomial for the reader. -/
theorem polynomial_work (propose : Word → Job (List ℕ)) (p : Polynomial ℕ)
    (bound : ∀ x, (propose x).work ≤ p.eval x.length ∧
      (propose x).value.length ≤ p.eval x.length ∧
      2^(clip (SAT.raw x).sites (propose x).value).card ≤ p.eval x.length) :
    ∃ q : Polynomial ℕ, ∀ x, (run x (propose x)).work ≤ q.eval x.length := by
  let X := Polynomial.X (R:=ℕ)
  refine ⟨1000*(X+1)^3+p+6*(3*X+7)+(2*X+5)*(p+3)+8*(2*X+5)^2+
    (p*2)*(1400*(5*X+11)^5)+1,?_⟩
  intro x
  obtain ⟨generation,length,subsets⟩:=bound x
  apply (work x (propose x)).trans
  simp [X]
  rw [Nat.add_comm 1 (clip _ _).card]
  gcongr
  rw [pow_succ]
  gcongr

def every (x : Word) : Job (List ℕ) := ⟨List.range (2*x.length+4),4*x.length+9⟩

theorem every_complete (x : Word) : (run x (every x)).value=HistoryCNF.binarySATLanguage x := by
  have allNamed : clip (SAT.raw x).sites (every x).value=Finset.univ := by
    ext i
    simp only [clip,Finset.mem_filter,Finset.mem_univ,true_and,every,List.mem_range,iff_true]
    exact i.isLt.trans_le (SAT.raw_size x).1
  apply Bool.eq_iff_iff.mpr
  rw [run_iff,HistoryCNF.binarySATLanguage_correct]
  constructor
  · exact fun hit => sound x (every x) ((run_iff ..).mpr hit)
  · intro sat
    have found:=(SAT.three_components x).mpr sat
    have eq : (Third.mask (Finset.univ : Third.Sites (SAT.raw x).sites)).get=fun _ => true := by
      funext i; simp [Third.mask,Vector.get]
    rw [←eq,Third.three_iff] at found
    obtain ⟨H,ok⟩:=found
    exact ⟨H,allNamed ▸ Finset.subset_univ _,ok⟩

/-- A shortlist needs coverage only on positive files. The negative verdict
is automatic for every list of numerical proposals, even an incorrect one. -/
theorem complete_of_coverage (proposal : Word → Job (List ℕ))
    (cover : ∀ x,HistoryCNF.BinarySAT x → Covered x (proposal x).value) :
    (fun x => (run x (proposal x)).value)=HistoryCNF.binarySATLanguage := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct]
  exact ⟨sound x _,fun yes => (run_iff ..).mpr (cover x yes)⟩

theorem native_iff (proposal : Word → Job (List ℕ))
    (cover : ∀ x,HistoryCNF.BinarySAT x → Covered x (proposal x).value) :
    InP (fun x => (run x (proposal x)).value) ↔ PEqualsNP := by
  rw [complete_of_coverage proposal cover,HistoryWriter.Reduction.raw_sat_iff]

end PhysicalPnp.IncidenceBag.Color.PoolRead
