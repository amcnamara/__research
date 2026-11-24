import PhysicalPnp.ClauseTwoTerminalPinVolume
import PhysicalPnp.ClauseTwoTerminalRankTrials

/-! On every emitted panel with nonempty clauses the two boundary fragments
have cardinalities determined entirely by geometry. The sign of a literal
can change whether those fragments have a common word. -/
namespace PhysicalPnp.ClauseTwoTerminal.Pins

open ClauseSyndrome (Signal span columns generator)
open PhysicalPnp.ClauseSyndrome.Independent (basis mem_basis)
open LocalReferenceSpin (Formula allOccurrences literalCount)
open private absent from PhysicalPnp.ClauseSyndromeIndependentTransport
open scoped symmDiff

private theorem addressed (cs : List (Contact r)) (c : Contact r) (mem : c∈cs) :
    ∀j∈[c.left.src,c.left.dst,c.right.src,c.right.dst],j∈addresses cs := by
  induction cs with
  | nil=>cases mem
  | cons d ds ih=>
    rcases List.mem_cons.mp mem with rfl|inside
    · intro j h; simp_all [addresses]; tauto
    · intro j h; simp [addresses,ih inside j h]

private theorem span_uses (cs : List (Contact r)) (s : Signal r) (yes : s∈span (basis (cs.map Contact.sensor)))
    (i : Fin r) (on : i∈s) : i∈addresses cs := by
  by_contra never
  apply absent i _ _ _ yes on
  intro a tag live
  obtain ⟨c,cm,either⟩:=List.mem_flatMap.mp ((mem_basis ..).mp tag).1
  obtain ⟨d,member,rfl⟩:=List.mem_map.mp cm
  have which:a=d.sensor.left ∨ a=d.sensor.right := by simpa using either
  apply never
  apply addressed cs d member
  rcases which with rfl|rfl <;> simp only [Contact.sensor,edge,Finset.mem_symmDiff,Finset.mem_singleton] at live <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] <;> tauto

private theorem private_seen (W : Wiring v c q) (ks : List (Fin q)) (unique : ks.Nodup) (k : Fin q) (m : k∈ks) :
    ∃s∈Groups.splits W ks,joint (v+c) k∈s := by
  induction ks with
  | nil=>cases m
  | cons j js ih=>
    obtain ⟨fresh,nd⟩:=List.nodup_cons.mp unique
    rcases List.mem_cons.mp m with rfl|rest
    · exact ⟨_,List.mem_cons_self,split_contains W k js fresh⟩
    · obtain ⟨s,h,inside⟩:=ih nd rest
      exact ⟨s,List.mem_cons_of_mem _ h,inside⟩

private theorem on_stage (s q : ℕ) (pos : 0<s) (j : Fin (s+1)) :
    ∃i : Fin s,port q j∈stageEdge q i := by
  let i : Fin s:=⟨min j.val (s-1),by omega⟩
  have l : j=i.castSucc ∨ j=i.succ := by
    by_cases room : j.val<s
    · exact Or.inl (Fin.ext (by change j.val=min j.val (s-1); omega))
    · exact Or.inr (Fin.ext (by change j.val=min j.val (s-1)+1; omega))
  have diff : port q i.castSucc≠port q i.succ := fun e=>by
    have v:=congrArg Fin.val e
    change i.val=i.val+1 at v
    omega
  exact ⟨i,by rcases l with h|h <;> rw [h] <;> simp [stageEdge,edge,Finset.mem_symmDiff,diff,diff.symm]⟩

theorem coverage (F : Formula n) (full : ∀j : Fin F.length,0<(F.get j).length) :
    (addresses (publish F).switches).toFinset=Finset.univ := by
  let W:=wiring F
  let ks:=order F
  have nd : ks.Nodup:=List.nodup_finRange _
  have every: ∀i : Fin (n+1+F.length),i∈Rank.stages W ks :=
    fun i=>(Rank.stage_target W ks nd _).mp ((Rank.demand_iff F).mpr full) i (Finset.mem_univ i)
  have seen (s : Signal (publish F).width) (h : s∈span (basis (panel F))) (i) (m : i∈s) :
      i∈(addresses (publish F).switches).toFinset := by
    rw [←published_board] at h
    exact List.mem_toFinset.mpr (span_uses _ _ h i m)
  apply Finset.eq_univ_of_forall
  intro i
  refine Fin.addCases (fun j=>?_) (fun k=>?_) i
  · obtain ⟨p,touch⟩:=on_stage (n+1+F.length) (allOccurrences F).length (by omega) j
    apply seen _ _ _ touch
    rw [←code_one]
    exact (Rank.stage_target W ks nd _).mpr fun z _=>every z
  · obtain ⟨s,mem,touch⟩:=private_seen W ks nd k (List.mem_finRange k)
    apply seen s _ _ touch
    rw [panel,Rank.span_normal]
    exact generator _ _ (List.mem_append_left _ mem)

theorem fragment_sizes (F : Formula n) (full : ∀j : Fin F.length,0<(F.get j).length) :
    Nat.card (LocalWords (publish F).switches.length)=3^(publish F).switches.length ∧
    Nat.card (ParityWords (publish F).switches (publish F).target)=
      2^(4*(publish F).switches.length-(publish F).width) := by
  refine ⟨local_count _,?_⟩
  rw [volume,coverage F full]
  simp

end PhysicalPnp.ClauseTwoTerminal.Pins
