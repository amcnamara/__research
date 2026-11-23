import PhysicalPnp.BinarySATMembership
import PhysicalPnp.IsingWitnessSearch

/-! One verifier and one pair of clock polynomials specialize the two-track
physical search directly to arbitrary encoded SAT strings. A negative physical
cut yields a source mask and a satisfying sparse assignment to the parsed CNF. -/
namespace PhysicalPnp.BinarySATPhysical

open BinarySATMembership (verifier clock verifies)
open BinarySATGrammar (Consistent valid selected)

noncomputable section

def deadline (x : Word) := clock.eval x.length

def formula (x : Word) := ParsimoniousCNF.verifierCNF verifier x x.length (deadline x)

theorem total (x : Word) : Thermal.TotalAt verifier x x.length (deadline x) :=
  fun w short => ⟨_,verifies x w short⟩

theorem accepts_iff (x : Word) : Thermal.Accepts verifier x x.length (deadline x) ↔ HistoryCNF.binarySATLanguage x=true := by
  rw [BinarySATGrammar.sat_iff]
  constructor
  · rintro ⟨w,lim,yes⟩
    exact ⟨w,(BinarySATMembership.accepts_iff x w).mp (Control.halt.inj ((verifies x w lim).symm.trans yes))⟩
  · rintro ⟨w,len,ok,consistent⟩
    have yes := (BinarySATMembership.accepts_iff x w).mpr ⟨len,ok,consistent⟩
    exact ⟨w,len.le,yes ▸ verifies x w len.le⟩

theorem cuts_iff (x : Word) : (∃ mask,IsingImprovement.weight (formula x) mask<0) ↔ HistoryCNF.binarySATLanguage x=true :=
  (IsingImprovement.cut_iff_accepts verifier x _ _ (total x)).trans (accepts_iff x)

theorem minus_two_iff (x : Word) : (∃ mask,IsingImprovement.weight (formula x) mask= -2) ↔ HistoryCNF.binarySATLanguage x=true :=
  (IsingImprovement.negative_iff_minus_two (formula x)).symm.trans (cuts_iff x)

theorem no_cut_iff (x : Word) : (∀ mask,0≤IsingImprovement.weight (formula x) mask) ↔
    HistoryCNF.binarySATLanguage x=false := by simpa using not_congr (cuts_iff x)

abbrev Selection (x : Word) := {w : Word // w.length=x.length ∧ valid x w=true ∧ Consistent (selected x w)}

def selection (x : Word) (c : Thermal.AcceptingCertificates verifier x x.length (deadline x)) : Selection x :=
  ⟨Thermal.word c.val,(BinarySATMembership.accepts_iff x _).mp (Control.halt.inj
    ((verifies x _ (Thermal.word_bound c.val)).symm.trans c.property))⟩

def maskOfCut (x : Word) (m : IsingTwoTrackVerifier.State (formula x)) (improves : IsingImprovement.weight _ m<0) : Selection x :=
  selection x (IsingImprovement.certificateOfCut verifier x _ _ (total x) m improves)

def assignment (x : Word) (w : Selection x) (i : ℕ) := decide ((i,true)∈selected x w.val)

open private erase chosen input_formula marked_formula choices eval_raw chosen_iff from PhysicalPnp.BinarySATGrammar

/-- Names missing from the selected list receive false. The resulting
assignment satisfies the formula returned by the existing binary parser. -/
theorem assignment_correct (x : Word) (w : Selection x) :
    ∃ F,HistoryCNF.parse x=some F ∧ F.eval (assignment x w)=true := by
  obtain ⟨len,scan,consistent⟩ := w.property
  let T := x.zip w.val
  obtain ⟨F,eq,covers⟩ := (BinarySATGrammar.run_iff T).mp (of_decide_eq_true scan)
  have inp : T.map Prod.fst=x := List.map_fst_zip len.ge
  have flags : T.map Prod.snd=w.val := List.map_snd_zip len.le
  have keys : selected x w.val=choices F := by
    have tmp : chosen T=selected x w.val := by simp only [chosen,inp,flags]
    rw [← tmp,eq,marked_formula]
  have supports (s : ℕ×Bool) (mem : s∈selected x w.val) : assignment x w s.1=s.2 := by
    rcases s with ⟨i,b⟩
    cases b
    · exact decide_eq_false (fun hit => Bool.noConfusion (consistent (i,false) mem (i,true) hit rfl))
    · exact decide_eq_true mem
  have source : x=BinarySATRaw.code (erase F) :=
    inp.symm.trans ((congrArg (List.map Prod.fst) eq).trans (input_formula F))
  refine ⟨_,(BinarySATRaw.parse_iff _ _).mpr ⟨_,source,rfl⟩,(eval_raw _ _).mpr ?_⟩
  intro c hc
  obtain ⟨ls,inside,rfl⟩ := List.mem_map.mp hc
  obtain ⟨l,member,flag⟩ := List.any_eq_true.mp (covers ls inside)
  refine ⟨l.1,List.mem_map_of_mem member,?_⟩
  exact (chosen_iff F _).mp (fun j h => supports j (keys ▸ h)) ls inside l member flag

def recovered (x : Word) : Option (Selection x) :=
  (IsingWitnessSearch.recover verifier x x.length (deadline x) (IsingWitnessSearch.ask verifier x x.length (deadline x))).map (selection x)

theorem recovered_iff (x : Word) : (recovered x).isSome=true ↔ HistoryCNF.binarySATLanguage x=true := by
  simpa [recovered] using (IsingWitnessSearch.physical_success verifier x _ _ (total x)).trans (accepts_iff x)

theorem query_count (x : Word) : (WordExtensionSearch.seek (IsingWitnessSearch.ask verifier x x.length (deadline x)) x.length).trace.length =
    x.length+1 := WordExtensionSearch.seek_cost _ _

theorem area (x : Word) :
    let r := (PlanarVerifierReadout.resourcePolynomial verifier Polynomial.X clock).eval x.length
    Fintype.card (IsingPatchLayout.Rectangle (IsingTwoTrackVerifier.order (formula x))) ≤ 45*(27*r+2)^4 := by
  have h := IsingTwoTrackVerifier.verifier_area verifier Polynomial.X clock x
  dsimp only at h ⊢
  rw [Polynomial.eval_X] at h
  exact h

theorem inP_of_p_equals_np (h : PEqualsNP) : InP HistoryCNF.binarySATLanguage := (h _).mpr BinarySATMembership.inNP

end
end PhysicalPnp.BinarySATPhysical
