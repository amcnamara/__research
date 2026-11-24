import PhysicalPnp.ClauseTwoTerminalConflictRank

/-! An unbounded bank of genuinely coupled switches with a polynomial search:
their two rails are different consecutive stages of an ordinary path. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open scoped symmDiff

def stripArc (m : ℕ) (i : Fin m) (b : Bool) : Arc (m*2+1) :=
  let j := (railOrder m).symm (i,b)
  ⟨j.castSucc,j.succ⟩

def strip (m : ℕ) (s t : Fin (m*2+1)) : Public :=
  ⟨m*2+1,s,t,List.ofFn fun i=>⟨stripArc m i false,stripArc m i true⟩⟩

@[simp] theorem strip_length (m : ℕ) (s t : Fin (m*2+1)) : (strip m s t).switches.length=m := by simp [strip]

def stripIndex (m : ℕ) (s t : Fin (m*2+1)) : Rail (strip m s t) ≃ Fin (m*2) :=
  ((finCongr (strip_length m s t)).prodCongr (Equiv.refl Bool)).trans (railOrder m).symm

theorem strip_signal (m : ℕ) (s t : Fin (m*2+1)) (e : Rail (strip m s t)) :
    signal (strip m s t) e=edge (stripIndex m s t e).castSucc (stripIndex m s t e).succ := by
  rcases e with ⟨j,b⟩
  cases b <;> simp [signal,arc,strip,stripIndex,stripArc,finCongr,List.get_eq_getElem] <;> rfl

theorem strip_flux (m : ℕ) (s t : Fin (m*2+1)) (u : Mask (strip m s t)) :
    flux (strip m s t) u=boundary ((stripIndex m s t).finsetCongr u) := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert e u fresh ih =>
    have toggle : insert e u= {e} ∆ u := by
      ext j; by_cases same:j=e <;> simp_all [Finset.mem_symmDiff]
    have mapToggle : (stripIndex m s t).finsetCongr ({e} ∆ u) =
        {(stripIndex m s t) e} ∆ (stripIndex m s t).finsetCongr u := by
      simp only [Equiv.finsetCongr_apply,Finset.map_eq_image]
      rw [Finset.image_symmDiff _ _ (stripIndex m s t).toEmbedding.injective,Finset.image_singleton]
      rfl
    rw [toggle,flux_add,flux_one,ih,mapToggle,boundary_add,boundary_one,strip_signal]

theorem strip_injective (m : ℕ) (s t : Fin (m*2+1)) : Function.Injective (flux (strip m s t)) := by
  simpa only [funext (strip_flux m s t)] using
    boundary_injective.comp (stripIndex m s t).finsetCongr.injective

/-- Both rails of every switch are proper two-endpoint edges. No two physical
records describe the same parity signal. -/
theorem strip_rails (m : ℕ) (s t : Fin (m*2+1)) :
    (∀e,(signal (strip m s t) e).card=2) ∧ Function.Injective (signal (strip m s t)) := by
  constructor
  · intro e
    rw [strip_signal]
    apply edge_two
    intro eq
    have same := congrArg Fin.val eq
    simp at same
  · intro e f eq
    have h := (strip_injective m s t) (a₁:={e}) (a₂:={f}) (by simpa using eq)
    exact Finset.singleton_inj.mp h

theorem strip_nodes (m : ℕ) (s t : Fin (m*2+1)) : (report (strip m s t)).nodes≤3 := by
  let P:=strip m s t
  have small : (relaxed P Finset.univ).card≤1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    exact strip_injective m s t (((mem_relaxed ..).mp hu).2.trans ((mem_relaxed ..).mp hv).2.symm)
  have visits:=affine_nodes P P.switches.length Finset.univ
  change (run P P.switches.length Finset.univ).nodes≤3
  omega

theorem strip_work (m : ℕ) (s t : Fin (m*2+1)) :
    (report (strip m s t)).work≤3*nodeBound (strip m s t) :=
  (indexed _ _ _).trans (Nat.mul_le_mul_right _ (strip_nodes m s t))

theorem strip_no (m : ℕ) (pos : 0<m) : solve (strip m 0 (Fin.last (m*2)))=none := by
  let P:=strip m 0 (Fin.last (m*2))
  have surj : (stripIndex m 0 (Fin.last (m*2))).finsetCongr Finset.univ=Finset.univ := by simp
  have full : flux P Finset.univ=P.target := by rw [strip_flux,surj,boundary_all]; rfl
  cases hit:solve P with
  | none => rfl
  | some ks =>
    obtain ⟨u,ok,eq⟩:=(target_iff P).mp ((complete P).mp (by simp [hit]))
    have all := strip_injective m 0 (Fin.last (m*2)) (eq.trans full.symm)
    rw [all] at ok
    let i : Fin P.switches.length := ⟨0,by simpa [P] using pos⟩
    exact False.elim (ok i ⟨Finset.mem_univ _,Finset.mem_univ _⟩)

theorem strip_yes (m : ℕ) (i : Fin m) (b : Bool) :
    (solve (strip m (stripArc m i b).src (stripArc m i b).dst)).isSome=true := by
  let P := strip m (stripArc m i b).src (stripArc m i b).dst
  let e : Rail P := ((finCongr (strip_length ..)).symm i,b)
  apply (complete P).mpr
  apply (target_iff P).mpr
  refine ⟨{e},?_,?_⟩
  · intro j h
    simp [e] at h
    aesop
  · rw [flux_one,strip_signal]
    rfl

end PhysicalPnp.ClauseTwoTerminal.Conflict
