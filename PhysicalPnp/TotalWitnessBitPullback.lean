import PhysicalPnp.TotalWitnessBitOverlay
import PhysicalPnp.HistoryWriterReduction
import PhysicalPnp.HistoryWriterComposition

/-! Polynomial native writers preserve NP preimages. The same head first loads
the input, runs the writer on its private track, then verifies the emitted
SAT file using the preserved auxiliary cells. -/
namespace PhysicalPnp.TotalWitnessBit

open ConeLoader
open MachineReduction (Writes Fresh)
open private first_halt map_write from PhysicalPnp.MachineReduction
open private writerSymbol from PhysicalPnp.TotalWitnessBitOverlay

namespace Overlay

private theorem writer_step (E D : Machine) (out) (n : ℕ) (w : Word) (c : E.Config)
    {q} (live : c.control=.live q) :
    (table E D out).step (front E D n w c)=front E D n w (E.step c) := by
  rcases c with ⟨p,v,m⟩
  change v=.live q at live
  subst v
  simp only [front,Table.step,table,Machine.step,Machine.action,writerControl,writerSymbol,Sum.elim_inl,id_eq]
  congr 1
  funext j
  by_cases ej : j=p <;> simp [Function.update_apply,ej]

private theorem writer_run (E D : Machine) (out) (n : ℕ) (w : Word) (c : E.Config) (t : ℕ)
    (live : ∀j<t,∃i,(E.run c j).control=.live i) :
    (table E D out).run (front E D n w c) t=front E D n w (E.run c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨i,hi⟩:=live t (by omega)
    rw [Table.run,ih (fun j hj=>live j (by omega)),writer_step E D out _ _ _ hi]; rfl

private structure Linked (E D : Machine) (out) (c : Frame (Phase E.extraStates D.extraStates) (Cell E D))
    (d : D.Config) : Prop where
  pos : c.pos=d.pos
  ctrl : c.ctrl=finalControl d.control
  tape : checkSymbol out ∘ c.tape=d.tape

private theorem verify_step (E D : Machine) (out) {c d} (h : Linked E D out c d) :
    Linked E D out ((table E D out).step c) (D.step d) := by
  obtain ⟨p,q,m⟩:=d
  obtain ⟨j,k,l⟩:=c
  obtain ⟨hp,hk,hm⟩:=h
  change j=p at hp
  change k=finalControl q at hk
  change checkSymbol out ∘ l=m at hm
  subst j; subst k; subst m
  cases q with
  | halt b =>
    rw [MachineReduction.halted_step D _ (b:=b) rfl]
    exact ⟨rfl,rfl,rfl⟩
  | live q =>
    exact ⟨rfl,rfl,map_write _ _ _ _⟩

private theorem verify_run (E D : Machine) (out) {c d} (h : Linked E D out c d) (t : ℕ) :
    Linked E D out ((table E D out).run c t) (D.run d t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact verify_step E D out ih

noncomputable def machine (E D : Machine) (out : Symbol E.workSymbols→Mark) : Machine :=
  (table E D out).machine (Fintype.equivFin _) (Fintype.equivFin _)

theorem composed (E D : Machine) (out) (x y w : Word) (u v : ℕ) (a b : Bool)
    (endE : (E.run (E.initial x []) u).control=.halt a)
    (fresh : Fresh E out y (E.run (E.initial x []) u))
    (endD : (D.run (D.initial y (tail x.length y.length w)) v).control=.halt b) :
    ∃t≤2*x.length+2+u+v,
      ((machine E D out).run ((machine E D out).initial x w) t).control=.halt b := by
  obtain ⟨k,hk,eq,early⟩:=first_halt E (E.initial x []) u endE
  have writer:=writer_run E D out x.length w _ k early
  rw [eq] at writer
  have ready : Linked E D out (front E D x.length w (E.run (E.initial x []) u))
      (D.initial y (tail x.length y.length w)) := by
    refine ⟨fresh.1,?_,?_⟩
    · change writerControl (E:=E) (D:=D) ((E.run (E.initial x []) u).control)=.inl (.check 0)
      rw [endE]; rfl
    · funext j
      change Sum.inl (overlay (out ((E.run (E.initial x []) u).tape j)) (backing x.length w j))=_
      rw [show out ((E.run (E.initial x []) u).tape j)=layout y [] j from congrFun fresh.2 j,overlay_eq]
      rfl
  have check:=(verify_run E D out ready v).ctrl
  rw [endD] at check
  refine ⟨2*x.length+2+k+v,by omega,?_⟩
  apply (table E D out).machine_halts_pair (Fintype.equivFin _) (Fintype.equivFin _)
  rw [Table.run_add,Table.run_add,boot,writer]
  exact check

end Overlay

/-- Pulling back the raw SAT target along an arbitrary native tape writer needs
only one native verifier. The certified mask can start beyond either input's
delimiter. Both overlong and malformed guesses are accounted for. -/
theorem sat_preimage (f : Word→Word) (h : Writes f) :
    InNP (HistoryCNF.binarySATLanguage ∘ f) := by
  obtain ⟨E,out,p,blank,writes⟩:=h
  let M:=Overlay.machine E Spaced.verifier out
  let size:=Polynomial.X+p
  let s : Polynomial ℕ:=2*size+2
  let q : Polynomial ℕ:=2*Polynomial.X+2+p+Spaced.clock.comp (size+Polynomial.X+1+s)
  have each (x : Word) : (f x).length≤size.eval x.length := by
    obtain ⟨t,ht,_,_,fresh⟩:=writes x
    have len:=MachineReduction.output_length E out blank x _ t fresh
    simp [size]; omega
  have run (x w : Word) (le : w.length≤s.eval x.length) :
      (M.run (M.initial x w) (q.eval x.length)).control=
        .halt (Spaced.answer (f x) (Overlay.tail x.length (f x).length w)) := by
    obtain ⟨t,ht,b,stop,fresh⟩:=writes x
    let y:=f x
    let extra:=Overlay.tail x.length y.length w
    have cap : extra.length≤x.length+1+w.length := by simp [extra,Overlay.tail]
    have bound : y.length+extra.length≤(size+Polynomial.X+1+s).eval x.length := by
      simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
      have :=each x
      dsimp [y] at *
      omega
    obtain ⟨u,time,done⟩:=Overlay.composed E Spaced.verifier out x y w t _ b _ stop fresh (Spaced.verifies y extra)
    exact M.halt_persists _ (time.trans (by
      simp only [q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_comp]
      exact Nat.add_le_add (Nat.add_le_add_left ht _)
        (MachineReduction.mono Spaced.clock (by simpa only [Polynomial.eval_add,Polynomial.eval_X] using bound)))) done
  refine ⟨M,s,q,fun x w le=>⟨_,run x w le⟩,?_⟩
  intro x
  change HistoryCNF.binarySATLanguage (f x)=true ↔ _
  constructor
  · intro yes
    obtain ⟨mask,len,v,c⟩:=(BinarySATGrammar.sat_iff _).mp yes
    have ok:=(BinarySATMembership.accepts_iff _ _).mpr ⟨len,v,c⟩
    let w:=List.replicate ((f x).length+1) false++true::mask
    have small : w.length≤s.eval x.length := by
      have :=each x
      simp [w,s,len]; omega
    exact ⟨w,small,by rw [run x w small,show Overlay.tail x.length (f x).length w=_ from
      Overlay.tailored x.length (f x).length mask,Spaced.zeros,Spaced.answer,ok]⟩
  · rintro ⟨w,small,hit⟩
    exact Spaced.sound (Control.halt.inj ((run x w small).symm.trans hit))

/-- Closure in the original bounded single-head machine model for every NP
language, by composing its native Cook–Levin writer and the SAT preimage verifier. -/
theorem np_preimage (f : Word→Word) (writer : Writes f) {L : Language} (np : InNP L) :
    InNP (L ∘ f) := by
  obtain ⟨g,written,same⟩:=HistoryWriter.Reduction.many_one np
  have result:=sat_preimage (g ∘ f) (HistoryWriter.writes_comp writer written)
  exact (show L ∘ f=HistoryCNF.binarySATLanguage ∘ (g ∘ f) from funext (fun x=>same (f x))) ▸ result

end PhysicalPnp.TotalWitnessBit
