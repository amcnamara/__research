import PhysicalPnp.WiringCurveNativeBoard

/-! Combine exact file recognition with a finite-state observation of the
original raw bits. Each of the two supported verdicts now has a single
ordinary clocked machine on arbitrary input words. -/
namespace PhysicalPnp.WiringCurve.Native.Verdict

open BinarySATWindows (window)
open BinarySATCursors (Streams)
open private fuel rank from PhysicalPnp.WiringCurveNativeLexer
open private eval_run Ref bytes emptyCan from PhysicalPnp.WiringCurveNativeExec

private def mix (raw : List Mark) (s : Streams R) : Streams (Option R)
  | none=>raw | some r=>s r

private def stay (i : R) : R×BinarySATWindows.Stride := (i,.stay)
private def advance : BinarySATWindows.Change (Option R) | none=>(none,.one) | i=>stay i
private def lift (f : BinarySATWindows.Change R) : BinarySATWindows.Change (Option R)
  | none=>(none,.stay) | some i=>(some (f i).1,(f i).2)

private def gated (P : BinarySATWindows.Program R Q) (start : D) (step : D→Bool→D) (accept : D→Bool) :
    BinarySATWindows.Program (Option R) (D ⊕ Q) where
  start:=.inl start
  act
    | .inl d,h=>match (h none).1 with
      | .bit b=>.next (.inl (step d b)) advance
      | _=>if accept d then .next (.inr P.start) stay else .stop false
    | .inr q,h=>match P.act q (fun i=>h (some i)) with
      | .stop b=>.stop b
      | .next q' f=>.next (.inr q') (lift f)

private theorem lifted (P : BinarySATWindows.Program R Q) (start : D) (step accept)
    {q s t b} (h : BinarySATWindows.Runs P q s t b) (raw : List Mark) :
    BinarySATWindows.Runs (gated P start step accept) (.inr q) (mix raw s) t b := by
  induction h with
  | @halt q s b hit=>
    apply BinarySATWindows.Runs.halt
    change (match P.act q (window ∘ s) with
      | .stop v=>BinarySATWindows.Action.stop (R:=Option R) (Q:=D⊕Q) v
      | .next w f=>.next (.inr w) (lift f))=.stop b
    rw [hit]
  | @next q s q' f t b hit _ ih=>
    apply BinarySATWindows.Runs.next (q':=.inr q') (f:=lift f)
    · change (match P.act q (window ∘ s) with | .stop d=>_ | .next v g=>_)=_;rw [hit]
    · have same:BinarySATWindows.update (lift f) (mix raw s)=mix raw (BinarySATWindows.update f s):=by
        funext r;cases r <;> rfl
      rwa [same]

private theorem before (P : BinarySATWindows.Program R Q) (start : D) (step accept) {s t b}
    (h : BinarySATWindows.Runs P P.start s t b) (x : Word) (d : D) :
    ∃u≤x.length+1+t,BinarySATWindows.Runs (gated P start step accept) (.inl d)
      (mix (BinarySATCursors.raw x []) s) u (accept (x.foldl step d) && b) := by
  induction x generalizing d with
  | nil=>
    cases a:accept d
    · exact ⟨1,by simp,.halt (by simp [gated,mix,BinarySATCursors.raw,window,a])⟩
    · have same:BinarySATWindows.update stay (mix (BinarySATCursors.raw [] []) s)=mix (BinarySATCursors.raw [] []) s:=rfl
      refine ⟨t+1,by simp;omega,.next (q':=.inr P.start) (f:=stay) ?_ ?_⟩
      · simp [gated,mix,BinarySATCursors.raw,window,a]
      · simpa [same,a] using lifted P start step accept h (BinarySATCursors.raw [] [])
  | cons v vs ih=>
    obtain ⟨u,lim,h'⟩:=ih (step d v)
    refine ⟨u+1,by simp only [List.length_cons];omega,.next (q':=.inl (step d v)) (f:=advance) ?_ ?_⟩
    · simp [gated,mix,BinarySATCursors.raw,window]
    · have same:BinarySATWindows.update advance (mix (BinarySATCursors.raw (v::vs) []) s)=
          mix (BinarySATCursors.raw vs []) s:=by funext r;cases r <;> rfl
      rwa [same]

noncomputable def machine (observe : Five.Scalar→Bool) := BinarySATWindows.machine
    (gated (Lexer.program (Template.parser Board.format)) Scan.initial Scan.tick (observe ∘ Scan.finish))
noncomputable def clock : Polynomial ℕ := 12*(Polynomial.X+2)^2

/-- The qualified output is released only on exact members of the family. -/
theorem within (observe : Five.Scalar→Bool) (x : Word) :
    ((machine observe).run ((machine observe).initial x []) (clock.eval x.length)).control=
      .halt (observe (Scan.coefficient x) && Lexer.scan (Template.parser Board.format) x) := by
  let P:=Template.parser Board.format
  have run:=eval_run P (x.length+1) P.start (Ref.empty (bytes x)) x (bytes x) emptyCan (by omega)
  obtain ⟨t,h⟩:=run
  have original : Lexer.view ⟨bytes x,bytes x,bytes x⟩=(fun _ : Lexer.Reg=>BinarySATCursors.raw x []):=by
    funext r;cases r <;> rfl
  change BinarySATWindows.Runs _ _ (Lexer.view ⟨bytes x,bytes x,bytes x⟩) _ (Lexer.scan P x) at h
  rw [original] at h
  have small:=Lexer.instruction_bound h
  simp only [fuel,rank,BinarySATCursors.raw,List.length_map,List.map_nil,List.length_append,List.length_cons,List.length_nil] at small
  obtain ⟨u,limit,done_⟩:=before (Lexer.program P) Scan.initial Scan.tick (observe ∘ Scan.finish) h x Scan.initial
  have originals:mix (BinarySATCursors.raw x []) (fun _ : Lexer.Reg=>BinarySATCursors.raw x [])=
    (fun _ : Option Lexer.Reg=>BinarySATCursors.raw x []):=by funext i;cases i <;> rfl
  rw [originals] at done_
  apply (machine observe).halt_persists _ _ (BinarySATWindows.runs _ x [] done_)
  simp only [clock,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_add,
    Polynomial.eval_X,List.length_nil,Nat.add_zero]
  calc _≤2*(2*(3*(x.length+2)))*(x.length+2):=by gcongr;omega
       _=12*(x.length+2)^2:=by ring

/-- Each supported answer has an all-word deterministic polynomial decision,
including a sound negative answer on the recognized unsatisfiable files. -/
theorem read (b : Bool) : ∃M : Machine,∀x : Word,
    (M.run (M.initial x []) (12*(x.length+2)^2)).control=.halt (decide (Discovery.read x=some b)) := by
  let observe:=fun c:Five.Scalar=>decide (decide (Five.trace c≠0)=b)
  refine ⟨machine observe,fun x=>?_⟩
  have agree : Lexer.scan (Template.parser Board.format) x=(Discovery.recognize x).isSome:=by
    apply Bool.eq_iff_iff.mpr;rw [Board.recognized,Discovery.recognized]
  have h:=within observe x
  simp only [clock,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_X,agree] at h
  rw [h];cases r:Discovery.recognize x <;> simp [Discovery.read,r,observe]

end PhysicalPnp.WiringCurve.Native.Verdict
