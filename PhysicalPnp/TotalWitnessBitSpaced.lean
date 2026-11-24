import PhysicalPnp.BinarySATMembership

/-! A native SAT verifier may carry zero spacer bits between the input delimiter
and a positive mask marker. A short or malformed mask still rejects. This
allows an ordinary polynomial writer to reuse a certificate on a separate
track without assuming a free change of tape layout. -/
namespace PhysicalPnp.TotalWitnessBit.Spaced

open BinarySATProgram BinarySATGrammar BinarySATVerifier
open BinarySATWindows (Runs window update)
open BinarySATCursors (raw)
open private grammar inner from PhysicalPnp.BinarySATVerifier

private theorem outerPad (x w : Word) (pad : List Mark) (len : w.length=x.length) (xs ws : Word)
    (lens : ws.length=xs.length) (bound : xs.length≤x.length) (s : Memory) (good : Bool)
    (root : s.origin = fields x pad) (cert : s.cert = word w)
    (ha : s.a = fields xs pad) (hm : s.am = word ws) :
    ∃ t ≤ xs.length*outerTicks x.length+1, BinarySATWindows.Runs program (.outer good) s.view t
      (good && agree (selected xs ws) (selected x w)) := by
  induction xs generalizing ws s good with
  | nil =>
    have empty : ws=[] := List.length_eq_zero_iff.mp lens
    subst ws
    refine ⟨1,by simp,?_⟩
    apply BinarySATWindows.Runs.halt
    have cmd : act (.outer good) (window ∘ s.view) = .inl good := by
      simp [act,Function.comp_def,Snap.view,ha,window]
    simp [program,cmd,agree,selected]
  | cons a as ih =>
    rcases ws with _|⟨f,fs⟩
    · simp at lens
    have lens' : fs.length=as.length := by simpa using lens
    have bound' : as.length≤x.length := by simp at bound; omega
    have cost : (a::as).length*outerTicks x.length+1 = outerTicks x.length+(as.length*outerTicks x.length+1) := by
      simp [Nat.succ_mul]; omega
    cases f with
    | false =>
      have cmd : act (.outer good) (window ∘ s.view) = .inr (.outer good,.advA) := by
        simp [act,Function.comp_def,Snap.view,ha,hm,window]
      obtain ⟨u,hu,more⟩ := ih fs lens' bound' (applyEdit s .advA) good root cert
        (by simp [applyEdit,ha]) (by simp [applyEdit,hm])
      refine ⟨1+u,?_,(Path.single cmd).finish more⟩
      rw [cost]; unfold outerTicks at *; omega
    | true =>
      have cmd : act (.outer good) (window ∘ s.view) = .inr (.inner good a,.innerInit) := by
        simp [act,Function.comp_def,Snap.view,ha,hm,window]
      obtain ⟨k,hk,e,done,ret⟩ := inner x.length a as pad bound' x w len le_rfl
        (applyEdit s .innerInit) good ha root cert
      obtain ⟨u,hu,more⟩ := ih fs lens' bound' e (good && against (address as,a) (selected x w))
        (ret.1.trans root) (ret.2.1.trans cert) (by rw [ret.2.2.1]; simp [applyEdit,ha])
        (by rw [ret.2.2.2]; simp [applyEdit,hm])
      refine ⟨(k+1)+u,?_,?_⟩
      · rw [cost]; unfold outerTicks at *; omega
      · simpa [selected,agree,Bool.and_assoc] using (Path.step cmd done).finish more

private inductive Phase | file | gap | check (q : Mode) deriving Fintype

private def driver : BinarySATWindows.Program Reg Phase where
  start := .file
  act
    | .file,h => match (h .cert).1 with
      | .bit _ => .next .file (edit .seek)
      | .delimiter => .next .gap (edit .seek)
      | .blank => .stop false
    | .gap,h => match (h .cert).1 with
      | .bit false => .next .gap (edit .seek)
      | .bit true => .next (.check (.grammar .top)) (edit .start)
      | _ => .stop false
    | .check q,h => match program.act q h with
      | .next n f => .next (.check n) f
      | .stop b => .stop b

/-- A leading one marks the following mask. All preceding zeros are inert. -/
def answer (x : Word) : Word → Bool
  | [] => false
  | false::w => answer x w
  | true::w => accepts x w

@[simp] theorem zeros (x w : Word) (k : ℕ) : answer x (List.replicate k false++w)=answer x w := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append,answer] using ih

theorem sound {x w : Word} (hit : answer x w=true) : HistoryCNF.binarySATLanguage x=true := by
  induction w with
  | nil => contradiction
  | cons b w ih =>
    cases b
    · exact ih hit
    · exact (sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp hit⟩

private theorem lift_run {q : Mode} {st : BinarySATCursors.Streams Reg} {t : ℕ} {b : Bool}
    (run : Runs program q st t b) : Runs driver (.check q) st t b := by
  induction run with
  | halt act => exact .halt (by simp only [driver,act])
  | next act _ ih => exact .next (by simp only [driver,act]) ih

private theorem gap_run (x w : Word) (pad : List Mark) (s : Memory)
    (root : s.origin=fields x pad) (cert : s.cert=word w) :
    ∃t≤w.length+ticks x.length+2, Runs driver .gap s.view t (answer x w) := by
  induction w generalizing s with
  | nil =>
    exact ⟨1,by omega,.halt (by simp [driver,Function.comp_def,Snap.view,cert,window,answer])⟩
  | cons b w ih =>
    cases b with
    | false =>
      obtain ⟨t,time,ran⟩:=ih (applyEdit s .seek) root (by simp [applyEdit,cert])
      refine ⟨t+1,by simp; omega,.next (q':=.gap) (f:=edit .seek) ?_ ?_⟩
      · simp [driver,Function.comp_def,Snap.view,cert,window]
      · simpa only [edit_eq] using ran
    | true =>
      let e:=applyEdit s .start
      have ec : e.cert=word w := by simp [e,applyEdit,cert]
      have ea : e.a=fields x pad := root
      have em : e.am=word w := ec
      let k:=x.length*outerTicks x.length+1
      obtain ⟨t,ht,ran⟩:=grammar x w .top pad e ea em k (agree (selected x w) (selected x w))
        (fun len d rd cd ad md=>by
          have tail:=outerPad x w pad len x w len le_rfl d true (rd.trans root) (cd.trans ec) (ad.trans root) (md.trans ec)
          simpa only [Bool.true_and] using tail)
      refine ⟨t+1,by simp [ticks,k] at *; omega,.next (q':=.check (.grammar .top)) (f:=edit .start) ?_ ?_⟩
      · simp [driver,Function.comp_def,Snap.view,cert,window]
      · simpa only [edit_eq,answer,accepts] using lift_run ran

private theorem seek_run (x todo w : Word) (s : Memory)
    (root : s.origin=fields x (word w)) (cursor : s.cert=fields todo (word w)) :
    ∃t≤todo.length+w.length+ticks x.length+3, Runs driver .file s.view t (answer x w) := by
  induction todo generalizing s with
  | nil =>
    obtain ⟨t,ht,ran⟩:=gap_run x w _ (applyEdit s .seek) root (by simp [applyEdit,cursor])
    refine ⟨t+1,by simp; omega,.next (q':=.gap) (f:=edit .seek) ?_ ?_⟩
    · simp [driver,Function.comp_def,Snap.view,cursor,window]
    · simpa only [edit_eq] using ran
  | cons b todo ih =>
    obtain ⟨t,ht,ran⟩:=ih (applyEdit s .seek) root (by simp [applyEdit,cursor])
    refine ⟨t+1,by simp; omega,.next (q':=.file) (f:=edit .seek) ?_ ?_⟩
    · simp [driver,Function.comp_def,Snap.view,cursor,window]
    · simpa only [edit_eq] using ran

noncomputable def verifier : Machine := BinarySATWindows.machine driver

noncomputable def clock : Polynomial ℕ :=
  4*(Polynomial.X+BinarySATMembership.instructionBound+3)*(Polynomial.X+2)

theorem verifies (x w : Word) : (verifier.run (verifier.initial x w)
    (clock.eval (x.length+w.length))).control = .halt (answer x w) := by
  let r:=raw x w
  let s : Memory:=⟨r,r,r,r,r,r,r,r⟩
  obtain ⟨t,ht,ran⟩:=seek_run x x w s rfl rfl
  have source : s.view=fun _=>raw x w := by funext i; cases i <;> rfl
  rw [source] at ran
  apply verifier.halt_persists _ _ (BinarySATWindows.runs driver x w ran)
  have mono : Monotone ticks := by intro i j h; unfold ticks outerTicks pairTicks; gcongr
  have more:=mono (Nat.le_add_right x.length w.length)
  simp only [clock,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,
    BinarySATMembership.instructionBound_eval]
  rw [show 2*(2*t)=4*t by omega]
  gcongr
  omega

end PhysicalPnp.TotalWitnessBit.Spaced
