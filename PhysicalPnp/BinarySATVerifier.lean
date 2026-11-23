import PhysicalPnp.BinarySATProgram

/-! Bounds and correctness for the raw single-head SAT verifier. The mask has
one bit per encoded input bit. Each selected sign is compared with every other
selected sign without allocating an array indexed by a decoded variable. -/
namespace PhysicalPnp.BinarySATVerifier

open BinarySATProgram BinarySATGrammar
open BinarySATWindows (window)
abbrev Lit := ℕ × Bool

def compatible (a b : Lit) := decide (a.1 ≠ b.1 ∨ a.2 = b.2)
def against (a : Lit) (l : List Lit) := l.all (compatible a)
def agree (l m : List Lit) := l.all (fun a => against a m)

theorem agree_iff (l : List Lit) : agree l l = true ↔ Consistent l := by
  simp only [agree, against, compatible, List.all_eq_true, decide_eq_true_eq, Consistent]
  constructor
  · intro h a ha b hb key
    exact (h a ha b hb).resolve_left (not_not_intro key)
  · intro h a ha b hb
    exact or_iff_not_imp_left.mpr (fun eq => h a ha b hb (not_not.mp eq))

private def Ret (s e : Memory) : Prop :=
  e.origin=s.origin ∧ e.cert=s.cert ∧ e.a=s.a.tail ∧ e.am=s.am.tail

def pairTicks (n : ℕ) := 2*n+3
def outerTicks (n : ℕ) := n*pairTicks n+2

private theorem inner (n : ℕ) (sign : Bool) (as : Word) (pad : List Mark) (asBound : as.length ≤ n)
    (xs ws : Word) (len : ws.length = xs.length) (bound : xs.length ≤ n) (s : Memory) (good : Bool)
    (ha : s.a = fields (sign::as) pad) (hb : s.b = fields xs pad) (hm : s.bm = word ws) :
    ∃ t ≤ xs.length*pairTicks n+1, ∃ e, Path (.inner good sign) s t
      (.outer (good && against (address as,sign) (selected xs ws))) e ∧ Ret s e := by
  induction xs generalizing ws s good with
  | nil =>
    have empty : ws=[] := List.length_eq_zero_iff.mp len
    subst ws
    refine ⟨1,by simp,applyEdit s .advA,?_,⟨rfl,rfl,rfl,rfl⟩⟩
    have cmd : act (.inner good sign) (window ∘ s.view) = .inr (.outer good,.advA) := by
      simp [act, Function.comp_def, Snap.view, hb, window]
    simpa [against,selected] using Path.single cmd
  | cons b bs ih =>
    rcases ws with _|⟨f,fs⟩
    · simp at len
    have len' : fs.length=bs.length := by simpa using len
    have bound' : bs.length ≤ n := by simp at bound; omega
    have next (g : Bool) (l r : List Mark) :=
      ih fs len' bound' ((applyEdit s .advB).names l r) g ha
        (by simp [applyEdit, Snap.names, hb]) (by simp [applyEdit, Snap.names, hm])
    have cost : (b::bs).length*pairTicks n+1 = pairTicks n + (bs.length*pairTicks n+1) := by
      simp [Nat.succ_mul]; omega
    by_cases hit : f=true ∧ sign≠b
    · obtain ⟨flag,different⟩ := hit
      subst f
      have cmd : act (.inner good sign) (window ∘ s.view) = .inr (.names good sign,.namesInit) := by
        simp [act, Function.comp_def, Snap.view, hb, hm, window, different]
      obtain ⟨k,hk,l,r,cmp⟩ := names s good sign as bs pad
      have cmp' : Path (.names good sign) (applyEdit s .namesInit) k
          (.inner (good && decide (address as ≠ address bs)) sign) ((applyEdit s .advB).names l r) := by
        simpa only [applyEdit,ha,hb,fields_cons,List.tail_cons] using cmp
      obtain ⟨u,hu,e,more,ret⟩ := next (good && decide (address as ≠ address bs)) l r
      refine ⟨k+u+1,?_,e,?_,ret⟩
      · rw [cost]; unfold pairTicks at *; omega
      · simpa [selected,against,compatible,different,Bool.and_assoc] using Path.step cmd (cmp'.append more)
    · have cmd : act (.inner good sign) (window ∘ s.view) = .inr (.inner good sign,.advB) := by
        rcases f with _|_
        · simp [act,Function.comp_def,Snap.view,hb,hm,window]
        · have eq : sign=b := by simpa using hit
          simp [act,Function.comp_def,Snap.view,hb,hm,window,eq]
      obtain ⟨u,hu,e,more,ret⟩ := next good s.left s.right
      refine ⟨u+1,?_,e,?_,ret⟩
      · rw [cost]; unfold pairTicks at *; omega
      · have keep : against (address as,sign) (selected (b::bs) (f::fs)) =
            against (address as,sign) (selected bs fs) := by
          cases f
          · rfl
          · have eq : sign=b := by simpa using hit
            simp [selected,against,compatible,eq]
        rw [keep]
        exact .step cmd more

private theorem outer (x w : Word) (len : w.length=x.length) (xs ws : Word)
    (lens : ws.length=xs.length) (bound : xs.length≤x.length) (s : Memory) (good : Bool)
    (root : s.origin = fields x (word w)) (cert : s.cert = word w)
    (ha : s.a = fields xs (word w)) (hm : s.am = word ws) :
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
      obtain ⟨k,hk,e,done,ret⟩ := inner x.length a as (word w) bound' x w len le_rfl
        (applyEdit s .innerInit) good ha root cert
      obtain ⟨u,hu,more⟩ := ih fs lens' bound' e (good && against (address as,a) (selected x w))
        (ret.1.trans root) (ret.2.1.trans cert) (by rw [ret.2.2.1]; simp [applyEdit,ha])
        (by rw [ret.2.2.2]; simp [applyEdit,hm])
      refine ⟨(k+1)+u,?_,?_⟩
      · rw [cost]; unfold outerTicks at *; omega
      · simpa [selected,agree,Bool.and_assoc] using (Path.step cmd done).finish more

def scan (q : State) (xs ws : Word) := (xs.zip ws).foldl (fun z p => step z p.1 p.2) q
def pass (q : State) (xs ws : Word) := decide (ws.length = xs.length ∧ scan q xs ws = .done)

private theorem grammar (xs ws : Word) (q : State) (pad : List Mark) (s : Memory)
    (ha : s.a=fields xs pad) (hm : s.am=word ws) (k : ℕ) (out : Bool)
    (accept : ws.length=xs.length → ∀ e : Memory, e.origin=s.origin → e.cert=s.cert → e.a=s.origin → e.am=s.cert →
      ∃ t ≤ k, BinarySATWindows.Runs program (.outer true) e.view t out) :
    ∃ t ≤ xs.length+k+1, BinarySATWindows.Runs program (.grammar q) s.view t (pass q xs ws && out) := by
  induction xs generalizing q ws s with
  | nil =>
    rcases ws with _|⟨f,fs⟩
    · by_cases done : q=.done
      · have cmd : act (.grammar q) (window ∘ s.view) = .inr (.outer true,.outerInit) := by
          simp [act,Function.comp_def,Snap.view,ha,hm,window,done]
        obtain ⟨t,ht,endRun⟩ := accept rfl (applyEdit s .outerInit) rfl rfl rfl rfl
        exact ⟨1+t,by simp; omega,by simpa [pass,scan,done] using (Path.single cmd).finish endRun⟩
      · refine ⟨1,by simp,?_⟩
        apply BinarySATWindows.Runs.halt
        have cmd : act (.grammar q) (window ∘ s.view) = .inl false := by
          simp [act,Function.comp_def,Snap.view,ha,hm,window,done]
        simp [program,cmd,pass,scan,done]
    · refine ⟨1,by simp,?_⟩
      apply BinarySATWindows.Runs.halt
      have cmd : act (.grammar q) (window ∘ s.view) = .inl false := by
        simp [act,Function.comp_def,Snap.view,ha,hm,window]
      simp [program,cmd,pass]
  | cons a as ih =>
    rcases ws with _|⟨f,fs⟩
    · refine ⟨1,by simp,?_⟩
      apply BinarySATWindows.Runs.halt
      have cmd : act (.grammar q) (window ∘ s.view) = .inl false := by
        simp [act,Function.comp_def,Snap.view,ha,hm,window]
      simp [program,cmd,pass]
    · have cmd : act (.grammar q) (window ∘ s.view) = .inr (.grammar (step q a f),.advA) := by
        simp [act,Function.comp_def,Snap.view,ha,hm,window]
      obtain ⟨t,ht,more⟩ := ih fs (step q a f) (applyEdit s .advA) (by simp [applyEdit,ha]) (by simp [applyEdit,hm])
        (fun len => accept (congrArg Nat.succ len))
      refine ⟨1+t,by simp; omega,?_⟩
      simpa [pass,scan] using (Path.single cmd).finish more

private theorem seek (xs : Word) (w : Word) (s : Memory) (h : s.cert=fields xs (word w)) :
    ∃ e, Path .seek s (xs.length+1) (.grammar .top) e ∧
      e.origin=s.origin ∧ e.cert=word w ∧ e.a=s.origin ∧ e.am=word w := by
  induction xs generalizing s with
  | nil =>
    refine ⟨applyEdit s .start,?_,rfl,?_,rfl,?_⟩
    · exact Path.single (by simp [act,Function.comp_def,Snap.view,h,window])
    all_goals simp [applyEdit,h]
  | cons v vs ih =>
    have cmd : act .seek (window ∘ s.view) = .inr (.seek,.seek) := by
      simp [act,Function.comp_def,Snap.view,h,window]
    obtain ⟨e,path,rest⟩ := ih (applyEdit s .seek) (by simp [applyEdit,h])
    exact ⟨e,.step cmd path,rest⟩

def accepts (x w : Word) := pass .top x w && agree (selected x w) (selected x w)
def ticks (n : ℕ) := n*(outerTicks n)+2*n+3

/-- Halting and resource bound for every pair of raw binary strings,
including length mismatches and malformed input. -/
theorem abstract_run (x w : Word) :
    ∃ t ≤ ticks x.length, BinarySATWindows.Runs program .seek (fun _ => BinarySATCursors.raw x w) t (accepts x w) := by
  let raw := BinarySATCursors.raw x w
  let start : Memory := ⟨raw,raw,raw,raw,raw,raw,raw,raw⟩
  obtain ⟨s,beginRun,origin,cert,ha,hm⟩ := seek x w start rfl
  change s.origin=fields x (word w) at origin
  change s.a=fields x (word w) at ha
  let total := x.length*outerTicks x.length+1
  have yes (len : w.length=x.length) (e : Memory) (he : e.origin=s.origin) (hc : e.cert=s.cert)
      (a : e.a=s.origin) (f : e.am=s.cert) :=
    outer x w len x w len le_rfl e true (he.trans origin) (hc.trans cert) (a.trans origin) (f.trans cert)
  obtain ⟨t,ht,done⟩ := grammar x w .top (word w) s ha hm total (agree (selected x w) (selected x w))
    (fun len e he hc a f => by simpa [total] using yes len e he hc a f)
  have initial : start.view = fun _ => BinarySATCursors.raw x w := by funext i; cases i <;> rfl
  exact ⟨x.length+1+t,by unfold total ticks at *; omega,by simpa only [initial,accepts] using beginRun.finish done⟩

end PhysicalPnp.BinarySATVerifier
