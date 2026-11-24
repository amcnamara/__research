import PhysicalPnp.TotalWitnessBitGuard

/-! One ordinary native writer emits both guarded verifier histories on their
own independently clocked register banks. Its output is always satisfiable,
and the guard of every model answers the original language. -/
namespace PhysicalPnp.TotalWitnessBit

open MachineReduction (Writes)
open HistoryWriter HistoryWriter.Transitions HistoryWriter.RecordProgram HistoryWriter.Stream
open HistoryCNF (BinarySAT binarySATLanguage)
open OptimalCertificates (InCoNP NPEqualsCoNP)

namespace Guard

private structure Clocks where
  depth : Polynomial ℕ
  inside : Polynomial ℕ
  witness : Polynomial ℕ
  blanks : Polynomial ℕ

private noncomputable def clocks (s t : Polynomial ℕ) : Clocks :=
  let r:=2*(t+Polynomial.X+s+1)
  ⟨r+1,2*r+1,s,2*t+Polynomial.X+s+3⟩

private def values (p : Bool→Clocks) (n : ℕ) (i : Bool×Reg) :=
  let c:=p i.1
  Transitions.initial n (c.depth.eval n) (c.inside.eval n) (c.witness.eval n) (c.blanks.eval n) i.2

private noncomputable def setupList (b : Bool) (c : Clocks) : Bounds.Settings (Option (Bool×Reg)) :=
  [(some (b,.depth),c.depth),(some (b,.interior),c.inside),(some (b,.input),Polynomial.X),
   (some (b,.witness),c.witness),(some (b,.blanks),c.blanks)]

private theorem installed (p : Bool→Clocks) (n : ℕ) :
    Bounds.install (setupList true (p true)++setupList false (p false)) n (zero (Option (Bool×Reg))) =
      ⟨Option.elim' 0 (values p n),[]⟩ := by
  have eq (u v : Bank (Option (Bool×Reg))) (hr : u.reg=v.reg) (ho : u.out=v.out) : u=v := by
    cases u; cases v; congr
  apply eq
  · funext i
    rcases i with _|⟨b,r⟩
    · rfl
    · cases b <;> cases r <;>
        simp [Bounds.install,setupList,values,Transitions.initial,HistoryWriter.Stream.set,zero,Function.update_apply]
  · rfl

private noncomputable def ceiling (p : Clocks) : Polynomial ℕ :=
  Polynomial.X+p.depth+p.inside+p.witness+p.blanks

private theorem bounded (p : Bool→Clocks) (n : ℕ) (i : Bool×Reg) :
    values p n i≤(ceiling (p true)+ceiling (p false)).eval n := by
  obtain ⟨b,r⟩:=i
  cases b <;> cases r <;> simp [values,Transitions.initial,ceiling] <;> omega

private noncomputable def history (V : Machine) :=
  Loader.program V.device (HistoryCNF.siteIndex V)

private noncomputable def joined (V : Bool→Machine) :=
  Form.seq (mount true (history (V true))) (mount false (history (V false)))

private theorem safe_joined (V : Bool→Machine) : (joined V).Safe :=
  ⟨safe true _ (Loader.safe ..),safe false _ (Loader.safe ..)⟩

private theorem fresh (V : Bool→Machine) (p : Bool→Clocks) (n : ℕ) (i : Bool×Reg)
    (changed : (joined V).changes i) : values p n i=0 := by
  obtain ⟨b,r⟩:=i
  change (mount true _).changes (b,r) ∨ (mount false _).changes (b,r) at changed
  rw [changes,changes] at changed
  rcases changed with ⟨rfl,h⟩|⟨rfl,h⟩
  · rcases Loader.changed _ _ r h with rfl|rfl <;> rfl
  · rcases Loader.changed _ _ r h with rfl|rfl <;> rfl

private noncomputable def rows (V : Machine) (s t : Polynomial ℕ) (x : Word) :=
  let n:=x.length
  let h:=s.eval n
  let u:=t.eval n
  Logical.raw V.device (HistoryCNF.siteIndex V) x h (2*(u+n+h+1)+1) (2*u+n+h+3)

private theorem emits (V : Machine) (s t : Bool→Polynomial ℕ) (b : Bool) (x : Word) :
    (history V).raw x (fun i=>values (fun b=>clocks (s b) (t b)) x.length (b,i))=
      rows V (s b) (t b) x := by
  let n:=x.length
  let h:=(s b).eval n
  let u:=(t b).eval n
  let d:=2*(u+n+h+1)+1
  let z:=2*u+n+h+3
  have mounted : (fun i=>values (fun b=>clocks (s b) (t b)) x.length (b,i)) =
      Transitions.initial x.length d (2*d-1) h z := by
    funext i
    cases i <;> simp [values,clocks,Transitions.initial,d,z,h,u,n]
    omega
  rw [mounted]
  exact Native.emits ..

/-- The output is one ordinary raw CNF, closed by the usual file terminator. -/
noncomputable def image (V : Bool→Machine) (s t : Bool→Polynomial ℕ) (x : Word) : Word :=
  BinarySATRaw.code (guarded true (rows (V true) (s true) (t true) x)++
    guarded false (rows (V false) (s false) (t false) x))

theorem writes_image (V : Bool→Machine) (s t : Bool→Polynomial ℕ) : Writes (image V s t) := by
  let p (b : Bool):=clocks (s b) (t b)
  have run:=RecordProgram.writes (joined V) (safe_joined V)
    (setupList true (p true)++setupList false (p false)) (ceiling (p true)+ceiling (p false))
    (fun x=>values p x.length) (fun x=>installed p x.length) (fun x=>bounded p x.length)
      (fun x=>fresh V p x.length)
  have same (x : Word) : BinarySATRaw.code ((joined V).raw x (values p x.length))=image V s t x := by
    unfold joined image
    simp only [Form.raw,raw]
    rw [show (history (V true)).raw x (fun i=>values p x.length (true,i))=_ from emits (V true) s t true x,
      show (history (V false)).raw x (fun i=>values p x.length (false,i))=_ from emits (V false) s t false x]
  exact (funext same) ▸ run

private theorem branch_iff (V : Machine) (s t : Polynomial ℕ) (x : Word) :
    (∃ a : ℕ→Bool, (BinarySATRaw.meaning (rows V s t x)).eval a=true) ↔
      BinarySAT (Reduction.output V s t x) := by
  change _ ↔ BinarySAT (BinarySATRaw.code (rows V s t x))
  simp [BinarySAT,BinarySATRaw.parse_code]

theorem forces_image (L : Language) (V : Bool→Machine) (s t : Bool→Polynomial ℕ)
    (spec : ∀x b,BinarySAT (Reduction.output (V b) (s b) (t b) x) ↔ L x=b) :
    Forces L (image V s t) := by
  intro x
  let branch (b : Bool):=rows (V b) (s b) (t b) x
  have atBranch (b : Bool) : (∃a : ℕ→Bool,(BinarySATRaw.meaning (branch b)).eval a=true) ↔ L x=b :=
    (branch_iff ..).trans (spec x b)
  refine ⟨_,BinarySATRaw.parse_code _,?_,?_⟩
  · obtain ⟨a,hit⟩:=(atBranch (L x)).mpr rfl
    refine ⟨extend (L x) a,?_⟩
    rw [select branch,extend_zero,old_extend]
    exact hit
  · intro a h
    rw [select branch] at h
    exact ((atBranch (a 0)).mp ⟨old a,h⟩).symm

end Guard

/-- A *single* total, unanimous ordinary SAT image exists exactly for
languages with polynomial native certificates on both sides. -/
theorem single_image_iff (L : Language) :
    (∃ f : Word→Word,Writes f ∧ Forces L f) ↔ InNP L ∧ InCoNP L := by
  constructor
  · rintro ⟨f,writes,forced⟩
    exact (tagged_iff L).mp (tagged_of_forces writes forced)
  · rintro ⟨positive,negative⟩
    obtain ⟨pos,sp,tp,dtp,rp⟩:=positive
    obtain ⟨neg,sn,tn,dtn,rn⟩:=negative
    let V (b : Bool):=if b then pos else neg
    let s (b : Bool):=if b then sp else sn
    let t (b : Bool):=if b then tp else tn
    refine ⟨Guard.image V s t,Guard.writes_image V s t,Guard.forces_image L V s t ?_⟩
    intro x b
    cases b with
    | false =>
      have reduction:=Reduction.padded_iff neg x _ _ (dtn x)
      exact reduction.trans ((rn x).symm.trans (by simp [OptimalCertificates.complement]))
    | true => exact (Reduction.padded_iff pos x _ _ (dtp x)).trans (rp x).symm

theorem npconp_iff_single_image :
    NPEqualsCoNP ↔ ∃ f : Word→Word,Writes f ∧ Forces binarySATLanguage f := by
  rw [single_image_iff,←tagged_iff]
  exact npconp_iff_tagged

/-- The same exact boundary holds when the specification is imposed only on
parsed source formulas. Malformed source words need no promised tag. -/
theorem npconp_iff_well_formed_images :
    NPEqualsCoNP ↔ ∃ f : Word→Word,Writes f ∧ ForcesOnFormulas 0 f := by
  constructor
  · intro eq
    obtain ⟨f,writes,forced⟩:=npconp_iff_single_image.mp eq
    exact ⟨f,writes,fun x _ _=>forced x⟩
  · rintro ⟨f,writes,forced⟩
    exact npconp_of_forced_formulas 0 writes forced

end PhysicalPnp.TotalWitnessBit
