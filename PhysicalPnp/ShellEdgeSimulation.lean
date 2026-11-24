import PhysicalPnp.ConeLoaderComparison
import Mathlib.Data.Nat.Dist

/-! Fold a two-sided finite-state tape onto one genuine edge of a finite
cubical shell. The corner reports at every size. Physical edge cell j carries
line coordinates j and -j-1, so the line's crossing at zero is an onsite
connection. The far end uses a blank neighbor. -/
namespace PhysicalPnp.ShellEdgeSimulation

abbrev Site (d m : ℕ) :=
  {p : Fin (d+2)→Fin (m+2) // ¬∀j,0<(p j).val ∧ (p j).val≤m}

def Adjacent {d m : ℕ} (p q : Site d m) :=
  ∃ j, Nat.dist (p.val j).val (q.val j).val=1 ∧ ∀ i,i≠j→p.val i=q.val i

def edge (d m : ℕ) (j : Fin (m+2)) : Site d m :=
  ⟨Fin.cons j (fun _=>0),fun inside=>by simpa using (inside (Fin.succ (0 : Fin (d+1)))).1⟩

def reporter (d m : ℕ) : Site d m := edge d m 0

def OnEdge {d m : ℕ} (p : Site d m) := ∀ k : Fin (d+1),p.val k.succ=0

instance {d m : ℕ} (p : Site d m) : Decidable (OnEdge p) := inferInstanceAs (Decidable (∀ _,_))

@[simp] theorem coord_edge (d m : ℕ) (j : Fin (m+2)) : (edge d m j).val 0=j := rfl
@[simp] theorem on_edge (d m : ℕ) (j : Fin (m+2)) : OnEdge (edge d m j) := fun _=>rfl

theorem edge_of {p : Site d m} (live : OnEdge p) : edge d m (p.val 0)=p := by
  apply Subtype.ext
  funext j
  cases j using Fin.cases with
  | zero=>rfl
  | succ j=>exact (live j).symm

theorem edge_adjacent (d m : ℕ) (i j : Fin (m+2)) (near : Nat.dist i.val j.val=1) :
    Adjacent (edge d m i) (edge d m j) := by
  refine ⟨0,near,?_⟩
  intro k hk
  cases k using Fin.cases with
  | zero=>exact (hk rfl).elim
  | succ _=>rfl

def previous (i : Fin (m+2)) : Option (Fin (m+2)) :=
  if h : 0<i.val then some ⟨i.val-1,by omega⟩ else none

def following (i : Fin (m+2)) : Option (Fin (m+2)) :=
  if h : i.val+1<m+2 then some ⟨i.val+1,h⟩ else none

theorem previous_adjacent (d m : ℕ) (i j : Fin (m+2)) (h : previous i=some j) :
    Adjacent (edge d m i) (edge d m j) := by
  apply edge_adjacent
  unfold previous at h
  split at h
  · cases h; simp only [Nat.dist]; omega
  · contradiction

theorem following_adjacent (d m : ℕ) (i j : Fin (m+2)) (h : following i=some j) :
    Adjacent (edge d m i) (edge d m j) := by
  apply edge_adjacent
  unfold following at h
  split at h
  · cases h; simp only [Nat.dist]; omega
  · contradiction

abbrev Pair (D : LocalDevice) := D.State × D.State

def blank (D : LocalDevice) : Pair D := (D.load false .blank,D.load false .blank)

/-- Only two neighboring edge sites and the current site feed this fixed
finite transition. A missing inward port joins the two tape tracks. -/
def update (D : LocalDevice) (l : Option (Pair D)) (s : Pair D) (r : Option (Pair D)) : Pair D :=
  let inner:=l.getD (s.2,s.1)
  let outer:=r.getD (blank D)
  (D.tick inner.1 s.1 outer.1,D.tick outer.2 s.2 inner.2)

def step (D : LocalDevice) (d m : ℕ) (row : Site d m→Pair D) (p : Site d m) : Pair D :=
  if OnEdge p then
    let atEdge j:=row (edge d m j)
    update D ((previous (p.val 0)).map atEdge) (row p) ((following (p.val 0)).map atEdge)
  else blank D

@[simp] theorem step_edge (D : LocalDevice) (d m : ℕ) (row : Site d m→Pair D) (j : Fin (m+2)) :
    step D d m row (edge d m j)=update D ((previous j).map (fun i=>row (edge d m i)))
      (row (edge d m j)) ((following j).map (fun i=>row (edge d m i))) := by
  simp [step]

theorem radius_one (D : LocalDevice) (d m : ℕ) (a b : Site d m→Pair D) (p : Site d m)
    (self : a p=b p) (near : ∀q,Adjacent p q→a q=b q) :
    step D d m a p=step D d m b p := by
  by_cases active : OnEdge p
  · let i:=p.val 0
    have eq : edge d m i=p := edge_of active
    have atNear (j : Fin (m+2)) (adj : Adjacent (edge d m i) (edge d m j)) :
        a (edge d m j)=b (edge d m j) := near _ (eq ▸ adj)
    rw [←eq,step_edge,step_edge,show a (edge d m i)=b (edge d m i) from eq.symm ▸ self]
    congr 1
    · cases h : previous i with
      | none=>rfl
      | some j=>simp [atNear j (previous_adjacent d m i j h)]
    · cases h : following i with
      | none=>rfl
      | some j=>simp [atNear j (following_adjacent d m i j h)]
  · simp [step,active]

def folded {S : Type} (line : ℤ→S) (j : ℕ) : S×S :=
  (line (j:ℤ),line (-(j:ℤ)-1))

def load (D : LocalDevice) (d m : ℕ) (line : ℤ→D.State) (p : Site d m) : Pair D :=
  if OnEdge p then folded line (p.val 0).val else blank D

def run (D : LocalDevice) (d m : ℕ) (row : Site d m→Pair D) : ℕ→Site d m→Pair D
  | 0=>row
  | t+1=>step D d m (run D d m row t)

theorem off_edge (D : LocalDevice) (d m : ℕ) (line : ℤ→D.State) (t : ℕ) (p : Site d m)
    (off : ¬OnEdge p) : run D d m (load D d m line) t p=blank D := by
  cases t <;> simp [run,step,load,off]

/-- Agreement of both tracks throughout the past light cone. The far end
may impose its blank boundary condition immediately outside this cone. -/
theorem cone (D : LocalDevice) (d m : ℕ) (line : ℤ→D.State) (t : ℕ) (j : Fin (m+2))
    (room : j.val+t<m+2) :
    run D d m (load D d m line) t (edge d m j)=folded (evolve D.tick line t) j.val := by
  induction t generalizing j with
  | zero=>simp [run,load,evolve]
  | succ t ih=>
    have hr : j.val+1<m+2 := by omega
    let right : Fin (m+2) := ⟨j.val+1,hr⟩
    have hright := ih right (by change j.val+1+t<m+2; omega)
    have hself := ih j (by omega)
    rw [run,step_edge]
    simp only [following,hr,dif_pos,Option.map_some]
    by_cases inward : 0<j.val
    · let left : Fin (m+2) := ⟨j.val-1,by omega⟩
      have hleft := ih left (by change j.val-1+t<m+2; omega)
      rw [show previous j=some left from dif_pos inward]
      let row:=run D d m (load D d m line) t
      change (D.tick (row (edge d m left)).1 (row (edge d m j)).1 (row (edge d m right)).1,
        D.tick (row (edge d m right)).2 (row (edge d m j)).2 (row (edge d m left)).2)=_
      dsimp only [row]
      rw [hleft,hself,hright]
      have back : ((j.val-1 : ℕ):ℤ)=(j.val:ℤ)-1 := by omega
      simp [folded,left,right,back,evolve,tickLine]
      congr 2
      congr 1
      omega
    · have z : j.val=0 := by omega
      rw [show previous j=none from dif_neg inward]
      let row:=run D d m (load D d m line) t
      change (D.tick (row (edge d m j)).2 (row (edge d m j)).1 (row (edge d m right)).1,
        D.tick (row (edge d m right)).2 (row (edge d m j)).2 (row (edge d m j)).1)=_
      dsimp only [row]
      rw [hself,hright]
      simp [folded,right,z,evolve,tickLine]

def report (D : LocalDevice) (d m : ℕ) (x w : Word) (t : ℕ) : Bool :=
  D.read (run D d m (load D d m (Verification.loadPair D x w)) t (reporter d m)).1

theorem report_eq (D : LocalDevice) (d m : ℕ) (x w : Word) (t : ℕ) (room : t<m+2) :
    report D d m x w t=D.read (evolve D.tick (Verification.loadPair D x w) t 0) := by
  rw [report,reporter,cone D d m _ t 0 (by simpa using room)]
  rfl

/-- Every input position gets one prescribed mark from a single framed input.
The folded negative coordinates carry the ordinary blank background. -/
theorem load_edge (D : LocalDevice) (d m : ℕ) (x w : Word) (j : Fin (m+2)) :
    load D d m (Verification.loadPair D x w) (edge d m j)=
      (D.load (decide (j.val=0)) (layout x w j.val),D.load false .blank) := by
  have neg : -(j.val:ℤ)-1<0 := by omega
  have nonzero : -(j.val:ℤ)-1≠0 := by omega
  simp only [load,on_edge,if_true,coord_edge,folded,Verification.loadPair,nonzero,decide_false]
  simp [layout,neg]

theorem sites_le (d m : ℕ) : Fintype.card (Site d m)≤(m+2)^(d+2) := by
  have h:=Fintype.card_le_of_injective (Subtype.val : Site d m→Fin (d+2)→Fin (m+2)) Subtype.val_injective
  simp only [Fintype.card_fun,Fintype.card_fin] at h
  exact h

theorem alphabet (D : LocalDevice) :
    letI:=D.finiteState
    Fintype.card (Pair D)=(Fintype.card D.State)^2 := by simp [Pair,pow_two]

noncomputable def ticks (p : Polynomial ℕ) := p+p+1
noncomputable def extent (s p : Polynomial ℕ) := Polynomial.X+s+ticks p

theorem area (d : ℕ) (s p : Polynomial ℕ) (n : ℕ) :
    Fintype.card (Site d ((extent s p).eval n))≤
      ((extent s p+2)^(d+2)).eval n := by
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_ofNat]
  exact sites_le d _

theorem fits_frame (s p : Polynomial ℕ) (x w : Word) (short : w.length≤s.eval x.length) :
    x.length+1+w.length≤(extent s p).eval x.length+2 := by
  simp [extent]
  omega

/-- A native result from time t, including transmission back from the
head's final location, is visible at the same geometric corner at 2t+1. -/
theorem native_report (M : Machine) (d m : ℕ) (x w : Word) (t : ℕ) (b : Bool)
    (room : t+t+1<m+2) (halt : (M.run (M.initial x w) t).control=.halt b) :
    report M.device d m x w (t+t+1)=b := by
  rw [report_eq _ _ _ _ _ _ room,Verification.machine_load_pair]
  exact M.origin_output x w t b halt

private theorem standard_report (M : Machine) (d : ℕ) (s p : Polynomial ℕ) (x w : Word) (b : Bool)
    (halt : (M.run (M.initial x w) (p.eval x.length)).control=.halt b) :
    report M.device d ((extent s p).eval x.length) x w ((ticks p).eval x.length)=b := by
  simp only [ticks,Polynomial.eval_add,Polynomial.eval_one]
  apply native_report _ _ _ _ _ _ _ _ halt
  simp [extent,ticks]
  omega

theorem p_forward (d : ℕ) (L : Language) (source : InP L) :
    ∃(M : Machine) (p : Polynomial ℕ),∀x,
      report M.device d ((extent 0 p).eval x.length) x [] ((ticks p).eval x.length)=L x := by
  obtain ⟨M,p,test⟩:=source
  exact ⟨M,p,fun x=>standard_report M d 0 p x [] (L x) (test x)⟩

theorem np_forward (d : ℕ) (L : Language) (source : InNP L) :
    ∃(M : Machine) (s p : Polynomial ℕ),∀x,L x=true ↔ ∃w : Word,w.length≤s.eval x.length ∧
      report M.device d ((extent s p).eval x.length) x w ((ticks p).eval x.length)=true := by
  obtain ⟨M,s,p,total,language⟩:=source
  refine ⟨M,s,p,fun x=>(language x).trans (exists_congr (fun w=>and_congr_right (fun short=>?_)))⟩
  obtain ⟨b,halt⟩:=total x w short
  rw [standard_report M d s p x w b halt,halt]
  simp

end PhysicalPnp.ShellEdgeSimulation
