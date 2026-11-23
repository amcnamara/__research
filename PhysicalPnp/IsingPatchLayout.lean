import PhysicalPnp.IsingPatchNetwork
import Mathlib.Data.Sigma.Basic

/-! Square consensus patches and disjoint signed cables on a rectangular
lattice. A horizontal and a vertical cable can pass through independent
Boolean tracks at one site. -/

namespace PhysicalPnp.IsingPatchLayout

open IsingPatchNetwork (width row Cable Field)

abbrev Side (N : ℕ) := Fin (width N+1)
abbrev Store (N : ℕ) := Fin N × Side N × Side N
abbrev Point := ℕ × ℕ

def stripe (i : Fin N) (r : Side N) : Fin (N*(width N+1)) := finProdFinEquiv (i,r)

def endpoint (e : Cable N) (back : Bool) : Store N :=
  if back then (e.1.val.2,row e.1.val.1 e.2,0) else (e.1.val.1,row e.1.val.2 e.2,0)

def terminalRow (e : Cable N) (back : Bool) : ℕ := (stripe (endpoint e back).1 (endpoint e back).2.1).val

private theorem row_inj (i j : Fin N) (a b : Fin 4) (h : row i a=row j b) : i=j ∧ a=b := by
  have q : (i,a)=(j,b) := finProdFinEquiv.injective (Fin.castSucc_inj.mp h)
  exact Prod.mk.inj q

private theorem terminal_inj {e f : Cable N} {u v : Bool} (h : terminalRow e u=terminalRow f v) :
    e=f ∧ u=v := by
  have eq : ((endpoint e u).1,(endpoint e u).2.1)=((endpoint f v).1,(endpoint f v).2.1) :=
    finProdFinEquiv.injective (Fin.ext h)
  rcases e with ⟨⟨⟨i,j⟩,lt⟩,a⟩
  rcases f with ⟨⟨⟨k,l⟩,lt'⟩,b⟩
  cases u <;> cases v <;> simp [endpoint] at eq ⊢
  all_goals obtain ⟨h₁,h₂⟩ := eq; obtain ⟨h₃,h₄⟩ := row_inj _ _ _ _ h₂; subst_vars
  all_goals first | simp | exact (lt_asymm lt lt').elim

theorem ordered (e : Cable N) : terminalRow e false < terminalRow e true := by
  have room := (row e.1.val.2 e.2).isLt
  have stride := Nat.mul_le_mul_left (width N+1) (Nat.succ_le_of_lt e.1.property)
  rw [Nat.mul_succ] at stride
  change (row e.1.val.2 e.2).val+(width N+1)*e.1.val.1.val <
    (row e.1.val.1 e.2).val+(width N+1)*e.1.val.2.val
  omega

def depthIndex (e : Cable N) : Fin ((N*N)*4) := finProdFinEquiv (finProdFinEquiv e.1.val,e.2)
def depth (e : Cable N) := (depthIndex e).val+1
def span (e : Cable N) := terminalRow e true-terminalRow e false
def steps (e : Cable N) := depth e+span e+depth e
def len (e : Cable N) := steps e-1

private theorem depth_inj {e f : Cable N} (h : depth e=depth f) : e=f := by
  have eq : (finProdFinEquiv e.1.val,e.2)=(finProdFinEquiv f.1.val,f.2) :=
    finProdFinEquiv.injective (Fin.ext (Nat.succ.inj h))
  exact Prod.ext (Subtype.ext (finProdFinEquiv.injective (congrArg (fun q : Fin (N*N) × Fin 4 => q.1) eq)))
    (congrArg (fun q : Fin (N*N) × Fin 4 => q.2) eq)

theorem descent (e : Cable N) : terminalRow e false+span e=terminalRow e true := by
  have h := ordered e
  unfold span
  omega

theorem depth_pos (e : Cable N) : 0<depth e := Nat.succ_pos _
theorem span_pos (e : Cable N) : 0<span e := Nat.sub_pos_of_lt (ordered e)

theorem steps_eq (e : Cable N) : len e+1=steps e := by
  have h := depth_pos e
  unfold len steps
  omega

def walk (e : Cable N) (t : ℕ) : Point :=
  if t≤depth e then (terminalRow e false,width N+t)
  else if t≤depth e+span e then (terminalRow e false+(t-depth e),width N+depth e)
  else (terminalRow e true,width N+(steps e-t))

def storePos (s : Store N) : Point := ((stripe s.1 s.2.1).val,width N-s.2.2.val)

theorem walk_first (e : Cable N) : walk e 0=storePos (endpoint e false) := by
  simp [walk,storePos,terminalRow,endpoint]

theorem walk_last (e : Cable N) : walk e (steps e)=storePos (endpoint e true) := by
  have dn := depth_pos e
  have sn := span_pos e
  have h : ¬steps e≤depth e+span e := by unfold steps; omega
  have h' : ¬steps e≤depth e := by unfold steps; omega
  simp [walk,h,h',storePos,terminalRow,endpoint]

abbrev Spin (N : ℕ) := Store N ⊕ (Σ e : Cable N, Fin (len e))
abbrev State (N : ℕ) := Spin N → Bool
abbrev Rectangle (N : ℕ) := Fin (N*(width N+1)) × Fin (width N+1+(N*N)*4)

def position : Spin N → Point
  | .inl s => storePos s
  | .inr ⟨e,k⟩ => walk e (k.val+1)

/-- False is the horizontal track, also used inside the patches. -/
def track : Spin N → Bool
  | .inl _ => false
  | .inr ⟨e,k⟩ => decide (depth e < k.val+1 ∧ k.val+1 ≤ depth e+span e)

private theorem internal (e : Cable N) (k : Fin (len e)) :
    0<k.val+1 ∧ k.val+1<steps e := by
  have h := k.isLt
  have z := steps_eq e
  omega

private theorem beyond (e : Cable N) (k : Fin (len e)) : width N < (walk e (k.val+1)).2 := by
  have h := internal e k
  have d := depth_pos e
  unfold walk
  split
  · dsimp only; omega
  · split <;> dsimp only <;> omega

theorem bounds (a : Spin N) :
    (position a).1<N*(width N+1) ∧ (position a).2<width N+1+(N*N)*4 := by
  rcases a with a|⟨e,k⟩
  · exact ⟨(stripe a.1 a.2.1).isLt,by change width N-_ < _; omega⟩
  · have t := (stripe (endpoint e false).1 (endpoint e false).2.1).isLt
    have b := (stripe (endpoint e true).1 (endpoint e true).2.1).isLt
    change terminalRow e false < _ at t
    change terminalRow e true < _ at b
    have d : depth e≤N*N*4 := (depthIndex e).isLt
    have h := descent e
    change (walk e _).1 < _ ∧ (walk e _).2 < _
    unfold walk
    split
    · dsimp only; constructor <;> omega
    · split <;> dsimp only [steps] <;> constructor <;> omega

def place (s : Spin N) : Rectangle N := (⟨(position s).1,(bounds s).1⟩,⟨(position s).2,(bounds s).2⟩)

private theorem store_inj {a b : Store N} (h : storePos a=storePos b) : a=b := by
  have r : (a.1,a.2.1)=(b.1,b.2.1) :=
    finProdFinEquiv.injective (Fin.ext (congrArg (fun p : Point => p.1) h))
  have c := congrArg (fun p : Point => p.2) h
  change width N-a.2.2.val=width N-b.2.2.val at c
  have ca := a.2.2.isLt
  have cb := b.2.2.isLt
  exact Prod.ext (congrArg (fun q : Fin N × Side N => q.1) r)
    (Prod.ext (congrArg (fun q : Fin N × Side N => q.2) r) (Fin.ext (by omega)))

private theorem interior_cases (e : Cable N) (k : Fin (len e)) :
    (walk e (k.val+1)=(terminalRow e false,width N+(k.val+1)) ∧ track (.inr ⟨e,k⟩)=false) ∨
    (depth e<k.val+1 ∧ walk e (k.val+1)=(terminalRow e false+(k.val+1-depth e),width N+depth e) ∧
      track (.inr ⟨e,k⟩)=true) ∨
    (walk e (k.val+1)=(terminalRow e true,width N+(steps e-(k.val+1))) ∧ track (.inr ⟨e,k⟩)=false) := by
  by_cases a : k.val+1≤depth e
  · exact Or.inl ⟨by simp [walk,a],by simp [track,Nat.not_lt_of_ge a]⟩
  by_cases b : k.val+1≤depth e+span e
  · exact Or.inr (Or.inl ⟨by omega,by simp [walk,a,b],by simp [track,b,show depth e<k.val+1 by omega]⟩)
  · exact Or.inr (Or.inr ⟨by simp [walk,a,b],by simp [track,b]⟩)

private theorem aux_same {e f : Cable N} (eq : e=f) (k : Fin (len e)) (l : Fin (len f))
    (vals : k.val=l.val) : (⟨e,k⟩ : Σ g : Cable N, Fin (len g))=⟨f,l⟩ := by
  subst f
  exact congrArg (fun a : Fin (len e) => (⟨e,a⟩ : Σ g : Cable N, Fin (len g))) (Fin.ext vals)

private theorem aux_inj (e f : Cable N) (k : Fin (len e)) (l : Fin (len f))
    (pos : walk e (k.val+1)=walk f (l.val+1))
    (ch : track (.inr ⟨e,k⟩)=track (.inr ⟨f,l⟩)) :
    (⟨e,k⟩ : Σ g : Cable N, Fin (len g))=⟨f,l⟩ := by
  have lastE := (internal e k).2
  have lastF := (internal f l).2
  rcases interior_cases e k with ⟨pe,te⟩|⟨ge,pe,te⟩|⟨pe,te⟩ <;>
    rcases interior_cases f l with ⟨pf,tf⟩|⟨gf,pf,tf⟩|⟨pf,tf⟩ <;>
    rw [te,tf] at ch <;> try contradiction
  all_goals rw [pe,pf] at pos; obtain ⟨r,c⟩ := Prod.mk.inj pos
  · exact aux_same (terminal_inj r).1 k l (by omega)
  · exact Bool.noConfusion (terminal_inj r).2
  · obtain rfl := depth_inj (e:=e) (f:=f) (by omega)
    exact aux_same rfl k l (by omega)
  · exact Bool.noConfusion (terminal_inj r).2
  · obtain rfl := (terminal_inj r).1
    exact aux_same rfl k l (by omega)

theorem layout_injective (N : ℕ) :
    Function.Injective (fun s : Spin N => (position s,track s)) := by
  intro a b h
  have p := congrArg Prod.fst h
  have t := congrArg Prod.snd h
  change position a=position b at p
  change track a=track b at t
  rcases a with a|⟨e,k⟩ <;> rcases b with b|⟨f,l⟩
  · exact congrArg Sum.inl (store_inj p)
  · have c := congrArg (fun q : Point => q.2) p
    have high := beyond f l
    change width N-a.2.2.val=(walk f _).2 at c
    omega
  · have c := congrArg (fun q : Point => q.2) p
    have high := beyond e k
    change (walk e _).2=width N-b.2.2.val at c
    omega
  · exact congrArg Sum.inr (aux_inj e f k l p t)

theorem site_capacity (p : Point) : (Finset.univ.filter (fun s : Spin N => position s=p)).card≤2 := by
  let slot (s : {a : Spin N // position a=p}) := track s.val
  have inj : Function.Injective slot := by
    intro a b eq
    exact Subtype.ext (layout_injective N (Prod.ext (a.property.trans b.property.symm) eq))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective slot inj

theorem area (N : ℕ) : Fintype.card (Rectangle N) = (N*(4*N+1))*(4*N+1+4*N^2) := by
  simp [Rectangle,width]
  ring

def station (e : Cable N) (t : ℕ) (ht : t≤steps e) : Spin N :=
  if zero : t=0 then .inl (endpoint e false) else
    if last : t=steps e then .inl (endpoint e true)
    else .inr ⟨e,⟨t-1,by have := steps_eq e; omega⟩⟩

theorem station_pos (e : Cable N) (t : ℕ) (ht : t≤steps e) : position (station e t ht)=walk e t := by
  unfold station
  split
  · subst t; exact (walk_first e).symm
  · split
    · subst t; exact (walk_last e).symm
    · change walk e (t-1+1)=walk e t
      congr 1
      omega

abbrev Horizontal (N : ℕ) := Fin N × Side N × Fin (width N)
abbrev Vertical (N : ℕ) := Fin N × Fin (width N) × Side N
abbrev CableBond (N : ℕ) := Σ e : Cable N, Fin (len e+1)
abbrev Bond (N : ℕ) := Horizontal N ⊕ Vertical N ⊕ CableBond N

def ends : Bond N → Spin N × Spin N
  | .inl (i,r,c) => (.inl (i,r,c.castSucc),.inl (i,r,c.succ))
  | .inr (.inl (i,r,c)) => (.inl (i,r.castSucc,c),.inl (i,r.succ,c))
  | .inr (.inr ⟨e,j⟩) => (station e j.val (by have := j.isLt; rw [← steps_eq]; omega),
      station e (j.val+1) (by have := j.isLt; rw [← steps_eq]; omega))

def negative : Bond N → Bool
  | .inr (.inr ⟨e,j⟩) => decide (j.val=len e)
  | _ => false

def cost (s : State N) (b : Bond N) :=
  HotChain.mismatch (s (ends b).1) (if negative b then !(s (ends b).2) else s (ends b).2)

theorem unit_cost (s : State N) (b : Bond N) : cost s b ≤ 1 := by
  dsimp only [cost,HotChain.mismatch]
  split_ifs <;> decide

def fieldEquiv (N : ℕ) : Field (@len N) ≃ State N where
  toFun x
    | .inl (i,r,c) => x.1 i r c
    | .inr ⟨e,k⟩ => x.2 e k
  invFun s := (fun i r c => s (.inl (i,r,c)),fun e k => s (.inr ⟨e,k⟩))
  left_inv _ := rfl
  right_inv s := by funext a; rcases a with ⟨i,r,c⟩|⟨e,k⟩ <;> rfl

private theorem sum_line (n : ℕ) (v : Fin (n+2) → Bool) :
    (∑ j : Fin (n+1), HotChain.mismatch (v j.castSucc) (v j.succ)) =
      HotChain.energy n (v 0) (v (Fin.last (n+1))) (fun k => v k.castSucc.succ) := by
  induction n with
  | zero => simp [HotChain.energy]
  | succ n ih =>
    rw [Fin.sum_univ_succ,HotChain.energy]
    exact congrArg (HotChain.mismatch (v 0) (v (0:Fin (n+2)).succ) + ·) (ih (Fin.tail v))

private theorem cable_sum (x : Field (@len N)) (e : Cable N) :
    (∑ j : Fin (len e+1), cost (fieldEquiv N x) (.inr (.inr ⟨e,j⟩))) =
      HotChain.energy (len e) (IsingPatchNetwork.terminal x.1 e false)
        (!(IsingPatchNetwork.terminal x.1 e true)) (x.2 e) := by
  let w (i : Fin (len e+2)) := if i.val=len e+1 then !((fieldEquiv N x) (station e i.val
    (by have := i.isLt; rw [← steps_eq]; omega))) else
    (fieldEquiv N x) (station e i.val (by have := i.isLt; rw [← steps_eq]; omega))
  have item (j : Fin (len e+1)) : cost (fieldEquiv N x) (.inr (.inr ⟨e,j⟩)) =
      HotChain.mismatch (w j.castSucc) (w j.succ) := by
    simp [cost,ends,negative,w,Nat.ne_of_lt j.isLt]
  rw [Finset.sum_congr rfl (fun j _ => item j),sum_line]
  have plus := steps_eq e
  have pos : 0<steps e := by omega
  have middle (k : Fin (len e)) : w k.castSucc.succ=x.2 e k := by
    have lt := k.isLt
    simp [w,station,show k.val+1≠steps e by omega,show k.val≠len e by omega,fieldEquiv]
  have initial : w 0=IsingPatchNetwork.terminal x.1 e false := by simp [w,station,fieldEquiv,endpoint,IsingPatchNetwork.terminal]
  have final : w (Fin.last (len e+1))= !(IsingPatchNetwork.terminal x.1 e true) := by
    simp [w,station,fieldEquiv,endpoint,IsingPatchNetwork.terminal,plus,Nat.ne_of_gt pos]
  rw [initial,final,funext middle]

theorem energy_eq (x : Field (@len N)) : (∑ b : Bond N,cost (fieldEquiv N x) b)=IsingPatchNetwork.energy len x := by
  change (∑ b : Horizontal N ⊕ Vertical N ⊕ CableBond N, cost (fieldEquiv N x) b)=_
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  simp only [cable_sum,IsingPatchNetwork.energy,IsingConsensus.energy,Finset.sum_add_distrib]
  rw [← add_assoc]
  congr 2 <;> simp only [Horizontal,Vertical,Fintype.sum_prod_type,cost,negative,ends,fieldEquiv,
    Equiv.coe_fn_mk,IsingConsensus.line,Bool.false_eq_true,if_false]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_comm

theorem physical_floor (m : ℕ) :
    (∀ s : State (2*m+1), 4*m^2 ≤ ∑ b, cost s b) ∧
    ∃ s : State (2*m+1), (∑ b, cost s b)=4*m^2 := by
  constructor
  · intro s
    obtain ⟨x,rfl⟩ := (fieldEquiv _).surjective s
    rw [energy_eq]
    exact IsingPatchNetwork.lower _ _ _
  · refine ⟨fieldEquiv _ (IsingPatchNetwork.encode len (IsingMarginals.balanced m)),?_⟩
    rw [energy_eq,IsingPatchNetwork.attained]

/-- A lattice segment is identified by its axis and its smaller coordinate. -/
abbrev Segment := Bool × Point

def next (g : Segment) : Point := if g.1 then (g.2.1+1,g.2.2) else (g.2.1,g.2.2+1)
def Fits (g : Segment) (p q : Point) := (g.2=p ∧ next g=q) ∨ (g.2=q ∧ next g=p)

def cableSeg (e : Cable N) (t : ℕ) : Segment :=
  if t<depth e then (false,terminalRow e false,width N+t)
  else if t<depth e+span e then (true,terminalRow e false+(t-depth e),width N+depth e)
  else (false,terminalRow e true,width N+(steps e-(t+1)))

def segment : Bond N → Segment
  | .inl (i,r,c) => (false,(stripe i r).val,width N-(c.val+1))
  | .inr (.inl (i,r,c)) => (true,(stripe i r.castSucc).val,width N-c.val)
  | .inr (.inr ⟨e,j⟩) => cableSeg e j.val

private theorem cable_fits (e : Cable N) (t : ℕ) (bound : t<steps e) :
    Fits (cableSeg e t) (walk e t) (walk e (t+1)) := by
  have dh := depth_pos e
  have sh := span_pos e
  have bottom := descent e
  unfold steps at bound
  unfold Fits
  by_cases a : t<depth e
  · left
    simp [cableSeg,walk,next,a,a.le,show t+1≤depth e by omega,Nat.add_assoc]
  by_cases b : t<depth e+span e
  · left
    simp only [cableSeg,a,b,if_true,if_false,next]
    simp only [walk]
    split_ifs <;> simp only [Prod.mk.injEq,true_and,and_true] <;> omega
  · right
    simp only [cableSeg,a,b,if_false,next,Bool.false_eq_true]
    simp only [walk]
    split_ifs <;> simp only [Prod.mk.injEq,true_and,and_true,steps] <;> omega

theorem fits (b : Bond N) : Fits (segment b) (position (ends b).1) (position (ends b).2) := by
  rcases b with ⟨i,r,c⟩|⟨i,r,c⟩|⟨e,j⟩
  · right
    have hc := c.isLt
    refine ⟨rfl,Prod.ext rfl ?_⟩
    change width N-(c.val+1)+1=width N-c.val
    omega
  · left
    constructor
    · rfl
    · change (r.val+(width N+1)*i.val+1,width N-c.val)=(r.val+1+(width N+1)*i.val,width N-c.val)
      exact Prod.ext (by omega) rfl
  · simp only [ends,station_pos,segment]
    exact cable_fits e j.val (j.isLt.trans_eq (steps_eq e))

theorem unit_distance (b : Bond N) :
    Nat.dist (position (ends b).1).1 (position (ends b).2).1+
      Nat.dist (position (ends b).1).2 (position (ends b).2).2=1 := by
  obtain ⟨p,q⟩|⟨p,q⟩ := fits b
  all_goals rw [←p,←q]; cases h : (segment b).1 <;> simp [next,h,Nat.dist]

private theorem cable_cases (e : Cable N) (t : ℕ) :
    (cableSeg e t=(false,terminalRow e false,width N+t)) ∨
    (depth e≤t ∧ cableSeg e t=(true,terminalRow e false+(t-depth e),width N+depth e)) ∨
    (cableSeg e t=(false,terminalRow e true,width N+(steps e-(t+1)))) := by
  by_cases a : t<depth e
  · exact Or.inl (by simp [cableSeg,a])
  by_cases b : t<depth e+span e
  · exact Or.inr (Or.inl ⟨by omega,by simp [cableSeg,a,b]⟩)
  · exact Or.inr (Or.inr (by simp [cableSeg,a,b]))

private theorem cable_seg_inj {e f : Cable N} (i : Fin (len e+1)) (j : Fin (len f+1))
    (eq : cableSeg e i.val=cableSeg f j.val) : (⟨e,i⟩ : CableBond N)=⟨f,j⟩ := by
  have ie := i.isLt.trans_eq (steps_eq e)
  have jf := j.isLt.trans_eq (steps_eq f)
  rcases cable_cases e i.val with ae|⟨he,ae⟩|ae <;>
    rcases cable_cases f j.val with af|⟨hf,af⟩|af <;> rw [ae,af] at eq
  all_goals obtain ⟨axis,p⟩ := Prod.mk.inj eq
  all_goals try contradiction
  all_goals obtain ⟨r,c⟩ := Prod.mk.inj p
  · obtain rfl := (terminal_inj r).1
    rw [show i=j from Fin.ext (by omega)]
  · exact Bool.noConfusion (terminal_inj r).2
  · obtain rfl := depth_inj (e:=e) (f:=f) (by omega)
    rw [show i=j from Fin.ext (by omega)]
  · exact Bool.noConfusion (terminal_inj r).2
  · obtain rfl := (terminal_inj r).1
    rw [show i=j from Fin.ext (by omega)]

private def inside (N : ℕ) (g : Segment) := if g.1 then g.2.2≤width N else g.2.2<width N

private theorem outside (e : Cable N) (t : ℕ) : ¬inside N (cableSeg e t) := by
  have pos := depth_pos e
  rcases cable_cases e t with p|⟨_,p⟩|p <;> rw [p] <;> simp [inside]
  omega

theorem segment_injective (N : ℕ) : Function.Injective (@segment N) := by
  intro a b eq
  have hor (s : Horizontal N) : inside N (segment (.inl s)) := by
    rcases s with ⟨i,r,c⟩
    have pos := c.isLt
    change width N-(c.val+1)<width N
    omega
  have vert (s : Vertical N) : inside N (segment (.inr (.inl s))) := by
    rcases s with ⟨i,r,c⟩
    exact Nat.sub_le _ _
  rcases a with ⟨i,r,c⟩|⟨i,r,c⟩|⟨e,k⟩ <;> rcases b with ⟨i',r',c'⟩|⟨i',r',c'⟩|⟨f,l⟩
  · have p := congrArg (fun q : Segment => q.2) eq
    have rows : (i,r)=(i',r') := finProdFinEquiv.injective (Fin.ext (congrArg Prod.fst p))
    have cols := congrArg (fun q : Segment => q.2.2) eq
    change width N-(c.val+1)=width N-(c'.val+1) at cols
    have hc := c.isLt; have hc' := c'.isLt
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj rows
    rw [show c=c' from Fin.ext (by omega)]
  · exact Bool.noConfusion (congrArg (fun q : Segment => q.1) eq)
  · exact (outside f l.val (Eq.mp (congrArg (inside N) eq) (hor (i,r,c)))).elim
  · exact Bool.noConfusion (congrArg (fun q : Segment => q.1) eq)
  · have p := congrArg (fun q : Segment => q.2) eq
    have rows : (i,r.castSucc)=(i',r'.castSucc) :=
      finProdFinEquiv.injective (Fin.ext (congrArg Prod.fst p))
    have cols := congrArg (fun q : Segment => q.2.2) eq
    change width N-c.val=width N-c'.val at cols
    have hc := c.isLt; have hc' := c'.isLt
    obtain ⟨rfl,rr⟩ := Prod.mk.inj rows
    obtain rfl := Fin.castSucc_inj.mp rr
    rw [show c=c' from Fin.ext (by omega)]
  · exact (outside f l.val (Eq.mp (congrArg (inside N) eq) (vert (i,r,c)))).elim
  · exact (outside e k.val (Eq.mpr (congrArg (inside N) eq) (hor (i',r',c')))).elim
  · exact (outside e k.val (Eq.mpr (congrArg (inside N) eq) (vert (i',r',c')))).elim
  · exact congrArg (fun t : CableBond N => Sum.inr (Sum.inr t)) (cable_seg_inj k l eq)

private def candidates (p : Point) : Finset Segment :=
  {(false,p),(true,p),(false,p.1,p.2-1),(true,p.1-1,p.2)}

private theorem in_candidates (g : Segment) (p : Point) (h : g.2=p ∨ next g=p) : g∈candidates p := by
  rcases g with ⟨axis,r,c⟩
  rcases h with rfl|rfl <;> cases axis <;> simp [candidates,next]

def siteBonds (N : ℕ) (p : Point) := Finset.univ.filter (fun b : Bond N =>
  position (ends b).1=p ∨ position (ends b).2=p)

/-- Even counting both crossing tracks, at most four interactions meet a
lattice site. Each occupies a different unit segment. -/
theorem site_degree (N : ℕ) (p : Point) : (siteBonds N p).card≤4 := by
  have subset : (siteBonds N p).image segment ⊆ candidates p := by
    intro t h
    obtain ⟨b,hit,rfl⟩ := Finset.mem_image.mp h
    have touches := (Finset.mem_filter.mp hit).2
    apply in_candidates
    rcases fits b with ⟨a,c⟩|⟨a,c⟩ <;> rcases touches with eq|eq <;>
      first | exact Or.inl (a.trans eq) | exact Or.inr (c.trans eq)
  have limit : (candidates p).card≤4 := by
    apply Finset.card_insert_le _ _ |>.trans
    apply Nat.succ_le_succ
    apply Finset.card_insert_le _ _ |>.trans
    apply Nat.succ_le_succ
    exact Finset.card_le_two
  rw [← Finset.card_image_of_injective _ (segment_injective N)]
  exact (Finset.card_le_card subset).trans limit

set_option synthInstance.maxSize 512 in
theorem degree (a : Spin N) :
    (Finset.univ.filter (fun b : Bond N => (ends b).1=a ∨ (ends b).2=a)).card≤4 := by
  apply (Finset.card_le_card _).trans (site_degree N (position a))
  intro b h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp h).2).imp
    (congrArg position) (congrArg position)⟩

private def canonical (p q : Point) : Segment := (decide (p.1≠q.1),min p.1 q.1,min p.2 q.2)

private theorem canonical_fits (g : Segment) (p q : Point) (h : Fits g p q) : canonical p q=g := by
  rcases g with ⟨axis,r,c⟩
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> cases axis <;> simp [canonical,next]

/-- Distinct bond records never connect the same unordered pair of spins. -/
theorem no_parallel {a b : Bond N} (same : ends a=ends b ∨ ends a=(ends b).swap) : a=b := by
  apply segment_injective
  rw [← canonical_fits _ _ _ (fits a),← canonical_fits _ _ _ (fits b)]
  rcases same with eq|eq
  · rw [eq]
  · simp [eq,canonical,min_comm,ne_comm]

end PhysicalPnp.IsingPatchLayout
