import PhysicalPnp.BinarySATProgram

/-! A finite left-to-right tagger designates numeral starts on the raw tape.
Four read-only cursors compare every pair of designated suffixes. Unequal
spellings with the same numerical value are treated as a collision, including
arbitrarily many redundant high zero digits. -/
namespace PhysicalPnp.WiringCurve.Native.Pairs

open BinarySATProgram (fields piece firstDigit rest)
open BinarySATGrammar (address)
open BinarySATWindows (window)
open private parts from PhysicalPnp.BinarySATProgram

structure Tags (Q : Type) where
  start : Q
  step : Q→Bool→Q
  marked : Q→Bool

def labels (p : Tags Q) : Q→Word→List ℕ
  | _,[]=>[]
  | q,b::xs=>let tail:=labels p (p.step q b) xs
              if p.marked q then address (b::xs)::tail else tail

def distinct (p : Tags Q) (x : Word) := decide (labels p p.start x).Nodup

inductive Reg | a | b | l | r deriving Fintype,DecidableEq
inductive Mode (Q : Type) | outer (q : Q) | inner (nextA q : Q) | names (nextA nextB : Q)
  deriving Fintype
inductive Edit | nextA | startB | nextB | compare | digits (l r : Bool)

def edit : Edit→BinarySATWindows.Change Reg
  | .nextA,.a=>(.a,.one)
  | .startB,.b=>(.a,.one)
  | .nextB,.b=>(.b,.one)
  | .compare,.l=>(.a,.stay)
  | .compare,.r=>(.b,.stay)
  | .digits b _,.l=>(.l,if b then .two else .stay)
  | .digits _ b,.r=>(.r,if b then .two else .stay)
  | _,i=>(i,.stay)

def act (p : Tags Q) : Mode Q→(Reg→Mark×Mark)→Bool ⊕ Mode Q × Edit
  | .outer q,h=>match (h .a).1 with
    | .bit b=>if p.marked q then .inr (.inner (p.step q b) (p.step q b),.startB)
              else .inr (.outer (p.step q b),.nextA)
    | _=>.inl true
  | .inner a q,h=>match (h .b).1 with
    | .bit b=>if p.marked q then .inr (.names a (p.step q b),.compare)
              else .inr (.inner a (p.step q b),.nextB)
    | _=>.inr (.outer a,.nextA)
  | .names a b,h=>
    let l:=piece (h .l);let r:=piece (h .r)
    if l.isNone && r.isNone then .inl false
    else if l.getD false != r.getD false then .inr (.inner a b,.nextB)
    else .inr (.names a b,.digits l.isSome r.isSome)

def program (p : Tags Q) : BinarySATWindows.Program Reg (Mode Q) where
  start:=.outer p.start
  act q h:=match act p q h with | .inl b=>.stop b | .inr (q,e)=>.next q (edit e)

structure Snap where
  a : Word
  b : Word
  l : Word
  r : Word

private def showAt (s : Snap) : BinarySATCursors.Streams Reg
  | .a=>fields s.a []
  | .b=>fields s.b []
  | .l=>fields s.l []
  | .r=>fields s.r []

private def update (s : Snap) : Edit→Snap
  | .nextA=>{s with a:=s.a.tail}
  | .startB=>{s with b:=s.a.tail}
  | .nextB=>{s with b:=s.b.tail}
  | .compare=>{s with l:=s.a,r:=s.b}
  | .digits a b=>{s with l:=if a then s.l.drop 2 else s.l,r:=if b then s.r.drop 2 else s.r}

private def Ready (s : Snap) : Edit→Prop
  | .nextA|.startB=>s.a≠[]
  | .nextB=>s.b≠[]
  | .compare=>True
  | .digits a b=>(a=true → 2≤s.l.length) ∧ (b=true → 2≤s.r.length)

private theorem one {x : Word} (h : x≠[]) : (fields x []).tail=fields x.tail [] := by cases x <;> simp_all
private theorem two {x : Word} (h : 2≤x.length) : (fields x []).tail.tail=fields (x.drop 2) [] := by
  rcases x with _|⟨b,_|⟨c,t⟩⟩ <;> simp_all

private theorem moves (s : Snap) (e) (h : Ready s e) :
    BinarySATWindows.update (edit e) (showAt s)=showAt (update s e) := by
  funext i;cases e with
  | nextA|startB|nextB=>cases i <;> first | rfl | exact one h
  | compare=>cases i <;> rfl
  | digits a b=>cases i <;> first | rfl | (cases a <;> first | rfl | exact two (h.1 rfl)) |
                                  (cases b <;> first | rfl | exact two (h.2 rfl))

abbrev Halt (p : Tags Q) (q : Mode Q) (s : Snap) (ans : Bool) (bound : ℕ) :=
  ∃t≤bound,BinarySATWindows.Runs (program p) q (showAt s) t ans

private theorem widen {t u} (h : t≤u) (more : Halt p q s b t) : Halt p q s b u :=
  let ⟨z,sz,hz⟩:=more;⟨z,sz.trans h,hz⟩

private theorem stop {p : Tags Q} {q s b t} (a : act p q (window ∘ showAt s)=.inl b) (pos : 0<t) : Halt p q s b t :=
  ⟨1,pos,.halt (by simp [program,a])⟩

private theorem step {p : Tags Q} {q q' s b e bound} (a : act p q (window ∘ showAt s)=.inr (q',e))
    (ready : Ready s e) (tail : Halt p q' (update s e) b bound) : Halt p q s b (bound+1) := by
  obtain ⟨t,c,h⟩:=tail;exact ⟨t+1,by omega,.next (q':=q') (f:=edit e) (by simp [program,a]) (moves s e ready ▸ h)⟩

private theorem names_act (p : Tags Q) (a b : Q) (s : Snap) :
    act p (.names a b) (window ∘ showAt s)=
     if (firstDigit s.l).isNone && (firstDigit s.r).isNone then .inl false
     else if (firstDigit s.l).getD false != (firstDigit s.r).getD false then .inr (.inner a b,.nextB)
     else .inr (.names a b,.digits (firstDigit s.l).isSome (firstDigit s.r).isSome) := by
  simp only [act,Function.comp_apply,showAt,BinarySATProgram.piece_fields]

private theorem digit_len (x : Word) (h : (firstDigit x).isSome=true) : 2≤x.length := by
  rcases x with _|⟨(_|_),_ | ⟨_,_⟩⟩ <;> simp_all [firstDigit]

private theorem names (p : Tags Q) (a b : Q) (s : Snap) (ans : Bool) (t : ℕ)
    (present : s.b≠[])
    (equal : address s.l=address s.r → ans=false)
    (unequal : address s.l≠address s.r → ∀l r,Halt p (.inner a b) ⟨s.a,s.b.tail,l,r⟩ ans t) :
    Halt p (.names a b) s ans (s.l.length+s.r.length+1+t) := by
  have act_:=names_act p a b s
  by_cases ends:((firstDigit s.l).isNone && (firstDigit s.r).isNone)=true
  · obtain ⟨le,re⟩:=Bool.and_eq_true_iff.mp ends
    have same:address s.l=address s.r:=(BinarySATProgram.address_stop (Option.isNone_iff_eq_none.mp le)).trans
      (BinarySATProgram.address_stop (Option.isNone_iff_eq_none.mp re)).symm
    rw [equal same];apply stop (by simpa [ends] using act_);omega
  · by_cases dif:(firstDigit s.l).getD false≠(firstDigit s.r).getD false
    · have ne:address s.l≠address s.r:=by
        rw [BinarySATProgram.address_bit s.l,BinarySATProgram.address_bit s.r]
        exact fun bad=>dif ((parts ..).mp bad).1
      apply widen (by omega : t+1≤_)
      exact step (q':=.inner a b) (e:=.nextB) (by simpa [ends,dif] using act_) present (unequal ne s.l s.r)
    · have eqD:=not_ne_iff.mp dif
      have same:address s.l=address s.r ↔ address (rest s.l)=address (rest s.r):=by
        rw [BinarySATProgram.address_bit s.l,BinarySATProgram.address_bit s.r,parts];simp [eqD]
      have shrinking: (rest s.l).length+(rest s.r).length<s.l.length+s.r.length:=by
        have either:(firstDigit s.l).isSome ∨ (firstDigit s.r).isSome:=by
          cases l:firstDigit s.l <;> cases r:firstDigit s.r <;> simp_all
        rcases either with l|r
        · have := BinarySATProgram.rest_lt l;have := BinarySATProgram.rest_le s.r;omega
        · have := BinarySATProgram.rest_lt r;have := BinarySATProgram.rest_le s.l;omega
      let u:Snap:=⟨s.a,s.b,rest s.l,rest s.r⟩
      have recur:=names p a b u ans t present (fun h=>equal (same.mpr h)) (fun h=>unequal (fun ex=>h (same.mp ex)))
      have cost : u.l.length+u.r.length+1+t+1≤s.l.length+s.r.length+1+t:=by dsimp [u];omega
      apply widen cost
      exact step (q':=.names a b) (e:=.digits (firstDigit s.l).isSome (firstDigit s.r).isSome)
        (by simpa [ends,dif] using act_) ⟨digit_len _,digit_len _⟩ recur
termination_by s.l.length+s.r.length

private def fresh (p : Tags Q) (v : ℕ) (q : Q) (x : Word) := decide (v∉labels p q x)
private def pairCost (L : ℕ) := 2*L+3
private def outerCost (L n : ℕ) := n*((L+1)*pairCost L+3)+1
private def innerCost (L n rest : ℕ) := n*pairCost L+1+rest

private theorem inner (p : Tags Q) (A : Word) (qa : Q) (L : ℕ) (ans : Bool) (budget : ℕ)
    (starts : A≠[]) (ha : A.length≤L)
    (back : ∀x l r,Halt p (.outer qa) ⟨A.tail,x,l,r⟩ ans budget)
    (B : Word) (qb : Q) (l r : Word) (hb : B.length≤L) :
    Halt p (.inner qa qb) ⟨A,B,l,r⟩ (fresh p (address A) qb B && ans) (innerCost L B.length budget) := by
  induction B generalizing qb l r with
  | nil=>
    simp only [List.length_nil]
    rw [show fresh p (address A) qb []=true by simp [fresh,labels],Bool.true_and,show innerCost L (0 : ℕ) budget=budget+1 by simp [innerCost,Nat.add_comm]]
    exact step (e:=.nextA) (q':=.outer qa) (by simp [act,Function.comp_apply,showAt,window,fields]) starts (back [] l r)
  | cons b bs ih=>
    have hl:bs.length≤L:=by simp at hb;omega
    let q:=p.step qb b
    have following (u v):=ih q u v hl
    cases mark:p.marked qb
    · have read:fresh p (address A) qb (b::bs)=fresh p (address A) q bs:=by simp [fresh,labels,mark,q]
      rw [read]
      apply widen (by simp only [innerCost,pairCost,List.length_cons,Nat.add_mul,Nat.one_mul];omega : innerCost L bs.length budget+1≤_)
      exact step (e:=.nextB) (q':=.inner qa q) (by simp [act,showAt,window,fields,mark,q]) (by simp [Ready]) (following l r)
    · let target:=fresh p (address A) qb (b::bs) && ans
      have ifSame (eq : address A=address (b::bs)) : target=false:=by simp [target,fresh,labels,mark,eq]
      have ifDiff (ne : address A≠address (b::bs)) : target=(fresh p (address A) q bs && ans):=by
        simp [target,fresh,labels,mark,ne,q]
      have checked_:=names p qa q ⟨A,b::bs,A,b::bs⟩ target (innerCost L bs.length budget) (by simp) ifSame
        (fun ne u v=>by rw [ifDiff ne];exact following u v)
      have cost:A.length+(b::bs).length+1+innerCost L bs.length budget+1≤innerCost L (b::bs).length budget:=by
        simp only [innerCost,pairCost,List.length_cons,Nat.add_mul,Nat.one_mul];simp only [List.length_cons] at hb;omega
      apply widen cost
      exact step (e:=.compare) (q':=.names qa q) (by simp [act,showAt,window,fields,mark,q]) trivial checked_

private theorem outer (p : Tags Q) (L : ℕ) (xs : Word) (q : Q) (B l r : Word) (room : xs.length≤L) :
    Halt p (.outer q) ⟨xs,B,l,r⟩ (decide (labels p q xs).Nodup) (outerCost L xs.length) := by
  induction xs generalizing q B l r with
  | nil=>apply stop (by simp [act,showAt,window,fields,labels]);simp [outerCost]
  | cons d ds ih=>
    let q':=p.step q d
    have hl:ds.length≤L:=by simp at room;omega
    have more (B l r):=ih q' B l r hl
    cases mark:p.marked q
    · simp only [labels,mark,Bool.false_eq_true,if_false]
      apply widen (by simp only [outerCost,List.length_cons,Nat.succ_mul];omega : outerCost L ds.length+1≤_)
      exact step (e:=.nextA) (q':=.outer q') (by simp [act,showAt,window,fields,mark,q']) (by simp [Ready]) (more B l r)
    · have more_:=inner p (d::ds) q' L (decide (labels p q' ds).Nodup) (outerCost L ds.length) (by simp) room more ds q' l r hl
      have same:decide (labels p q (d::ds)).Nodup=(fresh p (address (d::ds)) q' ds && decide (labels p q' ds).Nodup):=by
        apply Bool.eq_iff_iff.mpr;simp [fresh,labels,mark,q']
      rw [same]
      have paid:innerCost L ds.length (outerCost L ds.length)+1≤outerCost L (d::ds).length:=by
        have h:=Nat.mul_le_mul_right (pairCost L) hl
        simp only [innerCost,outerCost,List.length_cons,Nat.add_mul,Nat.one_mul];omega
      apply widen paid
      exact step (e:=.startB) (q':=.inner q' q') (by simp [act,showAt,window,fields,mark,q']) (by simp [Ready]) more_

noncomputable def machine [Fintype Q] (p : Tags Q) := BinarySATWindows.machine (program p)
noncomputable def clock : Polynomial ℕ := 16*(Polynomial.X+2)^4

/-- All increasing pairs of raw positions participate. The bound charges
the single physical head; the alphabet and tagger are fixed in advance. -/
theorem native [Fintype Q] (p : Tags Q) (x : Word) :
    ((machine p).run ((machine p).initial x []) (clock.eval x.length)).control=.halt (distinct p x) := by
  obtain ⟨t,cap,run⟩:=outer p x.length x p.start x x x (by rfl)
  have init:showAt ⟨x,x,x,x⟩=(fun _ : Reg=>BinarySATCursors.raw x []):=by funext k;cases k <;> rfl
  rw [init] at run
  apply (machine p).halt_persists _ _ (BinarySATWindows.runs _ x [] run)
  simp only [clock,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_add,Polynomial.eval_X,List.length_nil,Nat.add_zero]
  calc _≤2*(2*outerCost x.length x.length)*(x.length+2):=by gcongr
       _≤16*(x.length+2)^4:=by unfold outerCost pairCost;ring_nf;omega

theorem inP [Fintype Q] (p : Tags Q) : InP (distinct p) := ⟨machine p,clock,native p⟩

end PhysicalPnp.WiringCurve.Native.Pairs
