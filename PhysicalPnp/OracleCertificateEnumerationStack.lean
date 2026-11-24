import PhysicalPnp.ConeLoaderTable
import PhysicalPnp.MachineReduction
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! A finite bank of stacks on one ordinary tape. To perform one stack
instruction the head walks from the origin to the first unused square
of the chosen track, performs the edit, and returns to the origin. -/
namespace PhysicalPnp.OracleCertificateEnumeration.Stack

open ConeLoader

inductive Edit (A : Type) where
  | keep | push (value : A) | drop
  deriving Fintype

def Edit.apply : Edit A → List A → List A
  | .keep,s => s | .push a,s => a::s | .drop,s => s.tail

structure Op (R A K : Type) where
  reg : R
  act : Option A → Edit A × K

abbrev Bank (R A : Type) := R → List A
abbrev Program (R A Q Z : Type) := Q → Op R A (Q ⊕ Z)
abbrev Graph (R A Q : Type) := Program R A Q Bool

def next [DecidableEq R] (G : Program R A Q Z) (q : Q) (b : Bank R A) :
    (Q ⊕ Z) × Bank R A :=
  let r := (G q).reg
  let step := (G q).act (b r).head?
  (step.2,Function.update b r (step.1.apply (b r)))

inductive Path [DecidableEq R] (G : Program R A Q Z) :
    (Q ⊕ Z) → Bank R A → ℕ → (Q ⊕ Z) → Bank R A → Prop
  | nil (q b) : Path G q b 0 q b
  | step {q b t last out} :
    Path G (next G q b).1 (next G q b).2 t last out → Path G (.inl q) b (t+1) last out

theorem Path.join [DecidableEq R] {G : Program R A Q Z} {p q r : Q ⊕ Z}
    {a b c : Bank R A} {s t : ℕ} (first : Path G p a s q b)
    (second : Path G q b t r c) : Path G p a (s+t) r c := by
  induction first with
  | nil => simpa using second
  | @step q b u z out _ ih =>
    rw [show (u+1)+t = (u+t)+1 by omega]
    exact .step (ih second)

@[ext] structure Cell (R A : Type) where
  home : Bool
  slot : R → Option A

instance [Fintype R] [DecidableEq R] [Fintype A] : Fintype (Cell R A) :=
  Fintype.ofEquiv (Bool × (R → Option A)) ⟨fun p => ⟨p.1,p.2⟩,fun c => (c.home,c.slot),fun _=>rfl,fun _=>rfl⟩

inductive Mode (R A Q : Type) where
  | boot | seek (q : Q) (previous : Option A) | erase (r : R) (next : Q ⊕ Bool)
  | home (next : Q ⊕ Bool)
  deriving Fintype

def label : (Q ⊕ Bool) → Mode R A Q ⊕ Bool
  | .inl q => .inl (.seek q none) | .inr b => .inr b

def paint [DecidableEq R] (c : Cell R A) (r : R) (a : Option A) : Cell R A :=
  {c with slot := Function.update c.slot r a}

private def incoming [DecidableEq R] (input : R) (encode : Bool → A) (m : Mark) : Cell R A :=
  ⟨false,fun r => if r=input then match m with | .bit b => some (encode b) | _ => none else none⟩

def table [DecidableEq R] (G : Graph R A Q) (start : Q) (input : R) (encode : Bool → A) :
    Table (Mode R A Q) (Cell R A) where
  start := .boot
  input := incoming input encode
  act
    | .boot,c => ⟨.stay,.inl (.seek start none),{c with home:=true}⟩
    | .seek q prev,c =>
      let op := G q
      match c.slot op.reg with
      | some a => ⟨.right,.inl (.seek q (some a)),c⟩
      | none =>
        let (e,k) := op.act prev
        match e with
        | .keep => ⟨.stay,.inl (.home k),c⟩
        | .push a => ⟨.stay,.inl (.home k),paint c op.reg (some a)⟩
        | .drop => if prev.isSome then ⟨.left,.inl (.erase op.reg k),c⟩ else ⟨.stay,.inl (.home k),c⟩
    | .erase r k,c => ⟨.stay,.inl (.home k),paint c r none⟩
    | .home k,c => if c.home then ⟨.stay,label k,c⟩ else ⟨.left,.inl (.home k),c⟩

private def bits (s : List A) : ℤ → Option A
  | .negSucc _ => none | .ofNat n => s.reverse[n]?

private def memory (b : Bank R A) (z : ℤ) : Cell R A :=
  ⟨decide (z=0),fun r => bits (b r) z⟩

private def frame (b : Bank R A) (z : ℤ) (q : Mode R A Q ⊕ Bool) :
    Frame (Mode R A Q) (Cell R A) := ⟨z,q,memory b⟩

private theorem bits_push (s : List A) (a : A) :
    bits (a::s) = Function.update (bits s) (s.length : ℤ) (some a) := by
  funext z
  cases z with
  | negSucc k => simp [bits,Function.update_apply]
  | ofNat k =>
    by_cases before : k < s.length
    · have inside : k < s.reverse.length := by simpa using before
      simp [bits,List.getElem?_append_left inside,Function.update_apply,Nat.ne_of_lt before]
    · have past : s.reverse.length ≤ k := by simpa using Nat.le_of_not_gt before
      rw [bits,List.reverse_cons,List.getElem?_append_right past]
      by_cases eq : k=s.length
      · subst k; simp
      · have skip : 1 ≤ k-s.reverse.length := by simpa using (show 1 ≤ k-s.length by omega)
        simp [bits,Function.update_apply,eq,List.getElem?_eq_none (by simpa using skip : [a].length ≤ k-s.reverse.length),
          List.getElem?_eq_none past]
        omega

private theorem write [DecidableEq R] (b : Bank R A) (r : R) (s : List A) (z : ℤ) (a : Option A)
    (updated : bits s = Function.update (bits (b r)) z a) :
    Function.update (memory b) z (paint (memory b z) r a) = memory (Function.update b r s) := by
  funext j
  apply Cell.ext
  · by_cases eq : j=z <;> simp [memory,paint,Function.update_apply,eq]
  · funext v
    by_cases er : v=r <;> by_cases ez : j=z <;>
      simp [memory,paint,Function.update_apply,er,ez,updated]

private theorem write_pop [DecidableEq R] (b : Bank R A) (r : R) (a : A) (s : List A)
    (h : b r=a::s) :
    Function.update (memory b) (s.length:ℤ) (paint (memory b s.length) r none) =
      memory (Function.update b r s) := by
  apply write
  rw [h,bits_push,Function.update_idem]
  have blank : bits s (s.length:ℤ)=none := by simp [bits]
  rw [←blank,Function.update_eq_self]

private theorem first (P : Table Q A) (c : Frame Q A) (t : ℕ) :
    P.run c (t+1) = P.run (P.step c) t := by
  simpa only [Nat.one_add,Table.run] using P.run_add c 1 t

private def previous (s : List A) : ℕ → Option A
  | 0 => none | i+1 => s.reverse[i]?

private theorem at_end (s : List A) : previous s s.length = s.head? := by
  cases s with
  | nil => rfl
  | cons a s =>
    simp [previous,List.getElem?_append_right (le_refl s.reverse.length)]

section Hardware
variable [DecidableEq R] (G : Graph R A Q) (start : Q) (input : R) (encode : Bool → A)
private abbrev P := table G start input encode

private theorem search (q : Q) (b : Bank R A) (i : ℕ) (fits : i ≤ (b (G q).reg).length) :
    (P G start input encode).run (frame b 0 (.inl (.seek q none))) i =
      frame b i (.inl (.seek q (previous (b (G q).reg) i))) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have inside : i < (b (G q).reg).reverse.length := by simpa using (show i < (b (G q).reg).length by omega)
    rw [Table.run,ih (by omega)]
    simp [frame,Table.step,P,table,memory,bits,List.getElem?_eq_getElem inside,previous,Direction.offset,
      Function.update_eq_self]

private theorem return_home (q : Q ⊕ Bool) (b : Bank R A) (i : ℕ) :
    (P G start input encode).run (frame b i (.inl (.home q))) (i+1) = frame b 0 (label q) := by
  induction i with
  | zero => simp [Table.run,Table.step,P,table,frame,memory,Direction.offset]
  | succ i ih =>
    rw [first]
    convert ih using 2
    have nz : (i:ℤ)+1 ≠ 0 := by omega
    simp [Table.step,P,table,frame,memory,Direction.offset,nz]

private theorem call (q : Q) (b : Bank R A) :
    ∃ u ≤ 2*(b (G q).reg).length+3,
      (P G start input encode).run (frame b 0 (.inl (.seek q none))) u =
        frame (next G q b).2 0 (label (next G q b).1) := by
  let r := (G q).reg
  let s := b r
  have arrived := search G start input encode q b s.length le_rfl
  rw [at_end] at arrived
  have empty : (memory b (s.length:ℤ)).slot r = none := by simp [memory,bits,s]
  let k := ((G q).act s.head?).2
  cases h : ((G q).act s.head?).1 with
  | keep =>
    have used : (G q).act s.head? = (.keep,k) := Prod.ext h rfl
    have edge : (P G start input encode).step (frame b s.length (.inl (.seek q s.head?))) =
        frame b s.length (.inl (.home k)) := by
      simp only [P,Table.step,table,frame,show (G q).reg=r from rfl,empty,used,
        Direction.offset,add_zero,Function.update_eq_self]
    refine ⟨(s.length+1)+(s.length+1),by change _≤2*s.length+3; omega,?_⟩
    rw [Table.run_add]
    conv_lhs => arg 2; rw [Table.run,arrived,edge]
    rw [return_home]
    simp only [next,show (G q).reg=r from rfl,show b r=s from rfl,used,Edit.apply,
      show Function.update b r s=b from Function.update_eq_self ..]
  | push a =>
    have used : (G q).act s.head? = (.push a,k) := Prod.ext h rfl
    let new := Function.update b r (a::s)
    have painting := write b r (a::s) s.length (some a) (bits_push s a)
    have edge : (P G start input encode).step (frame b s.length (.inl (.seek q s.head?))) =
        frame new s.length (.inl (.home k)) := by
      simp only [P,Table.step,table,frame,show (G q).reg=r from rfl,empty,used,
        Direction.offset,add_zero,painting,new]
    refine ⟨(s.length+1)+(s.length+1),by change _≤2*s.length+3; omega,?_⟩
    rw [Table.run_add]
    conv_lhs => arg 2; rw [Table.run,arrived,edge]
    rw [return_home]
    simp only [next,show (G q).reg=r from rfl,show b r=s from rfl,used,Edit.apply,new]
  | drop =>
    have used : (G q).act s.head? = (.drop,k) := Prod.ext h rfl
    cases l : s with
    | nil =>
      have edge : (P G start input encode).step (frame b s.length (.inl (.seek q s.head?))) =
          frame b s.length (.inl (.home k)) := by
        simp only [P,Table.step,table,frame,show (G q).reg=r from rfl,empty,used]
        simp only [show s.head?.isSome=false by simp [l],Bool.false_eq_true,if_false,Direction.offset,
          add_zero,Function.update_eq_self]
      refine ⟨(s.length+1)+(s.length+1),by change _≤2*s.length+3; omega,?_⟩
      rw [Table.run_add]
      conv_lhs => arg 2; rw [Table.run,arrived,edge]
      rw [return_home]
      have same : Function.update b r s.tail = b := by
        rw [show s.tail=s by rw [l]; rfl]
        exact Function.update_eq_self ..
      simp only [next,show (G q).reg=r from rfl,show b r=s from rfl,used,Edit.apply,same]
    | cons a t =>
      have before : (s.length:ℤ)+(-1) = (t.length:ℤ) := by simp [l]
      have edge : (P G start input encode).step (frame b s.length (.inl (.seek q s.head?))) =
          frame b t.length (.inl (.erase r k)) := by
        simp only [P,Table.step,table,frame,show (G q).reg=r from rfl,empty,used]
        simp only [show s.head?.isSome=true by simp [l],if_true,Direction.offset,before,
          Function.update_eq_self]
      have painting := write_pop b r a t l
      have erase : (P G start input encode).step (frame b t.length (.inl (.erase r k))) =
          frame (Function.update b r t) t.length (.inl (.home k)) := by
        simp only [P,Table.step,table,frame,Direction.offset,add_zero,painting]
      refine ⟨((s.length+1)+1)+(t.length+1),by change _≤2*s.length+3; simp [l]; omega,?_⟩
      rw [Table.run_add]
      conv_lhs => arg 2; rw [Table.run,Table.run,arrived,edge,erase]
      rw [return_home]
      simp only [next,show (G q).reg=r from rfl,show b r=s from rfl,used,Edit.apply,
        show s.tail=t by rw [l]; rfl]

/-- Stack tops are at the right-hand end of their physical tracks.
The initial input stack therefore holds the raw bits in reverse order. -/
def load (input : R) (encode : Bool → A) (x : Word) : Bank R A :=
  Function.update (fun _=>[]) input (x.reverse.map encode)

private theorem load_memory (x : Word) :
    Function.update (incoming input encode ∘ layout x []) 0
        {incoming input encode (layout x [] 0) with home:=true} = memory (load input encode x) := by
  funext j
  apply Cell.ext
  · by_cases ez : j=0 <;> simp [Function.update_apply,memory,incoming,ez,Function.comp_def]
  · funext r
    have raw : (incoming input encode (layout x [] j)).slot r = bits (load input encode x r) j := by
      by_cases er : r=input
      · subst r
        cases j with
        | negSucc k => simp [incoming,layout,bits]
        | ofNat k =>
          by_cases old : k < x.length
          · have lt : k < (x.map Mark.bit).length := by simpa using old
            simp [incoming,layout,load,bits,List.getElem?_append_left lt,List.getElem?_eq_getElem old,
              List.getElem?_map,show ¬(k:ℤ)<0 by omega]
          · have far : (x.map Mark.bit).length ≤ k := by simp; omega
            simp only [incoming,layout,load,bits,Function.update_self,←List.map_reverse,List.reverse_reverse,
              Int.ofNat_eq_natCast,Int.natCast_nonneg,not_lt.mpr (Int.natCast_nonneg _),if_false,
              Int.toNat_natCast,List.map_nil,List.append_nil,List.getElem?_append_right far,
              List.getElem?_map,List.getElem?_eq_none (Nat.le_of_not_gt old),Option.map_none,if_true,List.length_map]
            cases (k-x.length) <;> rfl
      · cases j <;> simp [load,incoming,bits,er]
    by_cases ez : j=0
    · subst j; exact raw
    · simpa only [memory,Function.update_of_ne ez,Function.comp_apply] using raw

private theorem boot (x : Word) :
    (P G start input encode).step ((P G start input encode).initial x) =
      frame (load input encode x) 0 (label (.inl start)) := by
  change Frame.mk _ _ _=Frame.mk _ _ _
  simp only [P,Table.step,Table.initial,table,Function.comp_apply,Direction.offset,zero_add,frame,label]
  exact congrArg (Frame.mk (Q:=Mode R A Q) 0 (.inl (.seek start none))) (load_memory input encode x)

theorem height_next (q : Q) (b : Bank R A) (h : ℕ) (bound : ∀r,(b r).length ≤ h) :
    ∀ r,((next G q b).2 r).length ≤ h+1 := by
  intro r
  by_cases er : r=(G q).reg
  · subst r
    simp only [next,Function.update_self]
    have size := bound (G q).reg
    cases ((G q).act (b (G q).reg).head?).1 <;> simp [Edit.apply] <;> omega
  · simpa [next,Function.update_of_ne er] using (bound r).trans (Nat.le_succ h)

private theorem follows {q k : Q ⊕ Bool} {a b : Bank R A} {t : ℕ} (path : Path G q a t k b) (h : ℕ)
    (bound : ∀ r,(a r).length ≤ h) :
    ∃u ≤ t*(2*(h+t)+3),(P G start input encode).run (frame a 0 (label q)) u = frame b 0 (label k) := by
  induction path generalizing h with
  | nil => exact ⟨0,by simp,rfl⟩
  | @step q a t last b rest ih =>
    obtain ⟨s,hs,one⟩ := call G start input encode q a
    obtain ⟨u,hu,rest⟩ := ih (h+1) (height_next G q a h bound)
    refine ⟨s+u,?_,by rw [Table.run_add,show label (R:=R) (A:=A) (.inl q)=Sum.inl (.seek q none) from rfl,one,rest]⟩
    have first : s ≤ 2*(h+(t+1))+3 := by have := bound (G q).reg; omega
    rw [show h+1+t=h+(t+1) by omega] at hu
    calc s+u ≤ (2*(h+(t+1))+3) + t*(2*(h+(t+1))+3) := Nat.add_le_add first hu
      _ = (t+1)*(2*(h+(t+1))+3) := by ring

noncomputable def machine [Fintype R] [Fintype A] [Fintype Q] : Machine :=
  (P G start input encode).machine (Fintype.equivFin _) (Fintype.equivFin _)

/-- End-to-end native cost, from the ordinary original input tape,
including the boot transition and every stack scan and return. -/
theorem compiled_path [Fintype R] [Fintype A] [Fintype Q] (x : Word) (t : ℕ) (v : Bool) (b : Bank R A)
    (path : Path G (.inl start) (load input encode x) t (.inr v) b) :
    ∃u ≤ 1+t*(2*(x.length+t)+3), let M := machine G start input encode
      (M.run (M.initial x []) u).control = .halt v := by
  obtain ⟨u,budget,run⟩ := follows G start input encode path x.length (fun r => by
    by_cases er : r=input <;> simp [load,Function.update_apply,er])
  refine ⟨1+u,by omega,?_⟩
  apply (P G start input encode).machine_halts (Fintype.equivFin _) (Fintype.equivFin _) x
  rw [Table.run_add,show (P G start input encode).run ((P G start input encode).initial x) 1 =
    frame (load input encode x) 0 (label (.inl start)) from boot ..,run]
  rfl

end Hardware
end PhysicalPnp.OracleCertificateEnumeration.Stack
