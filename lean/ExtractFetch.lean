import ExtractChecked

/-! Physical preprocessing with a partial bit printer. A consumer can only
emit an answer after the addresses on its actual path have responded.
All fifteen ports, including the last, may carry ordinary data. -/
namespace PublicExtraction
namespace Machine.Fetch
open Loop

abbrev Panel := Fin 15 → ℕ → ℕ → ℕ → Option Bit

variable (C : Code)

def next (p : Panel) (s : Config C.n) (coin : Bit) : Option (Config C.n) :=
  match C.halt s.state with
  | some _ => some s
  | none =>
    match p (C.port s.state) s.i s.j s.k with
    | none => none
    | some bit =>
      let a := C.step s.state s.left.head? s.right.head? bit coin
      some ⟨a.state,update a.left s.left,update a.right s.right,
        shift a.i s.i,shift a.j s.j,shift a.k s.k⟩

def run (p : Panel) (s : Stream) : ℕ → Option (Config C.n)
  | 0 => some C.start
  | i+1 => (run p s i).bind fun x => next C p x (s i)

def result (p : Panel) (s : Stream) (t : ℕ) :=
  (run C p s t).bind fun x => C.halt x.state

inductive Phase (n : ℕ) where
  | ready (u : Fin (n+1))
  | data (u : Fin (n+1))
  | walk (u : Fin (n+1)) (a : Fin 3)
  | finish (u : Fin (n+1)) (a : Fin 3)
  | stuck

open Phase

/-- Eight phases per original state, plus one waiting state. The concrete
coding keeps the original start state at zero. -/
def size := 8*(C.n+1)

def index : Phase C.n → Fin (size C + 1)
  | ready u => ⟨8*u.val,by unfold size; omega⟩
  | Phase.data u => ⟨8*u.val+1,by unfold size; omega⟩
  | walk u k => ⟨8*u.val+2+k.val,by unfold size; omega⟩
  | finish u k => ⟨8*u.val+5+k.val,by unfold size; omega⟩
  | stuck => ⟨size C,by omega⟩

def decode (i : Fin (size C + 1)) : Phase C.n :=
  if h : i.val / 8 < C.n+1 then
    let u : Fin (C.n+1) := ⟨i.val/8,h⟩
    if i.val % 8 = 0 then ready u
    else if i.val % 8 = 1 then Phase.data u
    else if ha : i.val % 8 < 5 then walk u ⟨i.val%8-2, by omega⟩
    else finish u ⟨i.val%8-5,by omega⟩
  else stuck

@[simp] theorem decoded (x : Phase C.n) : decode C (index C x) = x := by
  cases x <;> simp only [decode,index,size]
  all_goals split_ifs <;> first
    | omega
    | rfl
    | simp only [ready.injEq,Phase.data.injEq,walk.injEq,finish.injEq,Fin.ext_iff]
      omega

@[simp] theorem initial : index C (ready 0) = 0 := rfl

def halt : Phase C.n → Option Bit
  | ready u => C.halt u
  | _ => none

def port : Phase C.n → Fin 15
  | ready u | Phase.data u => C.port u
  | _ => 0

def step (p : Phase C.n) (l r : Option Bit) (b w : Bit) : Step (size C) :=
  match p with
  | ready u => ⟨index C (if b = 1 then Phase.data u else stuck),0,0,0,0,1⟩
  | Phase.data u =>
    let a := C.step u l r b w
    ⟨index C (walk a.state a.k),a.left,a.right,a.i,a.j,2⟩
  | walk u k => ⟨index C (finish u k),0,0,0,0,k⟩
  | finish u k => ⟨index C (ready u),0,0,0,0,k⟩
  | stuck => ⟨index C stuck,0,0,0,0,0⟩

def double : Code where
  n := size C
  halt x := halt C (decode C x)
  port x := port C (decode C x)
  step x := step C (decode C x)

def track (p : Panel) : Bus := fun d i j k =>
  let z := p d i j (k/2)
  if k%2 = 0 then if z.isSome then 1 else 0 else z.getD 0

@[simp] theorem screen (p : Panel) (d i j k) :
    track p d i j (2*k) = if (p d i j k).isSome then 1 else 0 := by
  simp [track]

@[simp] theorem payload (p : Panel) (d i j k) :
    track p d i j (2*k+1) = (p d i j k).getD 0 := by
  simp [track,show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega]

theorem motion (k : Fin 3) (i : ℕ) : shift k (shift k (2*i)) = 2*shift k i := by
  unfold shift
  split_ifs <;> omega

def expand (s : Config C.n) : Config (double C).n :=
  ⟨index C (ready s.state),s.left,s.right,s.i,s.j,2*s.k⟩

def linked : Option (Config C.n) → Config (double C).n → Prop
  | none,y => y.state = index C stuck
  | some x,y => y = expand C x

def four (p : Panel) (y : Config (double C).n) (w : Bit) :=
  let f := fun a => (double C).advance (track p) a w
  f (f (f (f y)))

theorem stopped (p : Panel) (y : Config (double C).n)
    (h : y.state = index C stuck) (w : Bit) :
    ((double C).advance (track p) y w).state = index C stuck := by
  simp only [Code.advance,h,double,decoded,halt,step]

theorem stay (i : ℕ) : shift 0 i = i := rfl
theorem inc (i : ℕ) : shift 1 i = i+1 := rfl
theorem back (i : ℕ) : shift 2 (i+1) = i := rfl
theorem still (s : List Bit) : update 0 s = s := rfl

theorem one (p : Panel) (x : Config C.n) (w : Bit) :
    linked C (next C p x w) (four C p (expand C x) w) := by
  cases hy : C.halt x.state with
  | some b =>
    simp only [four,double,Code.advance,next,expand,decoded,halt,hy,linked]
  | none =>
    cases hz : p (C.port x.state) x.i x.j x.k with
    | none =>
      have h : ((double C).advance (track p) (expand C x) w).state = index C stuck := by
        simp [Code.advance,expand,double,port,step,halt,hy,hz]
      simp only [next,hy,hz,linked]
      exact stopped C p _ (stopped C p _ (stopped C p _ h w) w) w
    | some bit =>
      simp only [next,hy,hz,linked,four,expand,double,Code.advance,decoded,
        halt,port,step,screen,Option.isSome_some,ite_true,still,stay,inc,back,payload,
        Option.getD_some,motion]

def spread (s : Stream) : Stream := fun i => s (i / 4)

theorem related (p : Panel) (s : Stream) (t : ℕ) :
    linked C (run C p s t) ((double C).exec (track p) (spread s) (4*t)) := by
  induction t with
  | zero =>
    change (double C).start = expand C C.start
    simp only [Code.start,expand,initial,Nat.mul_zero]
  | succ i ih =>
    let y := (double C).exec (track p) (spread s) (4*i)
    have hex : (double C).exec (track p) (spread s) (4*(i+1)) =
        four C p y (s i) := by
      rw [Nat.mul_succ]
      simp only [Code.exec,spread,four,y,show (4*i+3)/4=i by omega,
        show (4*i+2)/4=i by omega,show (4*i+1)/4=i by omega,show (4*i)/4=i by omega]
    rw [hex,run]
    change linked C (run C p s i) y at ih
    cases hx : run C p s i with
    | none =>
      rw [hx] at ih
      exact stopped C p _ (stopped C p _ (stopped C p _ (stopped C p y ih _) _) _) _
    | some x =>
      rw [hx] at ih
      change y = expand C x at ih
      rw [ih]
      exact one C p x _

theorem simulate (p : Panel) (s : Stream) (t : ℕ) :
    (double C).out (track p) (spread s) (4*t) = result C p s t := by
  have h := related C p s t
  unfold result Code.out
  cases hx : run C p s t with
  | none =>
    rw [hx] at h
    simp only [linked] at h
    rw [h]
    simp [double,halt]
  | some x =>
    rw [hx] at h
    simp only [linked] at h
    rw [h]
    simp [expand,double,halt]

#print axioms simulate

end Machine.Fetch
end PublicExtraction
