import ExtractPhysical

/-! From a sequential writer to an addressed printer. The output is the
left stack, top first, with the first input head returned to zero. The
other head positions and the right stack may be arbitrary. -/
namespace PublicExtraction
namespace Loop.Prepared.Whole
open Machine Source Schedule

inductive Phase (n : ℕ) where
  | work (u : Fin (n+1))
  | column
  | page
  | scan
  | zero
  | one

open Phase
variable (P : Code)

def enc : Phase P.n → Fin (P.n+5+1)
  | work u => ⟨u.val, by omega⟩
  | column => ⟨P.n+1,by omega⟩
  | page => ⟨P.n+2,by omega⟩
  | scan => ⟨P.n+3,by omega⟩
  | zero => ⟨P.n+4,by omega⟩
  | one => ⟨P.n+5,by omega⟩

def dec (x : Fin (P.n+5+1)) : Phase P.n :=
  if h : x.val < P.n+1 then work ⟨x.val,h⟩
  else if x.val=P.n+1 then column
  else if x.val=P.n+2 then page
  else if x.val=P.n+3 then scan
  else if x.val=P.n+4 then zero else one

@[simp] theorem correct (s : Phase P.n) : dec P (enc P s) = s := by
  cases s <;> simp only [dec,enc] <;> split_ifs <;> first | rfl | omega

def port : Phase P.n → Fin 15
  | work u => if (P.halt u).isSome then 4 else P.port u
  | column => 6
  | page => 7
  | _ => 5

def stationary (s : Phase P.n) : Step (P.n+5) := ⟨enc P s,0,0,0,0,0⟩

def act (s : Phase P.n) (l r : Option Bit) (b : Bit) : Step (P.n+5) :=
  match s with
  | work u =>
    if (P.halt u).isSome then stationary P (if b=0 then column else zero)
    else
      let a := P.step u l r (if (P.port u).val < 4 then b else 0) 0
      ⟨enc P (work a.state),a.left,a.right,a.i,a.j,a.k⟩
  | column => stationary P (if b=0 then page else zero)
  | page => stationary P (if b=0 then scan else zero)
  | scan =>
    match l with
    | none => stationary P zero
    | some v => if b=0 then stationary P (if v=0 then zero else one)
      else ⟨enc P scan,1,0,1,0,0⟩
  | _ => stationary P zero

def halt : Phase P.n → Option Bit
  | zero => some 0
  | one => some 1
  | _ => none

def cell : Code where
  n := P.n+5
  port x := port P (dec P x)
  halt x := halt P (dec P x)
  step x l r b _ := act P (dec P x) l r b

def embed (x : Config P.n) : Config (P.n+5) :=
  ⟨enc P (work x.state),x.left,x.right,x.i,x.j,x.k⟩

variable {n : ℕ} (G : Form (Fin n)) (a : Bits (Print.answer n))
    (d : Fin 15) (i j k : ℕ)

theorem mask (z : Fin 15) (u v w : ℕ) :
    (if z.val < 4 then addressed (Print.public G a) d i j k z u v w else 0) =
      Print.public G a z u v w := by
  by_cases h : z.val < 4
  · simp [addressed,h,show z.val≠4 by omega,show z.val≠5 by omega,
      show z.val≠6 by omega,show z.val≠7 by omega]
  simp only [h,if_false,Print.public,restrict]
  split_ifs <;> first | rfl | omega

theorem carry (t : ℕ) :
    ∃ u ≤ t, (cell P).exec (addressed (Print.public G a) d i j k) (fun _ => 0) u =
      embed P (P.exec (Print.public G a) (fun _ => 0) t) := by
  induction t with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    obtain ⟨u,hu,he⟩ := ih
    rw [Code.exec]
    cases hs : P.halt (P.exec (Print.public G a) (fun _ => 0) t).state with
    | some b => exact ⟨u,by omega,by rw [Code.advance,hs]; exact he⟩
    | none =>
      refine ⟨u+1,by omega,?_⟩
      rw [Code.exec,he]
      simp only [Code.advance,embed,cell,correct,port,halt,act,hs,Option.isSome_none,
        Bool.false_eq_true,if_false,mask]

#print axioms carry


variable (a₀ : Bus) (r : List Bit) (v w : ℕ)

def loc (s : Phase P.n) (l : List Bit) (u : ℕ) : Config (cell P).n :=
  ⟨enc P s,l,r,u,v,w⟩

def path (P : Code) (a₀ : Bus) (d : Fin 15) (i j k : ℕ) :=
  (cell P).exec (addressed a₀ d i j k) (fun _ => 0)

theorem follow {h : ℕ} {x : Config (cell P).n} (hs : path P a₀ d i j k h = x) :
    path P a₀ d i j k (h+1) = (cell P).advance (addressed a₀ d i j k) x 0 := by
  rw [← hs]; rfl

@[simp] theorem port4 (u v w : ℕ) : addressed a₀ d i j k 4 u v w =
    if u < d.val then 1 else 0 := rfl
@[simp] theorem port5 (u v w : ℕ) : addressed a₀ d i j k 5 u v w =
    if u < i then 1 else 0 := rfl
@[simp] theorem port6 (u v w : ℕ) : addressed a₀ d i j k 6 u v w =
    if u < j then 1 else 0 := rfl
@[simp] theorem port7 (u v w : ℕ) : addressed a₀ d i j k 7 u v w =
    if u < k then 1 else 0 := rfl

theorem access (l : List Bit) (u h : ℕ) (le : u ≤ i)
    (hs : path P a₀ d i j k h = loc P r v w scan l u) :
    ∃ t ≤ h+l.length+1, panel (cell P) a₀ t d i j k = some (l.getD (i-u) 0) := by
  induction l generalizing u h with
  | nil =>
    refine ⟨h+1,by simp,?_⟩
    change (cell P).halt (path P a₀ d i j k (h+1)).state = _
    rw [follow P d i j k a₀ hs]
    simp [Code.advance,cell,loc,act,halt,stationary]
  | cons z l ih =>
    rcases le.eq_or_lt with hu | hu
    · refine ⟨h+1,by simp,?_⟩
      change (cell P).halt (path P a₀ d i j k (h+1)).state = _
      rw [follow P d i j k a₀ hs,hu]
      rcases cases_bit z with rfl|rfl <;>
        simp [Code.advance,cell,loc,act,halt,stationary,port]
    · have hn : path P a₀ d i j k (h+1) = loc P r v w scan l (u+1) := by
        rw [follow P d i j k a₀ hs]
        simp [Code.advance,cell,loc,act,halt,port,hu,shift,update]
      obtain ⟨t,ht,hv⟩ := ih (u+1) (h+1) hu hn
      refine ⟨t,by rw [List.length_cons]; omega,?_⟩
      rw [show i-u=i-(u+1)+1 by omega]
      exact hv

#print axioms access



def line (l : List Bit) : Bus := fun z x y w =>
  if z.val = 0 ∧ y = 0 ∧ w = 0 then l.getD x 0 else 0

theorem serve (l : List Bit) (s : Fin (P.n+1)) (b : Bit) (h : ℕ)
    (done : P.halt s = some b) (hs : path P a₀ d i j k h = loc P r v w (work s) l 0) :
    ∃ t ≤ h+l.length+4, panel (cell P) a₀ t d i j k = some (line l d i j k) := by
  have h₁ := follow P d i j k a₀ hs
  by_cases hd : 0 < d.val
  · refine ⟨h+1,by omega,?_⟩
    change (cell P).halt (path P a₀ d i j k (h+1)).state = _
    rw [h₁]
    simp [Code.advance,cell,loc,act,port,halt,stationary,done,hd,line,hd.ne']
  have h₂ : path P a₀ d i j k (h+1) = loc P r v w column l 0 := by
    rw [h₁]
    simp [Code.advance,cell,loc,act,port,halt,stationary,done,hd,shift,update]
  have h₃ := follow P d i j k a₀ h₂
  by_cases hj : 0 < j
  · refine ⟨h+2,by omega,?_⟩
    change (cell P).halt (path P a₀ d i j k (h+1+1)).state = _
    rw [h₃]
    simp [Code.advance,cell,loc,act,port,halt,stationary,hj,line,hj.ne']
  have h₄ : path P a₀ d i j k (h+2) = loc P r v w page l 0 := by
    rw [show h+2=h+1+1 by rfl,h₃]
    simp [Code.advance,cell,loc,act,port,halt,stationary,hj,shift,update]
  have h₅ := follow P d i j k a₀ h₄
  by_cases hk : 0 < k
  · refine ⟨h+3,by omega,?_⟩
    change (cell P).halt (path P a₀ d i j k (h+2+1)).state = _
    rw [h₅]
    simp [Code.advance,cell,loc,act,port,halt,stationary,hk,line,hk.ne']
  have h₆ : path P a₀ d i j k (h+3) = loc P r v w scan l 0 := by
    rw [show h+3=h+2+1 by rfl,h₅]
    simp [Code.advance,cell,loc,act,port,halt,stationary,hk,shift,update]
  obtain ⟨t,ht,hv⟩ := access P d i j k a₀ r v w l 0 (h+3) (by omega) h₆
  exact ⟨t,by omega,by simpa [line,show d.val=0 by omega,show j=0 by omega,show k=0 by omega] using hv⟩

#print axioms serve



abbrev Strings := ∀ n, Form (Fin n) → Bits (Print.answer n) → List Bit

def view (L : Strings) : View := fun m H a => line (L m H a)

def Writes (L : Strings) (W : ℕ → ℕ) :=
  ∀ m, 3 ≤ m → ∀ H : Form (Fin m), Ordered H → ∀ a,
    let x := P.exec (Print.public H a) (fun _ => 0) (W m)
    (∃ b, P.halt x.state = some b) ∧ x.i = 0 ∧ x.left = L m H a

theorem charged {L : Strings} {W : ℕ → ℕ} (hw : Writes P L W) :
    Effective (cell P) (view L) (fun m => W m + W m + 4) := by
  intro m hm H ho a d i j k
  let x := P.exec (Print.public H a) (fun _ => 0) (W m)
  obtain ⟨⟨b,hb⟩,hi,hl⟩ := hw m hm H ho a
  change x.i = 0 at hi
  change x.left = _ at hl
  obtain ⟨u,hu,he⟩ := carry P H a d i j k (W m)
  change path P (Print.public H a) d i j k u = embed P x at he
  have step : path P (Print.public H a) d i j k u =
      loc P x.right x.j x.k (work x.state) x.left 0 := by
    rw [he,embed,hi]; rfl
  obtain ⟨t,ht,hs⟩ := serve P d i j k (Print.public H a) x.right x.j x.k
    x.left x.state b u hb step
  have len : x.left.length ≤ W m := (P.storage _ _ _).1
  rw [hl] at hs
  exact improves (cell P) _ (show t ≤ W m+W m+4 by omega) _ _ _ _ _ hs

theorem fromString (C : Code) (c : ℕ) (D B W : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n)
    (hd : Poly D) (hb : Poly B) (hw : Poly W) :
    ∃ T : SearchCode, ∃ d, Circuit.Uniform T d ∧ Binary.Checked T d ∧
      ∀ L : Strings, Writes P L W → ∀ u : Odd.Multiplication,
        Performance C (view L) (Odd.tag u) c D B → Binary.Recovers T := by
  obtain ⟨T,d,hu,hc,h⟩ :=
    physicalSearch (cell P) C c D B _ hp hd hb ((hw.add hw).add (Poly.const 4))
  exact ⟨T,d,hu,hc,fun L hL => h (view L) (charged P hL)⟩

#print axioms charged
#print axioms fromString

end Loop.Prepared.Whole
end PublicExtraction
