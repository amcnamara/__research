import ExtractWhole

/-! A binary formula syntax compiles by a postorder traversal, with
one single-assignment instruction per binary operation. The witness
order is the original order and includes declared unused names. -/
namespace PublicExtraction.Loop.Formula
open Circuit Binary

structure Truth where
  ff : Bit
  ft : Bit
  tf : Bit
  tt : Bit

def Truth.apply (f : Truth) (a b : Bit) : Bit :=
  if a=0 then (if b=0 then f.ff else f.ft)
  else (if b=0 then f.tf else f.tt)

inductive Tree (v : ℕ) where
  | name (i : Fin v)
  | off
  | gate (f : Truth) (l r : Tree v)

variable {v : ℕ}

def eval (x : Bits v) : Tree v → Bit
  | .name i => x i
  | .off => 0
  | .gate f l r => f.apply (eval x l) (eval x r)

def gates : Tree v → ℕ
  | .gate _ l r => gates l + gates r + 1
  | _ => 0

structure Op where
  l : ℕ
  r : ℕ
  f : Truth

structure Block where
  ins : List Op
  out : ℕ

def lower : Tree v → List Op → Block
  | .name i, a => ⟨a,i.val⟩
  | .off, a => ⟨a,v⟩
  | .gate f l r, a =>
    let p := lower l a
    let q := lower r p.ins
    ⟨q.ins ++ [⟨p.out,q.out,f⟩],dst v q.ins.length⟩

def wire (v t i : ℕ) : Fin (dst v t) :=
  if h : i < dst v t then ⟨i,h⟩ else ⟨0,by unfold dst; omega⟩

def diagram (v : ℕ) (a : List Op) (out : ℕ) : Diagram v a.length where
  left i := wire v i.val (a.get i).l
  right i := wire v i.val (a.get i).r
  table i := (a.get i).f.apply
  out := wire v a.length out

def endVal (x : Bits v) (a : List Op) :=
  (diagram v a 0).trace x a.length

theorem common (x : Bits v) {a b : List Op} (p q : ℕ) (t : ℕ)
    (ha : t ≤ a.length) (hb : t ≤ b.length)
    (he : ∀ i, ∀ h : i < t, a[i]'(by omega) = b[i]'(by omega)) :
    (diagram v a p).trace x t = (diagram v b q).trace x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h := ih (by omega) (by omega) (fun i _ => he i (by omega))
    simp only [Diagram.trace,dite_true,show t<a.length by omega,show t<b.length by omega,h]
    funext i
    simp only [diagram,List.get_eq_getElem,he t (by omega)]

theorem keep (x : Bits v) (a b : List Op) (i : ℕ) (hi : i < dst v a.length) :
    endVal x (a++b) i = endVal x a i := by
  have h : a.length ≤ (a++b).length := by simp
  rw [endVal,endVal, Diagram.frozen _ _ h hi]
  rw [common (a:=a++b) (b:=a) x 0 0 a.length h le_rfl
    (fun _ ht => List.getElem_append_left ht)]

theorem next (x : Bits v) (a : List Op) (p : Op)
    (hl : p.l < dst v a.length) (hr : p.r < dst v a.length) :
    endVal x (a++[p]) (dst v a.length) = p.f.apply (endVal x a p.l) (endVal x a p.r) := by
  let D := diagram v (a++[p]) 0
  have h : a.length < (a++[p]).length := by simp
  have h' := common (a:=a++[p]) (b:=a) x 0 0 a.length h.le le_rfl
    (fun _ ht => List.getElem_append_left ht)
  change D.trace x (a++[p]).length _ = _
  have hd : D.trace x (a++[p]).length = D.trace x (a.length+1) :=
    congrArg (D.trace x) (by simp)
  rw [hd, Diagram.trace, dif_pos h]
  unfold D
  simp only [h']
  simp [diagram,wire,hl,hr,endVal]


theorem source (x : Bits v) (a : List Op) (i : ℕ) (hi : i ≤ v) :
    endVal x a i = if h : i < v then x ⟨i,h⟩ else 0 := by
  rw [endVal, Diagram.frozen _ _ (Nat.zero_le _) (by unfold dst; omega)]
  rfl

theorem compiled (x : Bits v) (e : Tree v) (a : List Op) :
    (lower e a).ins.length = a.length + gates e ∧
    (lower e a).out < dst v (lower e a).ins.length ∧
    (∃ b, (lower e a).ins = a ++ b) ∧
    endVal x (lower e a).ins (lower e a).out = eval x e := by
  induction e generalizing a with
  | name i =>
    refine ⟨rfl,by simp [lower,dst]; omega,⟨[],by simp [lower]⟩,?_⟩
    simp [lower,eval,source x a i.val i.isLt.le]
  | off =>
    refine ⟨rfl,by simp [lower,dst]; omega,⟨[],by simp [lower]⟩,?_⟩
    simp [lower,eval,source]
  | gate f l r il ir =>
    obtain ⟨hl,hp,⟨b,hs⟩,he⟩ := il a
    obtain ⟨hr,hq,⟨c,ht⟩,hf⟩ := ir (lower l a).ins
    have bound : (lower l a).out < dst v (lower r (lower l a).ins).ins.length := by
      unfold dst at *; omega
    simp only [lower,gates,eval]
    refine ⟨by simp [hl,hr,Nat.add_assoc],by simp [dst],?_,?_⟩
    · refine ⟨b ++ c ++ [⟨(lower l a).out,(lower r (lower l a).ins).out,f⟩],?_⟩
      rw [ht,hs]
      simp only [List.append_assoc]
    · rw [next _ _ _ bound hq]
      simp only [hf]
      rw [← he]
      congr 1
      rw [ht,keep x _ _ _ hp]



def build (e : Tree v) : Diagram v (lower e []).ins.length :=
  diagram v (lower e []).ins (lower e []).out

def table (e : Tree v) := grid (build e).encode

theorem same (e : Tree v) (x : Bits v) : (build e).accept x ↔ eval x e = 1 := by
  obtain ⟨_,ho,_,hx⟩ := compiled x e []
  unfold Diagram.accept build
  rw [common (a:=(lower e []).ins) (b:=(lower e []).ins) x _ 0 _ le_rfl le_rfl
    (fun _ _ => rfl)]
  have he : (diagram v (lower e []).ins (lower e []).out).out.val = (lower e []).out := by
    simp [diagram,wire,ho]
  rw [he,← hx]; rfl

def length (e : Tree v) := 2 + v + gates e

theorem dimensions (e : Tree v) :
    inputLength (table e) ≤ (length e)^7 := by
  have hn := (compiled (fun _ => 0) e []).1
  simp only [List.length_nil,zero_add] at hn
  rw [table,inputLength,grid_length,spanSize,hn]
  have h : 2 ≤ length e := by unfold length; omega
  have hu : 2+4*gates e+v ≤ 2^2*length e := by unfold length; omega
  calc
    _ ≤ 2*(2^2*length e)*(2^2*length e) := by gcongr
    _ = 2^5*(length e)^2 := by ring
    _ ≤ (length e)^5*(length e)^2 := by gcongr
    _ = _ := by rw [← pow_add]

#print axioms same
#print axioms dimensions



/-- Charge a traversal at each constructor, plus a length scan and
append with copying at each joining instruction. -/
def trips : Tree v → ℕ → ℕ
  | .gate _ l r, k =>
    let t := k + gates l
    trips l k + trips r t + 1 + 2*(t + gates r + 1)
  | _, _ => 1

theorem travel (e : Tree v) (k : ℕ) :
    trips e k ≤ (2*gates e+1)*(2*(k+gates e)+3) := by
  induction e generalizing k with
  | name | off => simp [trips,gates]
  | gate f l r il ir =>
    let u := 2*(k+gates (.gate f l r))+3
    have hl : trips l k ≤ (2*gates l+1)*u := by
      apply (il _).trans
      gcongr; simp only [u,gates]; omega
    have hr : trips r (k+gates l) ≤ (2*gates r+1)*u := by
      apply (ir _).trans
      gcongr; simp only [u,gates]; omega
    have hs : 1+2*(k+gates l+gates r+1) ≤ u := by simp only [u,gates]; omega
    rw [trips]
    calc
      _ = trips l k + trips r (k+gates l) + (1+2*(k+gates l+gates r+1)) := by ring
      _ ≤ (2*gates l+1)*u + (2*gates r+1)*u + u := by gcongr
      _ = _ := by simp only [u,gates]; ring

def setup (e : Tree v) :=
  trips e 0 + 3*(gates e + 1)*(inputLength (table e) + 1)

theorem setup_le (e : Tree v) : setup e ≤ (length e)^14 := by
  have h : 2 ≤ length e := by unfold length; omega
  have hh : 2*length e ≤ (length e)^2 := by rw [pow_two]; gcongr
  have hu : 4*length e ≤ (length e)^3 := by
    rw [pow_succ]; gcongr
    exact (Nat.pow_le_pow_left h 2)
  have h₁ : 2*gates e+1 ≤ (length e)^2 := by unfold length at *; omega
  have h₂ : 2*(0+gates e)+3 ≤ (length e)^2 := by unfold length at *; omega
  have h₃ : 3*(gates e+1) ≤ (length e)^3 := by unfold length at *; omega
  have h₄ : inputLength (table e)+1 ≤ (length e)^8 := by
    have hp : 0 < (length e)^7 := by positivity
    rw [pow_succ]
    nlinarith [dimensions e]
  have vl := (travel e 0).trans (Nat.mul_le_mul h₁ h₂)
  rw [← pow_add] at vl
  have vr := Nat.mul_le_mul h₃ h₄
  rw [← pow_add] at vr
  have a := Nat.pow_le_pow_right (by omega : 0<length e) (by decide : 2+2 ≤ 13)
  have b := Nat.pow_le_pow_right (by omega : 0<length e) (by decide : 3+8 ≤ 13)
  rw [setup,pow_succ]
  nlinarith [vl.trans a,vr.trans b]



open scoped BigOperators
open Schedule Prepared Prepared.Whole

def Bounded (T : SearchCode) (d : ℕ) :=
  ∀ v (e : Tree v), budget T (table e) ≤ (length e)^d ∧
    ∀ s : List Bit, s.length = budget T (table e) →
      setup e + toll T (table e) s ≤ (length e)^d ∧
      ∀ y, Binary.run T (table e) s = some y → ∃ x, eval x e = 1 ∧ List.ofFn x = y

def Finds (T : SearchCode) :=
  ∀ v (e : Tree v), (∃ x, eval x e = 1) →
    1/2 ≤ 𝔼 w : Bits (budget T (table e)), found (Binary.run T (table e) (List.ofFn w))

theorem bounded {T : SearchCode} {d : ℕ} (hc : Checked T d) :
    Bounded T (14+7*d+1) := by
  intro v e
  have le := Nat.pow_le_pow_left (dimensions e) d
  rw [← pow_mul] at le
  have h : 2 ≤ length e := by unfold length; omega
  have ha : (length e)^14 + (length e)^(7*d) ≤ (length e)^(14+7*d+1) := by
    have h₁ := Nat.pow_le_pow_right (by omega : 0<length e)
      (by omega : 14 ≤ 14+7*d)
    have h₂ := Nat.pow_le_pow_right (by omega : 0<length e)
      (by omega : 7*d ≤ 14+7*d)
    rw [pow_succ _ (14+7*d)]
    exact (Nat.add_le_add h₁ h₂).trans (by rw [← mul_two]; gcongr)
  obtain ⟨hp,hs⟩ := hc _ _ (build e)
  refine ⟨(hp.trans le).trans ((Nat.le_add_left _ _).trans ha),?_⟩
  intro s hl
  obtain ⟨ht,hv⟩ := hs _ hl
  refine ⟨(Nat.add_le_add (setup_le e) (ht.trans le)).trans ha,?_⟩
  intro y hy
  obtain ⟨x,hx,h⟩ := hv y hy
  exact ⟨x,(same e x).mp hx,h⟩

theorem finds {T : SearchCode} (hr : Recovers T) : Finds T := by
  rintro v e ⟨x,hx⟩
  exact hr _ _ (build e) ⟨x,(same e x).mpr hx⟩

theorem search (P C : Machine.Code) (c : ℕ) (D B W : ℕ → ℕ)
    (hp : ∀ n, 3 ≤ n → c ≤ n → 0 < D n)
    (hd : Poly D) (hb : Poly B) (hw : Poly W) :
    ∃ T : SearchCode, ∃ d, Uniform T d ∧ Checked T d ∧ Bounded T (14+7*d+1) ∧
      ∀ L : Strings, Writes P L W → ∀ u : Odd.Multiplication,
        Performance C (view L) (Odd.tag u) c D B → Finds T := by
  obtain ⟨T,d,hu,hc,h⟩ := fromString P C c D B W hp hd hb hw
  exact ⟨T,d,hu,hc,bounded hc,fun L hl u he => finds (h L hl u he)⟩

#print axioms setup_le
#print axioms bounded
#print axioms finds
#print axioms search

end PublicExtraction.Loop.Formula
