import PhysicalPnp.IncidenceBagColorSATWriter
import Mathlib.Data.Nat.BinaryRec

/-! A self-delimiting graph word starts with the unary vertex count followed
by zero. Each successive pair of fixed-width little-endian numbers is an
edge. Indexed work includes writing both endpoints bit by bit. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Emit

open ClauseEnergyPolynomial (Meter)

def digits : ℕ→ℕ→Word
  | 0,_=>[]
  | w+1,i=>decide (i%2=1)::digits w (i >>> 1)

@[simp] theorem digits_length (w i : ℕ) : (digits w i).length=w := by
  induction w generalizing i <;> simp_all [digits]

theorem digits_value (w i : ℕ) (fits : i<2^w) : (digits w i).foldr Nat.bit 0=i := by
  induction w generalizing i with
  | zero=>simp at fits; simp [digits,fits]
  | succ w ih=>
    have bound : i >>> 1<2^w := by
      rw [Nat.shiftRight_eq_div_pow,pow_one]; rw [pow_succ] at fits; omega
    change Nat.bit _ ((digits w (i >>> 1)).foldr Nat.bit 0)=_
    rw [ih _ bound,Nat.bit_decide_mod_two_eq_one_shiftRight_one]

def body (width : ℕ) : Links ℕ→Meter Word
  | []=>⟨[],1⟩
  | (i,j)::es=>
    let tail:=body width es
    ⟨digits width i ++ (digits width j ++ tail.value),tail.work+12*(width+1)⟩

theorem body_cost (w : ℕ) (es : Links ℕ) :
    (body w es).value.length=2*w*es.length ∧ (body w es).work=1+12*(w+1)*es.length := by
  induction es with
  | nil=>simp [body]
  | cons e es ih=>
    obtain ⟨i,j⟩:=e
    simp only [body,List.length_append,digits_length,List.length_cons,ih.1,ih.2]
    constructor <;> ring

def spell (x : Word) : Meter Word :=
  let g:=run x
  let payload:=body g.next.size g.edges
  ⟨List.replicate g.next true ++ false :: payload.value,g.work+payload.work+4*g.next+5⟩

private theorem split_header (n : ℕ) (ys : Word) :
    ((List.replicate n true ++ false::ys).takeWhile id).length=n ∧
    (List.replicate n true ++ false::ys).drop (n+1)=ys := by
  induction n with
  | zero=>simp
  | succ n ih=>simp [List.replicate_succ,List.takeWhile,ih.1,ih.2]

def readEdges (w : ℕ) : ℕ→Word→Links ℕ
  | 0,_=>[]
  | k+1,bs=>
    let tail:=bs.drop w
    ((bs.take w).foldr Nat.bit 0,(tail.take w).foldr Nat.bit 0)::readEdges w k (tail.drop w)

private theorem split_digits (w i : ℕ) (ys : Word) :
    (digits w i ++ ys).take w=digits w i ∧ (digits w i ++ ys).drop w=ys := by
  have h : (digits w i).length=w:=digits_length ..
  have pair : (digits w i ++ ys).take (digits w i).length=digits w i ∧
      (digits w i ++ ys).drop (digits w i).length=ys:=by simp
  simpa only [h] using pair

theorem read_body (w : ℕ) (es : Links ℕ) (bounds : ∀e∈es,e.1<2^w ∧ e.2<2^w) :
    readEdges w es.length (body w es).value=es := by
  induction es with
  | nil=>rfl
  | cons e es ih=>
    obtain ⟨i,j⟩:=e
    obtain ⟨a,b⟩:=bounds (i,j) (by simp)
    simp only [List.length_cons,body,readEdges,(split_digits ..).1,(split_digits ..).2,
      digits_value w i a,digits_value w j b,ih (fun e he=>bounds e (by simp [he]))]

def readWord (x : Word) : ℕ×Links ℕ :=
  let n:=(x.takeWhile id).length
  let rest:=x.drop (n+1)
  (n,readEdges n.size (rest.length/(2*n.size)) rest)

private theorem run_positive (x : Word) : 0<(run x).next := by
  rw [(run_exact x).1,raw]
  cases SpectralRawFormula.parse x with
  | none=>change 0<4; decide
  | some p=>change 0<3+p.names.length*2+(bank p.formula).fresh; omega

theorem read_spell (x : Word) : readWord (spell x).value=((raw x).sites,numeric (raw x)) := by
  obtain ⟨v,e⟩:=run_exact x
  have width : 0<(run x).next.size:=Nat.size_pos.mpr (run_positive x)
  have bound (u) (hu : u∈(run x).edges) : u.1<2^(run x).next.size ∧ u.2<2^(run x).next.size := by
    rw [e] at hu
    obtain ⟨z,_,rfl⟩:=List.mem_map.mp hu
    exact ⟨z.1.isLt.trans (v ▸ Nat.lt_size_self _),z.2.isLt.trans (v ▸ Nat.lt_size_self _)⟩
  simp only [readWord,spell,(split_header ..).1,(split_header ..).2,(body_cost ..).1]
  rw [Nat.mul_div_cancel_left _ (by omega : 0<2*(run x).next.size),read_body _ _ bound,v,e]

theorem spell_length (x : Word) :
    (spell x).value.length=(raw x).sites+1+2*(raw x).sites.size*(raw x).edges.length := by
  simp only [spell,List.length_append,List.length_replicate,List.length_cons,(body_cost ..).1,
    (run_exact x).1,(run_exact x).2,numeric,rename,List.length_map]; omega

theorem spell_work (x : Word) : (spell x).work≤2000*(x.length+1)^3 := by
  have main:=run_work x
  obtain ⟨v,e⟩:=raw_size x
  have vs : (run x).next≤2*x.length+4:=(run_exact x).1 ▸ v
  have es : (run x).edges.length≤3*x.length+6 := by
    simpa only [(run_exact x).2,numeric,rename,List.length_map] using e
  have bits : (run x).next.size≤2*x.length+4 :=
    ((Nat.size_le (m:=(run x).next) (n:=(run x).next)).mpr Nat.lt_two_pow_self).trans vs
  have area:=Nat.mul_le_mul (Nat.succ_le_succ bits) es
  change (run x).work+(body (run x).next.size (run x).edges).work+4*(run x).next+5≤_
  rw [(body_cost ..).2]
  nlinarith only [main,vs,area,Nat.zero_le (x.length^2),Nat.zero_le (x.length^3),Nat.zero_le x.length]

end PhysicalPnp.IncidenceBag.Color.SAT.Emit
