import ExtractLoopGate
import ExtractOffsets

/-! Construction of a public request inside the finite expression language.
Each branch is a separate addressable port. Indices outside the logical
field are checked before they are used. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


theorem Reads.choose {P : X → Prop} [∀ x, Decidable (P x)] {a b : X → Bit}
    (hp : Knows r P) (ha : Reads r a) (hb : Reads r b) :
    Reads r (fun x => if P x then a x else b x) := by
  apply (hp.choose ha.val hb.val).congr
  intro x; by_cases he : P x <;> simp [he]

theorem Reads.bound {n i : X → ℕ} (hn : Has r n) (hi : Has r i)
    {f : ∀ x, i x < n x → Bit}
    (yes : Reads (part r (fun x => i x < n x)) fun y => f y.1 y.2) :
    Reads r (fun x => if h : i x < n x then f x h else 0) := by
  apply (hi.lt hn).splitBit
  · exact yes.congr fun x => (dif_pos x.2).symm
  · exact (Reads.const 0).congr fun x => by rw [dif_neg x.2]

theorem Idx.below {n i : X → ℕ} (hi : Has r i) :
    Idx (part r (fun x => i x < n x)) (n := fun y => n y.1) (fun y => ⟨i y.1,y.2⟩) :=
  hi.sub

def request (e : Env) (K l o c w : ℕ) (p : Fin (widthTag (count e.n K))) :=
  question (active e.matrix K) ((Layout.history _).get e.stream o)
    (maskAt e.stream _ l o c p) (e.stream w)

set_option maxRecDepth 2048
set_option maxHeartbeats 450000 in
theorem publicData {K l o c w i j k : X → ℕ}
    {p : ∀ x, Fin (widthTag (count (r x).n (K x)))} {d : X → Fin 15}
    (hK : Has r K) (hl : Has r l) (ho : Has r o) (hc : Has r c) (hw : Has r w)
    (hp : Idx r p) (hd : Has r fun x => (d x).val)
    (hi : Has r i) (hj : Has r j) (hk : Has r k) :
    Reads r fun x => Machine.data (request (r x) (K x) (l x) (o x) (c x) (w x) (p x))
      (d x) (i x) (j x) (k x) := by
  have hn := (Has.size r).count hK
  have hu := hn.header ho
  have hm := hn.q.minus (Has.const 1)
  simp only [Machine.data,request,question]
  apply Reads.choose (hd.lt (Has.const 8))
  · apply Reads.bound hn hi
    apply Reads.bound hn.sub hj.sub
    apply Reads.bound hn.sub.sub hk.sub.sub
    exact (active_table hK.sub.sub.sub (Idx.below hi).sub.sub (Idx.below hj.sub).sub
      (Idx.below hk.sub.sub)
      (hd.sub.sub.sub.unpack (i := fun _ : _ => (0 : Fin 3)) (Has.const 0))
      (hd.sub.sub.sub.unpack (i := fun _ : _ => (1 : Fin 3)) (Has.const 1))
      (hd.sub.sub.sub.unpack (i := fun _ : _ => (2 : Fin 3)) (Has.const 2))).bit
  apply Reads.choose (hd.eq (Has.const 8)) (hi.lt hn).bit
  apply Reads.choose (hd.eq (Has.const 9)) (hi.lt hu.1).bit
  apply Reads.choose (hd.eq (Has.const 10)) (hi.lt hu.2).bit
  apply Reads.choose (hd.eq (Has.const 11))
  · apply Reads.bound hm hi
    exact hn.sub.constantRow ho.sub (Idx.below hi)
  apply Reads.choose (hd.eq (Has.const 12))
  · apply Reads.bound hm hi
    apply Reads.bound hn.sub hj.sub
    exact hn.sub.sub.slopeRow ho.sub.sub (Idx.below hi).sub (Idx.below hj.sub)
  apply Reads.choose (hd.eq (Has.const 13))
  · apply Reads.bound hn.width hi
    exact hn.sub.maskAt hl.sub ho.sub hc.sub (Idx.below hi) hp.sub
  exact Reads.stream hw

#print axioms publicData

abbrev Access (X : Type) := X × Fin 15 × ℕ × ℕ × ℕ

def ports (r : X → Env) (u : Access X) :=
  (r u.1).cell u.2.1.val u.2.2.1 u.2.2.2.1 u.2.2.2.2

theorem Has.port {a : X → ℕ} (ha : Has r a) : Has (ports r) (fun u => a u.1) := by
  obtain ⟨A,hA⟩ := ha
  refine ⟨.old (.old (.old (.old A))),?_⟩
  intro u
  simp only [Expr.eval,ports,Env.cell,Env.pop_push,hA]

theorem Idx.port {m : X → ℕ} {i : ∀ x, Fin (m x)} (hi : Idx r i) :
    Idx (ports r) (n := fun u => m u.1) (fun u => i u.1) := hi.val.port

theorem Has.channel (r : X → Env) : Has (ports r) (fun u => u.2.1.val) :=
  ⟨.old (.old (.old .top)),fun _ => rfl⟩
theorem Has.row (r : X → Env) : Has (ports r) (fun u => u.2.2.1) :=
  ⟨.old (.old .top),fun _ => rfl⟩
theorem Has.column (r : X → Env) : Has (ports r) (fun u => u.2.2.2.1) :=
  ⟨.old .top,fun _ => rfl⟩
theorem Has.page (r : X → Env) : Has (ports r) (fun u => u.2.2.2.2) :=
  ⟨.top,fun _ => rfl⟩

theorem invoke (C : Machine.Code) (p : X → Query) {t : X → ℕ}
    (v : ∀ x, Bits (t x)) (f : X → Bit)
    (hp : Has r fun x => Machine.extent (p x).N) (ht : Has r t)
    (bus : Reads (ports r) fun u => Machine.data (p u.1) u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
    (tape : Reads (bind r t) fun y => v y.1 y.2)
    (hf : Reads r f) :
    Reads r fun x => (C.reader.run (p x) (t x) (v x)).getD (f x) := by
  obtain ⟨A,hA⟩ := hp
  obtain ⟨B,hB⟩ := ht
  obtain ⟨D,hD⟩ := bus
  obtain ⟨L,hL⟩ := tape
  obtain ⟨F,hF⟩ := hf
  refine ⟨.invoke C A B D L F,?_⟩
  intro x
  have hm : (fun d : Fin 15 => fun i j k : ℕ =>
      (D.eval ((r x).cell d.val i j k) : Bit)) = Machine.data (p x) := by
    funext d i j k
    have he := hD (x,d,i,j,k)
    exact (congrArg (fun m : ℕ => (m:Bit)) he).trans (ZMod.natCast_zmod_val _)
  have hr : (fun i : Fin (t x) => (L.eval ((r x).push i.val) : Bit)) = v x := by
    funext i
    have he := hL ⟨x,i⟩
    exact (congrArg (fun m : ℕ => (m:Bit)) he).trans (ZMod.natCast_zmod_val _)
  rw [Expr.eval,hB]
  simp only [hA,hF,invokeAt,hm,hr,ZMod.natCast_zmod_val]
  rfl

theorem timedBit (C : Machine.Code) {K l o c w t : X → ℕ}
    {p : ∀ x, Fin (widthTag (count (r x).n (K x)))}
    (hK : Has r K) (hl : Has r l) (ho : Has r o) (hc : Has r c) (hw : Has r w)
    (ht : Has r t) (hp : Idx r p) :
    Reads r fun x => C.reader.call
      (fun z => question (active (r x).matrix (K x))
        ((Layout.history _).get (r x).stream (o x))
        (maskAt (r x).stream _ (l x) (o x) (c x) (p x)) z)
      ((Layout.privateTape (t x)).get (r x).stream (w x)) := by
  have hk := (Has.size r).count hK
  have hh := ((hw.add (Has.const 1)).add ht)
  apply Reads.add _ (Reads.stream hw)
  refine invoke C (fun x => request (r x) (K x) (l x) (o x) (c x) (w x) (p x)) _ _
    hk.extent ht ?_ ?_ (Reads.stream hh)
  · exact publicData hK.port hl.port ho.port hc.port hw.port hp.port
      (Has.channel _) (Has.row _) (Has.column _) (Has.page _)
  · exact ((hw.add (Has.const 1)).up.word Idx.arg)

#print axioms timedBit

/-- A caller can use any serialized input format for which it constructs
every timed answer in the fixed language. Only concrete finite machines
will occur in the two final hypotheses. -/
structure Capped where
  reader : Reader Query
  answer : ∀ {X : Type} {r : X → Env} {K l o c w t : X → ℕ}
    {p : ∀ x, Fin (widthTag (count (r x).n (K x)))},
    Has r K → Has r l → Has r o → Has r c → Has r w → Has r t → Idx r p →
    Reads r fun x => reader.call
      (fun z => question (active (r x).matrix (K x))
        ((Layout.history _).get (r x).stream (o x))
        (maskAt (r x).stream _ (l x) (o x) (c x) (p x)) z)
      ((Layout.privateTape (t x)).get (r x).stream (w x))

def rawCaller (C : Machine.Code) : Capped where
  reader := C.reader
  answer hK hl ho hc hw ht hp := timedBit C hK hl ho hc hw ht hp

end Loop
end
end PublicExtraction
