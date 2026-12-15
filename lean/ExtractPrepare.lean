import ExtractReadPath

/-! A finite deterministic program gets the compact source, both trial
strings and the current physical cell address. Run it from scratch on that
address. There is no implicit input containing prepared answers. -/
namespace PublicExtraction
namespace Loop.Prepared
open Schedule Source Machine


variable {X : Type} {r : X → Env}

def addressed (a : Bus) (d : Fin 15) (i j k : ℕ) : Bus := fun c u v w =>
  if c.val = 4 then (if u < d.val then 1 else 0)
  else if c.val = 5 then (if u < i then 1 else 0)
  else if c.val = 6 then (if u < j then 1 else 0)
  else if c.val = 7 then (if u < k then 1 else 0)
  else a c u v w

def panel (P : Code) (a : Bus) (t : ℕ) : Fetch.Panel := fun d i j k =>
  P.out (addressed a d i j k) (fun _ => 0) t

theorem improves (P : Code) (a : Bus) {t u : ℕ} (h : t ≤ u) :
    Fetch.refines (panel P a t) (panel P a u) :=
  fun _ _ _ _ _ hb => P.sticky _ _ h hb

noncomputable def reader (P C : Code) : Reader Query where
  run p t w := Fetch.result C (panel P (Print.serial p) t) (Layout.extend w) t
  stable := by
    intro p t u h w b done
    refine Fetch.stable C (improves _ _ h) h ?_ done
    intro i hi
    simp [Layout.extend,cut,hi,lt_of_lt_of_le hi h]

theorem supply (C : Code) (a : X → Bus) (s : X → Stream)
    {t : X → ℕ} (f : X → Bit) (ht : Has r t)
    (bus : Reads (ports r) fun u => a u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)
    (coins : Reads (bind r t) fun y => s y.1 y.2.val) (hf : Reads r f) :
    Reads r fun x => (C.out (a x) (s x) (t x)).getD (f x) := by
  obtain ⟨B,hB⟩ := ht
  obtain ⟨D,hD⟩ := bus
  obtain ⟨L,hL⟩ := coins
  obtain ⟨F,hF⟩ := hf
  refine ⟨.invoke C B B D L F,?_⟩
  intro x
  have hm : (fun d : Fin 15 => fun i j k : ℕ =>
      (D.eval ((r x).cell d.val i j k) : Bit)) = a x := by
    funext d i j k
    exact (congrArg (fun m : ℕ => (m:Bit)) (hD (x,d,i,j,k))).trans (ZMod.natCast_zmod_val _)
  have hs : (fun i : Fin (t x) => (L.eval ((r x).push i.val) : Bit)) =
      fun i => s x i.val := by
    funext i
    exact (congrArg (fun m : ℕ => (m:Bit)) (hL ⟨x,i⟩)).trans (ZMod.natCast_zmod_val _)
  rw [Expr.eval,hB]
  simp only [hF,invokeAt,hm,hs,ZMod.natCast_zmod_val,Code.out]
  rw [Fetch.truncate C _ _ _ (le_refl _)]
  rw [C.prefix_eq (a x) _ (s x) _ (by intro i hi; simp [Layout.extend,hi])]

variable {K l o c w t i j k : X → ℕ}
  {p : ∀ x, Fin (widthTag (count (r x).n (K x)))} {d : X → Fin 15}

theorem printCells (hK : Has r K) (hl : Has r l) (ho : Has r o)
    (hc : Has r c) (hw : Has r w) (hp : Idx r p) (hd : Has r fun x => (d x).val)
    (hi : Has r i) (hj : Has r j) (hk : Has r k) :
    Reads (ports r) fun u =>
      addressed (Print.serial (request (r u.1) (K u.1) (l u.1) (o u.1) (c u.1) (w u.1) (p u.1)))
        (d u.1) (i u.1) (j u.1) (k u.1) u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2 := by
  have z := Has.channel r
  have a := Has.row r
  have b := Has.column r
  have g := Has.page r
  unfold addressed
  apply Reads.choose (z.eq (Has.const 4)) (Reads.choose (a.lt hd.port) (Reads.const 1) (Reads.const 0))
  apply Reads.choose (z.eq (Has.const 5)) (Reads.choose (a.lt hi.port) (Reads.const 1) (Reads.const 0))
  apply Reads.choose (z.eq (Has.const 6)) (Reads.choose (a.lt hj.port) (Reads.const 1) (Reads.const 0))
  apply Reads.choose (z.eq (Has.const 7)) (Reads.choose (a.lt hk.port) (Reads.const 1) (Reads.const 0))
  have n := ((Has.size r).count hK).printWidth.port
  unfold Print.serial Machine.restrict
  apply Reads.choose ((a.lt n).and ((b.lt n).and (g.lt n))) _ (Reads.const 0)
  exact ReadPrint hK.port hl.port ho.port hc.port hw.port hp.port z a b g

#print axioms supply
#print axioms printCells

theorem expose (P : Code) (hK : Has r K) (hl : Has r l) (ho : Has r o)
    (hc : Has r c) (hw : Has r w) (ht : Has r t)
    (hp : Idx r p) (hd : Has r fun x => (d x).val)
    (hi : Has r i) (hj : Has r j) (hk : Has r k) :
    Reads r fun x =>
      Fetch.track (panel P (Print.serial
        (request (r x) (K x) (l x) (o x) (c x) (w x) (p x))) (t x))
        (d x) (i x) (j x) (k x) := by
  let a := fun x => Print.serial (request (r x) (K x) (l x) (o x) (c x) (w x) (p x))
  let z := fun x => panel P (a x) (t x) (d x) (i x) (j x) (k x/2)
  have obtainBit (b : Bit) : Reads r (fun x => (z x).getD b) :=
    supply P (fun x => addressed (a x) (d x) (i x) (j x) (k x/2))
      (fun _ _ => 0) (fun _ => b) ht
      (printCells hK hl ho hc hw hp hd hi hj (hk.div (Has.const 2)))
      (Reads.const 0) (Reads.const b)
  have wait : Reads r (fun x => if (z x).isSome then 1 else 0) := by
    apply ((obtainBit 0).eq (obtainBit 1)).bit.congr
    intro x
    cases z x <;> simp [mark]
  exact Reads.choose ((hk.mod (Has.const 2)).eq (Has.const 0)) wait (obtainBit 0)

theorem tape (hw : Has r w) :
    Reads (bind r (fun x => 4*t x)) fun y =>
      Fetch.spread (Layout.extend ((Layout.word (t y.1)).get (r y.1).stream (w y.1)))
        y.2.val := by
  apply (Reads.stream (hw.up.add ((Has.arg _ _).div (Has.const 4)))).congr
  intro y
  have h : y.2.val / 4 < t y.1 := Nat.div_lt_iff_lt_mul (by decide : 0 < 4) |>.mpr
    (lt_of_lt_of_eq y.2.isLt (Nat.mul_comm 4 _))
  simp only [Fetch.spread,Layout.extend,h,dif_pos,Layout.word,bind,Env.push]

theorem timed (P C : Code) (hK : Has r K) (hl : Has r l) (ho : Has r o)
    (hc : Has r c) (hw : Has r w) (ht : Has r t) (hp : Idx r p) :
    Reads r fun x => (reader P C).call
      (fun z => question (active (r x).matrix (K x))
        ((Layout.history _).get (r x).stream (o x))
        (maskAt (r x).stream _ (l x) (o x) (c x) (p x)) z)
      ((Layout.privateTape (t x)).get (r x).stream (w x)) := by
  let a := fun x => panel P (Print.serial
    (request (r x) (K x) (l x) (o x) (c x) (w x) (p x))) (t x)
  let coin := fun x => Layout.extend ((Layout.word (t x)).get (r x).stream (w x+1))
  have hh := hw.add (Has.const 1)
  apply Reads.add _ (Reads.stream hw)
  refine (supply (Fetch.double C) (fun x => Fetch.track (a x))
    (fun x => Fetch.spread (coin x)) _ ((Has.const 4).mul ht)
    ?_ (tape hh) (Reads.stream (hh.add ht))).congr ?_
  · exact expose P hK.port hl.port ho.port hc.port hw.port ht.port hp.port
      (Has.channel _) (Has.row _) (Has.column _) (Has.page _)
  · intro x
    rw [Fetch.simulate]
    rfl

/-- Both the generator and the reader run within the ordinary loop
accounting. In particular, the calls to the generator are nested inside
the expressions which supply the cells to the physical reader. -/
noncomputable def caller (P C : Code) : Capped where
  reader := reader P C
  answer hK hl ho hc hw ht hp := timed P C hK hl ho hc hw ht hp

#print axioms caller

end Loop.Prepared
end PublicExtraction
