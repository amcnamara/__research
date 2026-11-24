import PhysicalPnp.ShellMonotoneLift

/-! A site may choose its own input orientation. On four valid files of
equal length even this cannot rescue a linearly ordered local alphabet.
The site's two loaded values have to be incomparable at the concrete
address of the last sign. This holds even with a separate bounded witness. -/

namespace PhysicalPnp.ShellMonotone.Polarity
open ShellSerial

def file (a b : Bool) := ShellReadout.Raw.word (fun _ : Fin 0=>false) a b

open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF
open private tailRows from PhysicalPnp.QuantumSearchDecisionBits

theorem spelling (a b : Bool) : file a b=[true,true,a,false,false,true,true,b,false,false,false] := by
  change QuantumSearchDecisionRaw.raw _ b=_
  rw [QuantumSearchDecisionBits.front]
  simp [tailRows,emitFormula,emitLiteral,frame]

theorem valid (a b : Bool) : (HistoryCNF.parse (file a b)).isSome=true := ShellReadout.Raw.parses _ _ _

theorem truth (a b : Bool) : HistoryCNF.binarySATLanguage (file a b)=(a==b) := ShellReadout.Raw.verdict _ _ _

private def pre (a : Bool) : List Mark := [true,true,a,false,false,true,true].map Mark.bit
private def post (w : Word) : List Mark := [.bit false,.bit false,.bit false,.delimiter]++w.map Mark.bit

private theorem content (a b : Bool) (w : Word) : marks (file a b) w=pre a++(.bit b::post w) := by
  rw [spelling]
  rfl

private theorem look_at (left tail : List A) (x : A) : (left++x::tail)[left.length]?=some x := by simp

private theorem look_else (left tail : List A) (x y : A) (i : ℕ) (off : i≠left.length) :
    (left++x::tail)[i]?=(left++y::tail)[i]? := by
  induction left generalizing i with
  | nil=>cases i <;> first | rfl | contradiction
  | cons h rest ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (by simpa using off)

private theorem physical_layout (a b : Bool) (w : Word) (i : ℕ) :
    layout (file a b) w (i:ℤ)=((pre a++(.bit b::post w))[i]?).getD .blank := by
  have mark (x : Word) : layout x w (i:ℤ)=((marks x w)[i]?).getD .blank := by simp [layout,marks]
  rw [mark,content]

def Critical (p : Site (d+2) m) : Prop := onInput p.val=true ∧ (p.val 0).val=7

private theorem as_edge (p : Site (d+2) m) (on : onInput p.val=true) :
    ShellEdgeSimulation.edge d m (p.val 0)=p := by
  apply ShellEdgeSimulation.edge_of
  simpa [onInput,ShellEdgeSimulation.OnEdge] using on

theorem unique (p q : Site (d+2) m) (a : Critical p) (b : Critical q) : p=q := by
  have addr : p.val 0=q.val 0:=Fin.ext (a.2.trans b.2.symm)
  exact (as_edge p a.1).symm.trans ((congrArg (ShellEdgeSimulation.edge d m) addr).trans (as_edge q b.1))

private theorem symbol (a b : Bool) (w : Word) :
    layout (file a b) w 7=Mark.bit b := by
  change layout (file a b) w ((pre a).length:ℤ)=_
  rw [physical_layout,look_at]
  rfl

private theorem changing_site [Preorder A] (D : Device (d+2) A) (a b c : Bool) (w : Word)
    (oriented : ∀q : Site (d+2) m,Critical q→D.load (walls q.val) (.bit b)≤D.load (walls q.val) (.bit c))
    (p : Site (d+2) m) :
    load D (file a b) w p≤load D (file a c) w p := by
  by_cases on : onInput p.val=true
  · simp only [load,on,if_true]
    by_cases addr : (p.val 0).val=7
    · rw [addr]
      exact (by simpa only [Nat.cast_ofNat,symbol] using oriented p ⟨on,addr⟩ :
        D.load (walls p.val) (layout (file a b) w (7:ℤ))≤D.load (walls p.val) (layout (file a c) w (7:ℤ)))
    · have same := look_else (pre a) (post w) (.bit b) (.bit c) (p.val 0).val addr
      rw [physical_layout,physical_layout,same]
  · simp [load,on]

/-- Correct acceptance on only four files, with any allowed collection of
certificates shared by the four. No condition is imposed on the raw loader. -/
def Verifies (D : Device (d+2) A) (m t : ℕ) (allowed : Word→Prop) : Prop :=
  ∀ a b : Bool, (a=b ↔ ∃ w : Word, allowed w ∧ answer D m t (file a b) w=true)

private theorem not_orientation [Preorder A] (D : Device (d+2) A) (ord : Ordered D)
    (m t : ℕ) (allowed : Word→Prop) (correct : Verifies D m t allowed) (b : Bool) :
    ¬∀p : Site (d+2) m,Critical p→D.load (walls p.val) (.bit b)≤D.load (walls p.val) (.bit (!b)) := by
  intro rel
  obtain ⟨w,permitted,accept⟩:=(correct b b).mp rfl
  have order := ord.read (timeline_order D ord (changing_site D b b (!b) w rel) t (origin (d+1) m))
  change answer D m t (file b b) w≤answer D m t (file b (!b)) w at order
  have impossible := (correct b (!b)).mpr ⟨w,permitted,Bool.le_iff_imp.mp order accept⟩
  cases b <;> contradiction

/-- Correctness forces two incomparable physical input states at precisely
the unique installation site for raw bit seven. This also forces that site
to exist even if the proposed geometry might truncate the file. -/
theorem incomparable_site [Preorder A] (D : Device (d+2) A) (ord : Ordered D)
    (m t : ℕ) (allowed : Word→Prop) (correct : Verifies D m t allowed) :
    ∃p : Site (d+2) m,Critical p ∧
      ¬ D.load (walls p.val) (.bit false)≤D.load (walls p.val) (.bit true) ∧
      ¬ D.load (walls p.val) (.bit true)≤D.load (walls p.val) (.bit false) := by
  classical
  have hf:=not_orientation D ord m t allowed correct false
  have ht:=not_orientation D ord m t allowed correct true
  push_neg at hf ht
  obtain ⟨p,live,forward⟩:=hf
  obtain ⟨q,also,back⟩:=ht
  rw [unique q p also live] at back
  exact ⟨p,live,forward,back⟩

theorem no_chain [LinearOrder A] (D : Device (d+2) A) (ord : Ordered D)
    (m t : ℕ) (allowed : Word→Prop) : ¬Verifies D m t allowed := by
  intro correct
  obtain ⟨p,_,east,west⟩:=incomparable_site D ord m t allowed correct
  exact (le_total (D.load (walls p.val) (.bit false)) (D.load (walls p.val) (.bit true))).elim east west

/-- Installing independent binary storage coordinates gives a concrete
lower bound of two rails per site in a homogeneous device. -/
theorem at_least_two (D : Device (d+2) (Finset (Fin r))) (ord : Ordered D)
    (m t : ℕ) (allowed : Word→Prop) (correct : Verifies D m t allowed) : 2≤r := by
  obtain ⟨p,_,east,west⟩:=incomparable_site D ord m t allowed correct
  change ¬ _⊆_ at east west
  obtain ⟨i,hi,ni⟩:=Finset.not_subset.mp east
  obtain ⟨j,hj,nj⟩:=Finset.not_subset.mp west
  have diff : i≠j := by rintro rfl; exact ni hj
  have size:=Finset.card_le_univ ({i,j} : Finset (Fin r))
  simpa [diff] using size

end PhysicalPnp.ShellMonotone.Polarity
