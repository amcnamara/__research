import PhysicalPnp.IncidenceBagColorSATMenuProbe

/-! The absolute addresses of the reference anchors, positive literals and
neutral probes are independent of the signs of the forcing units. Reading
any one valid third class therefore recovers the entire forced input. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu

open Std.Sat

def positive (i : Fin k) := 4+2*i.val
def helper (i : Fin k) := 3+2*k+11*i.val+9

def decode (k : ℕ) (H : ℕ→Bool) : Bits k :=
  fun i=>if H 0 then !(H (positive i)) else if H 1 then H (positive i) else !(H (helper i))

private theorem spot (g : ℕ→Palette) (s : Bits k) (ids : List (Fin k)) (off : ℕ)
    (ok : Proper (Emit.rows off (groups ids s)).edges g) (j : Fin ids.length) :
    Proper (Emit.localPart (off+11*j.val) (Emit.array (unit (ids.get j) (s (ids.get j))))).edges g ∧
    Proper (Emit.localPart (off+11*j.val+4) (Emit.array (taut (ids.get j)))).edges g := by
  induction ids generalizing off with
  | nil=>exact j.elim0
  | cons i ids ih=>
    change Proper ((Emit.localPart off (Emit.array (unit i (s i)))).edges ++
      ((Emit.localPart (off+4) (Emit.array (taut i))).edges ++ (Emit.rows (off+4+7) (groups ids s)).edges)) g at ok
    obtain ⟨one,rest⟩:=(proper_append ..).mp ok
    obtain ⟨two,tail⟩:=(proper_append ..).mp rest
    cases j using Fin.cases with
    | zero=>simpa using And.intro one two
    | succ j=>
      have next:=ih (off+4+7) tail j
      simpa only [List.get_cons_succ,Fin.val_succ,show off+11*(j.val+1)=off+4+7+11*j.val from by omega] using next

private theorem rows_at (g : ℕ→Palette) (s : Bits k) (off : ℕ)
    (ok : Proper (Emit.rows off (source s)).edges g) (i : Fin k) :
    Proper (Emit.localPart (off+11*i.val) (Emit.array (unit i (s i)))).edges g ∧
    Proper (Emit.localPart (off+11*i.val+4) (Emit.array (taut i))).edges g := by
  let j : Fin (List.finRange k).length:=⟨i.val,by simp⟩
  have got:=spot g s (List.finRange k) off ok j
  have idn : (List.finRange k).get j=i := by simp [List.get_eq_getElem,j]
  rw [idn] at got
  exact got

private theorem located (g : ℕ→Palette) (a : Bits k) (off : ℕ) (c : CNF.Clause (Fin k))
    (named : ∀u,g (commonNumber k u).val=commonColor a u)
    (ok : Proper (Emit.localPart off (Emit.array c)).edges g) :
    Proper (rowLinks c) (Sum.elim (commonColor a) (fun u=>g (off+(localNumber c.length u).val))) := by
  rw [Emit.part_edges,row,Emit.rename_comp] at ok
  convert (proper_rename ..).mp ok using 1
  funext u
  cases u with
  | inl u=>exact (named u).symm
  | inr u=>rfl

theorem readings (s : Bits k) (g : ℕ→Palette) (ok : Proper (Emit.numeric (compile (source s))) g) :
    ∃ e : Palette ≃ Palette,(∀j : Palette,e (g j.val)=j) ∧
      ∀i : Fin k,e (g (positive i))=bitColor (s i) ∧ e (g (helper i))=if s i then 0 else 2 := by
  rw [←(Emit.packed_exact (source s)).2] at ok
  obtain ⟨frameOk,parts⟩:=(proper_append ..).mp ok
  rw [Emit.public_edges] at frameOk
  let pub:=fun u : Common k=>g (commonNumber k u).val
  obtain ⟨e,a,norm⟩:=normalize pub ((proper_rename ..).mp frameOk)
  let paint:=e ∘ g
  have named (u : Common k) : paint (commonNumber k u).val=commonColor a u:=congrFun norm u
  have whole : Proper (Emit.rows (3+k*2) (source s)).edges paint:=recolor e _ _ parts
  refine ⟨e,fun j=>named (anchor j),?_⟩
  intro i
  obtain ⟨first,second⟩:=rows_at paint s _ whole i
  have one:=(row_named (unit i (s i)) (commonColor a)).mpr ⟨_,located paint a _ _ named first⟩
  have word : a i=s i := by simpa [unit,CNF.Clause.eval] using (row_iff ..).mp one
  have two:=neutral_probe i a _ (located paint a _ _ named second)
  constructor
  · have lit:=named (vertex i 1)
    change paint (3+(1+2*i.val))=bitColor (a i==true) at lit
    rw [show (a i==true)=s i from by rw [word]; cases s i <;> rfl,
      show 3+(1+2*i.val)=positive i from by unfold positive; omega] at lit
    exact lit
  · change paint (3+k*2+11*i.val+4+5)=(if a i then 0 else 2) at two
    rw [word] at two
    exact (show 3+k*2+11*i.val+4+5=helper i from by unfold helper; omega) ▸ two

private theorem picker : ∀ (c : Palette) (v : Bool),
    (if decide ((0 : Palette)=c) then !(decide (bitColor v=c))
     else if decide ((1 : Palette)=c) then decide (bitColor v=c)
     else !(decide ((if v then (0 : Palette) else 2)=c)))=v := by decide

/-- A fixed full proposal applies to at most one string, even when the
checker may use any proper coloring of the two remaining classes. -/
theorem decode_valid (s : Bits k) (H : ℕ→Bool)
    (ok : Third.Valid (compile (source s)).edges Finset.univ (sites H (compile (source s)).sites)) :
    decode k H=s := by
  let B:=compile (source s)
  obtain ⟨c,proper,class_⟩:=color_of_valid B H ok
  let g (u : ℕ) := if h:u<B.sites then c ⟨u,h⟩ else 0
  have read (i : Fin B.sites) : g i.val=c i:=by simp [g,i.isLt]
  have good : Proper (Emit.numeric B) g :=
    (proper_rename ..).mpr (by simpa only [show g ∘ Fin.val=c from funext read] using proper)
  obtain ⟨e,anc,mark⟩:=readings s g good
  have channel (u : ℕ) (hu : u<B.sites) : H u=decide (e (g u)=e 2) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,e.injective.eq_iff,show g u=c ⟨u,hu⟩ from read ⟨u,hu⟩]
    exact (class_ ⟨u,hu⟩).symm
  have size : B.sites=3+13*k:=(source_sizes s).1
  funext i
  have origin:=channel 0 (by omega)
  have next:=channel 1 (by omega)
  have p:=channel (positive i) (by unfold positive; omega)
  have a:=channel (helper i) (by unfold helper; omega)
  rw [show e (g 0)=0 from anc 0] at origin
  rw [show e (g 1)=1 from anc 1] at next
  rw [(mark i).1] at p
  rw [(mark i).2] at a
  unfold decode
  rw [origin,next,p,a]
  exact picker _ _

/-- The proposal family may be indexed by an arbitrary finite alphabet.
Its entries can give arbitrary answers even outside the displayed layout. -/
theorem menu_lower {Γ : Type} [Fintype Γ] (k : ℕ) (proposal : Γ→ℕ→Bool)
    (enough : ∀s : Bits k,∃j,Third.Valid (compile (source s)).edges Finset.univ
      (sites (proposal j) (compile (source s)).sites)) : 2^k≤Fintype.card Γ := by
  classical
  choose send valid using enough
  have injective : Function.Injective send := by
    intro u v eq
    exact (decode_valid u _ (valid u)).symm.trans (eq ▸ decode_valid v _ (valid v))
  simpa [Bits] using Fintype.card_le_of_injective send injective

end PhysicalPnp.IncidenceBag.Color.SAT.Menu
