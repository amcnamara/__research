import PhysicalPnp.RingTapeColumnsLinks

/-! The original three rotations of a source row are emitted together on
its first unary field. Two flags cycle through the three port positions.
These rows follow the nine link rows per occurrence in the native table. -/
namespace PhysicalPnp.RingTapeColumns
set_option maxRecDepth 4096
open HistoryWriter HistoryWriter.Stream RingTape
open RingTapeOrbit (Reg outer less)
open SharingCircle (Triple)

def originalsAt (j : ℕ) : List (Triple ℕ) → Word
  | [] => []
  | _::rs => rendering originalFields 0 j 0 ++ originalsAt (j+3) rs

theorem original_fields (h o q : ℕ) : rendering originalFields h o q=rendering originalFields 0 o 0 := rfl

private def lead := seq (emitFields originalFields) (inc Reg.group)
private def middle := seq (clear Reg.group) (inc Reg.phase)
def nextOriginal : Program Reg := less .zero .phase (clear .phase) (less .zero .group middle lead)

private theorem quiet (r : Reg) (hg : r≠.group) (hp : r≠.phase) (hs : r≠.scratch) :
    r∉nextOriginal.changed := by
  simp [nextOriginal,less,branch,lead,middle,seq,clear,inc,emitFields_safe _ hs,hg,hp]
def originalPass : Program Reg := seq (clear .zero) <| seq (clear .group) <| seq (clear .phase) <|
  outer.each nextOriginal (quiet _ (by decide) (by decide) (by decide))

private theorem lead_state (w : Word) (b : Bank Reg) (z : b.reg .zero=0) (g : b.reg .group=0)
    (p : b.reg .phase=0) (j : ℕ) (e : b.reg .outerIndex=j) (bound : j≤w.length) :
    let t := nextOriginal.run w b
    t.reg .zero=0 ∧ t.reg .group=1 ∧ t.reg .phase=0 ∧ t.out=b.out++rendering originalFields 0 j 0 := by
  have pick : nextOriginal.run w b=lead.run w b := by simp [nextOriginal,RingTapeOrbit.less_run,z,g,p]
  rw [pick,lead,seq_run]
  let v := (emitFields originalFields).run w b
  have kf (r : Reg) (h : r≠.scratch) : v.reg r=b.reg r := (emitFields originalFields).keeps _ _ _ (emitFields_safe _ h)
  have out := emitFields_out originalFields w b
  change v.out=_ at out
  rw [original_fields,clipped,e,Nat.min_eq_right bound] at out
  change (Stream.set v .group (v.reg .group+1)).reg .zero=0 ∧
    (Stream.set v .group (v.reg .group+1)).reg .group=1 ∧
    (Stream.set v .group (v.reg .group+1)).reg .phase=0 ∧ v.out=_
  simp [inc,Stream.set,Function.update_of_ne,kf,z,p,g,out]

private theorem middle_state (w : Word) (b : Bank Reg) (z : b.reg .zero=0) (g : b.reg .group=1)
    (p : b.reg .phase=0) :
    let t := nextOriginal.run w b
    t.reg .zero=0 ∧ t.reg .group=0 ∧ t.reg .phase=1 ∧ t.out=b.out := by
  simp [nextOriginal,RingTapeOrbit.less_run,z,g,p,middle,seq_run,inc,clear,Stream.set,Function.update_of_ne]

private theorem end_state (w : Word) (b : Bank Reg) (z : b.reg .zero=0) (g : b.reg .group=0)
    (p : b.reg .phase=1) :
    let t := nextOriginal.run w b
    t.reg .zero=0 ∧ t.reg .group=0 ∧ t.reg .phase=0 ∧ t.out=b.out := by
  simp [nextOriginal,RingTapeOrbit.less_run,z,g,p,clear,Stream.set,Function.update_of_ne]

private theorem original_walk (rs : List (Triple ℕ)) (w : Word) (pos j : ℕ) (b : Bank Reg)
    (z : b.reg .zero=0) (g : b.reg .group=0) (p : b.reg .phase=0) (len : j+3*rs.length≤w.length) :
    (outer.walk nextOriginal w pos j (rs.flatMap Triple.sites) b).out=b.out++originalsAt j rs := by
  induction rs generalizing j pos b with
  | nil => simp [Fields.walk,originalsAt]
  | cons r rs ih =>
    let boundA := outer.bind b (pos+r.a) r.a j
    let a := nextOriginal.run w boundA
    let boundB := outer.bind a (pos+r.a+1+r.b) r.b (j+1)
    let bb := nextOriginal.run w boundB
    let boundC := outer.bind bb (pos+r.a+1+r.b+1+r.c) r.c (j+1+1)
    let c := nextOriginal.run w boundC
    have u := lead_state w boundA (by simpa [boundA] using z) (by simpa [boundA] using g)
      (by simpa [boundA] using p) j (by simp [boundA]) (by omega)
    change a.reg .zero=0 ∧ a.reg .group=1 ∧ a.reg .phase=0 ∧ a.out=b.out++rendering originalFields 0 j 0 at u
    have v := middle_state w boundB (by simpa [boundB] using u.1) (by simpa [boundB] using u.2.1)
      (by simpa [boundB] using u.2.2.1)
    change bb.reg .zero=0 ∧ bb.reg .group=0 ∧ bb.reg .phase=1 ∧ bb.out=a.out at v
    have t := end_state w boundC (by simpa [boundC] using v.1) (by simpa [boundC] using v.2.1)
      (by simpa [boundC] using v.2.2.1)
    change c.reg .zero=0 ∧ c.reg .group=0 ∧ c.reg .phase=0 ∧ c.out=bb.out at t
    have tail := ih (pos+r.a+1+r.b+1+r.c+1) (j+3) c t.1 t.2.1 t.2.2.1
      (by simp only [List.length_cons] at len;omega)
    rw [t.2.2.2,v.2.2.2,u.2.2.2,List.append_assoc] at tail
    exact tail

theorem originalPass_out (rs : List (Triple ℕ)) (b : Bank Reg) :
    (originalPass.run (keys (rs.flatMap Triple.sites)) b).out=b.out++originalsAt 0 rs := by
  let w := keys (rs.flatMap Triple.sites)
  let s := Stream.set (Stream.set (Stream.set b .zero 0) .group 0) .phase 0
  have len : (rs.flatMap Triple.sites).length=3*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,ih];change 3+_=3*(_+1);omega
  have bound : 0+3*rs.length≤w.length := by simpa only [len,Nat.zero_add] using RingTapeOrbit.length_le_keys (rs.flatMap Triple.sites)
  have h := original_walk rs w 0 0 s (by simp [s,Stream.set,Function.update_of_ne])
    (by simp [s,Stream.set,Function.update_of_ne]) (by simp [s,Stream.set]) bound
  unfold originalPass
  simp only [seq_run,clear]
  rw [outer.each_keys _ _ (quiet _ (by decide) (by decide) (by decide))]
  exact h

end PhysicalPnp.RingTapeColumns
