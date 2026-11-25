import PhysicalPnp.WiringTernaryRead

/-! Kernel-checked arithmetic fixtures. Each small affine row update is
checked from literal field vectors, keeping normalization of the entire
Gaussian procedure out of the proof of each individual step. -/
namespace PhysicalPnp.WiringTernary.Fixtures

open WiringResidue (Wiring base move)
open SharingCircle (Triple)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def variant : Wiring (Fin 7) := (base true).map (move (#v[0,2,4,5,1,3,6] : Vector (Fin 7) 7).get)
def line : Wiring (Fin 6) := [⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,3⟩,⟨0,4,5⟩,⟨1,2,4⟩]
def stalled : Wiring (Fin 5) := [⟨1,3,4⟩,⟨0,1,2⟩,⟨0,3,4⟩]

private def r0 : Form 7 := ⟨0,#v[1,0,0,0,0,0,0]⟩
private def r1 : Form 7 := ⟨0,#v[0,1,0,0,0,0,0]⟩
private def r2 : Form 7 := ⟨0,#v[0,0,1,0,0,0,0]⟩
private def r3 : Form 7 := ⟨0,#v[0,0,0,1,0,0,0]⟩
private def r4 : Form 7 := ⟨0,#v[0,0,0,0,1,0,0]⟩
private def r5 : Form 7 := ⟨0,#v[0,0,0,0,0,1,0]⟩
private def r6 : Form 7 := ⟨0,#v[0,0,0,0,0,0,1]⟩
private def m0 : Chart 7 7 := #v[r0,r1,r2,r3,r4,r5,r6]
private def r7 : Form 7 := ⟨1,#v[0,0,2,0,2,0,0]⟩
private def m1 : Chart 7 7 := #v[r7,r1,r2,r3,r4,r5,r6]
private theorem yesStep0 : oneRow m0 ⟨0,2,4⟩=some m1 := by rfl
private def r8 : Form 7 := ⟨1,#v[0,0,2,0,0,2,0]⟩
private def m2 : Chart 7 7 := #v[r8,r1,r2,r3,r5,r5,r6]
private theorem yesStep1 : oneRow m1 ⟨0,2,5⟩=some m2 := by rfl
private def r9 : Form 7 := ⟨1,#v[0,0,2,0,0,0,2]⟩
private def m3 : Chart 7 7 := #v[r9,r1,r2,r3,r6,r6,r6]
private theorem yesStep2 : oneRow m2 ⟨0,2,6⟩=some m3 := by rfl
private def r10 : Form 7 := ⟨1,#v[0,0,0,2,0,0,2]⟩
private def m4 : Chart 7 7 := #v[r9,r10,r2,r3,r6,r6,r6]
private theorem yesStep3 : oneRow m3 ⟨1,3,4⟩=some m4 := by rfl
private theorem yesStep4 : oneRow m4 ⟨1,3,5⟩=some m4 := by rfl
private theorem yesStep5 : oneRow m4 ⟨1,3,6⟩=some m4 := by rfl
private theorem yesChart : eliminate (base true)=some m4 := by
  change rows [⟨0,2,4⟩,⟨0,2,5⟩,⟨0,2,6⟩,⟨1,3,4⟩,⟨1,3,5⟩,⟨1,3,6⟩] (some (identity 7))=_
  rw [show identity 7=m0 from by rfl]
  simp only [rows,yesStep0,yesStep1,yesStep2,yesStep3,yesStep4,yesStep5]
private theorem yesPick0 : ([0,1,2,3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))).length≤2))=some 0 := by rfl
private theorem yesPick0Forms : inactive (0 : Fin 7) ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))=[r9,r10,r2,r3,r6,r6,r6] := by rfl
private theorem yesPick1 : ([1,2,3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))).length≤2))=some 1 := by rfl
private theorem yesPick1Forms : inactive (1 : Fin 7) ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))=[r9,r10,r2,r3,r6,r6,r6] := by rfl
private theorem yesPick2 : ([2,3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))).length≤2))=some 2 := by rfl
private theorem yesPick2Forms : inactive (2 : Fin 7) ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))=[r10,r3,r6,r6,r6] := by rfl
private theorem yesPick3 : ([3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r10,r3,r6,r6,r6] : List (Form 7))).length≤2))=some 3 := by rfl
private theorem yesPick3Forms : inactive (3 : Fin 7) ([r10,r3,r6,r6,r6] : List (Form 7))=[r6,r6,r6] := by rfl
private theorem yesPick4 : ([4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r6,r6,r6] : List (Form 7))).length≤2))=some 4 := by rfl
private theorem yesPick4Forms : inactive (4 : Fin 7) ([r6,r6,r6] : List (Form 7))=[r6,r6,r6] := by rfl
private theorem yesPick5 : ([5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r6,r6,r6] : List (Form 7))).length≤2))=some 5 := by rfl
private theorem yesPick5Forms : inactive (5 : Fin 7) ([r6,r6,r6] : List (Form 7))=[r6,r6,r6] := by rfl
private theorem yesPick6 : ([6] : List (Fin 7)).find? (fun j=>decide ((active j ([r6,r6,r6] : List (Form 7))).length≤2))=some 6 := by rfl
private theorem yesPick6Forms : inactive (6 : Fin 7) ([r6,r6,r6] : List (Form 7))=[] := by rfl
private theorem yesPick7 : permitted ([] : List (Form 7)) (blank 7)=true := by rfl
private theorem yesTail7 : discover 0 ([] : List (Fin 7)) ([] : List (Form 7))=some [] := rfl
private theorem yesTail6 : discover 1 ([6] : List (Fin 7)) ([r6,r6,r6] : List (Form 7))=some [6] := by
  rw [discover,yesPick6]
  dsimp only
  rw [yesPick6Forms,show ([6] : List (Fin 7)).erase 6=[] from rfl,yesTail7]
  rfl
private theorem yesTail5 : discover 2 ([5,6] : List (Fin 7)) ([r6,r6,r6] : List (Form 7))=some [5,6] := by
  rw [discover,yesPick5]
  dsimp only
  rw [yesPick5Forms,show ([5,6] : List (Fin 7)).erase 5=[6] from rfl,yesTail6]
  rfl
private theorem yesTail4 : discover 3 ([4,5,6] : List (Fin 7)) ([r6,r6,r6] : List (Form 7))=some [4,5,6] := by
  rw [discover,yesPick4]
  dsimp only
  rw [yesPick4Forms,show ([4,5,6] : List (Fin 7)).erase 4=[5,6] from rfl,yesTail5]
  rfl
private theorem yesTail3 : discover 4 ([3,4,5,6] : List (Fin 7)) ([r10,r3,r6,r6,r6] : List (Form 7))=some [3,4,5,6] := by
  rw [discover,yesPick3]
  dsimp only
  rw [yesPick3Forms,show ([3,4,5,6] : List (Fin 7)).erase 3=[4,5,6] from rfl,yesTail4]
  rfl
private theorem yesTail2 : discover 5 ([2,3,4,5,6] : List (Fin 7)) ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))=some [2,3,4,5,6] := by
  rw [discover,yesPick2]
  dsimp only
  rw [yesPick2Forms,show ([2,3,4,5,6] : List (Fin 7)).erase 2=[3,4,5,6] from rfl,yesTail3]
  rfl
private theorem yesTail1 : discover 6 ([1,2,3,4,5,6] : List (Fin 7)) ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))=some [1,2,3,4,5,6] := by
  rw [discover,yesPick1]
  dsimp only
  rw [yesPick1Forms,show ([1,2,3,4,5,6] : List (Fin 7)).erase 1=[2,3,4,5,6] from rfl,yesTail2]
  rfl
private theorem yesTail0 : discover 7 ([0,1,2,3,4,5,6] : List (Fin 7)) ([r9,r10,r2,r3,r6,r6,r6] : List (Form 7))=some [0,1,2,3,4,5,6] := by
  rw [discover,yesPick0]
  dsimp only
  rw [yesPick0Forms,show ([0,1,2,3,4,5,6] : List (Fin 7)).erase 0=[1,2,3,4,5,6] from rfl,yesTail1]
  rfl
private theorem yesOrder : discover 7 (List.finRange 7) (entries m4)=some [0,1,2,3,4,5,6] := by
  change discover 7 [0,1,2,3,4,5,6] [r9,r10,r2,r3,r6,r6,r6]=_
  exact yesTail0
theorem yes_answer : ∃v,solve (base true)=.witness v := solve_found _ _ yesChart _ yesOrder

private def r11 : Form 7 := ⟨1,#v[0,2,2,0,0,0,0]⟩
private def m5 : Chart 7 7 := #v[r11,r1,r2,r3,r4,r5,r6]
private theorem noStep0 : oneRow m0 ⟨0,1,2⟩=some m5 := by rfl
private def m6 : Chart 7 7 := #v[r9,r6,r2,r3,r4,r5,r6]
private theorem noStep1 : oneRow m5 ⟨0,2,6⟩=some m6 := by rfl
private def r12 : Form 7 := ⟨1,#v[0,0,0,2,2,0,0]⟩
private def r13 : Form 7 := ⟨0,#v[0,0,0,1,1,0,2]⟩
private def m7 : Chart 7 7 := #v[r12,r6,r13,r3,r4,r5,r6]
private theorem noStep2 : oneRow m6 ⟨0,3,4⟩=some m7 := by rfl
private def r14 : Form 7 := ⟨2,#v[0,0,0,0,1,0,0]⟩
private def r15 : Form 7 := ⟨2,#v[0,0,0,0,2,0,2]⟩
private def m8 : Chart 7 7 := #v[r14,r6,r15,r14,r4,r5,r6]
private theorem noStep3 : oneRow m7 ⟨1,2,3⟩=some m8 := by rfl
private def r16 : Form 7 := ⟨1,#v[0,0,0,0,0,2,2]⟩
private def r17 : Form 7 := ⟨2,#v[0,0,0,0,0,2,2]⟩
private def m9 : Chart 7 7 := #v[r16,r6,r5,r16,r17,r5,r6]
private theorem noStep4 : oneRow m8 ⟨1,3,5⟩=some m9 := by rfl
private theorem noStep5 : oneRow m9 ⟨4,5,6⟩=none := by rfl
private theorem noChart : eliminate (base false)=none := by
  change rows [⟨0,1,2⟩,⟨0,2,6⟩,⟨0,3,4⟩,⟨1,2,3⟩,⟨1,3,5⟩,⟨4,5,6⟩] (some (identity 7))=_
  rw [show identity 7=m0 from by rfl]
  simp only [rows,noStep0,noStep1,noStep2,noStep3,noStep4,noStep5]
theorem no_answer : solve (base false)=.inconsistent := by simp [solve,noChart]

private def r18 : Form 7 := ⟨1,#v[0,2,0,0,2,0,0]⟩
private def m10 : Chart 7 7 := #v[r18,r1,r2,r3,r4,r5,r6]
private theorem altStep0 : oneRow m0 ⟨0,4,1⟩=some m10 := by rfl
private def m11 : Chart 7 7 := #v[r12,r3,r2,r3,r4,r5,r6]
private theorem altStep1 : oneRow m10 ⟨0,4,3⟩=some m11 := by rfl
private def r19 : Form 7 := ⟨1,#v[0,0,0,0,2,0,2]⟩
private def m12 : Chart 7 7 := #v[r19,r6,r2,r6,r4,r5,r6]
private theorem altStep2 : oneRow m11 ⟨0,4,6⟩=some m12 := by rfl
private def m13 : Chart 7 7 := #v[r19,r6,r16,r6,r4,r5,r6]
private theorem altStep3 : oneRow m12 ⟨2,5,1⟩=some m13 := by rfl
private theorem altStep4 : oneRow m13 ⟨2,5,3⟩=some m13 := by rfl
private theorem altStep5 : oneRow m13 ⟨2,5,6⟩=some m13 := by rfl
private theorem altChart : eliminate variant=some m13 := by
  change rows [⟨0,4,1⟩,⟨0,4,3⟩,⟨0,4,6⟩,⟨2,5,1⟩,⟨2,5,3⟩,⟨2,5,6⟩] (some (identity 7))=_
  rw [show identity 7=m0 from by rfl]
  simp only [rows,altStep0,altStep1,altStep2,altStep3,altStep4,altStep5]
private theorem altPick0 : ([0,1,2,3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))).length≤2))=some 0 := by rfl
private theorem altPick0Forms : inactive (0 : Fin 7) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=[r19,r6,r16,r6,r4,r5,r6] := by rfl
private theorem altPick1 : ([1,2,3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))).length≤2))=some 1 := by rfl
private theorem altPick1Forms : inactive (1 : Fin 7) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=[r19,r6,r16,r6,r4,r5,r6] := by rfl
private theorem altPick2 : ([2,3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))).length≤2))=some 2 := by rfl
private theorem altPick2Forms : inactive (2 : Fin 7) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=[r19,r6,r16,r6,r4,r5,r6] := by rfl
private theorem altPick3 : ([3,4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))).length≤2))=some 3 := by rfl
private theorem altPick3Forms : inactive (3 : Fin 7) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=[r19,r6,r16,r6,r4,r5,r6] := by rfl
private theorem altPick4 : ([4,5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))).length≤2))=some 4 := by rfl
private theorem altPick4Forms : inactive (4 : Fin 7) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=[r6,r16,r6,r5,r6] := by rfl
private theorem altPick5 : ([5,6] : List (Fin 7)).find? (fun j=>decide ((active j ([r6,r16,r6,r5,r6] : List (Form 7))).length≤2))=some 5 := by rfl
private theorem altPick5Forms : inactive (5 : Fin 7) ([r6,r16,r6,r5,r6] : List (Form 7))=[r6,r6,r6] := by rfl
private theorem altPick6 : ([6] : List (Fin 7)).find? (fun j=>decide ((active j ([r6,r6,r6] : List (Form 7))).length≤2))=some 6 := by rfl
private theorem altPick6Forms : inactive (6 : Fin 7) ([r6,r6,r6] : List (Form 7))=[] := by rfl
private theorem altPick7 : permitted ([] : List (Form 7)) (blank 7)=true := by rfl
private theorem altTail7 : discover 0 ([] : List (Fin 7)) ([] : List (Form 7))=some [] := rfl
private theorem altTail6 : discover 1 ([6] : List (Fin 7)) ([r6,r6,r6] : List (Form 7))=some [6] := by
  rw [discover,altPick6]
  dsimp only
  rw [altPick6Forms,show ([6] : List (Fin 7)).erase 6=[] from rfl,altTail7]
  rfl
private theorem altTail5 : discover 2 ([5,6] : List (Fin 7)) ([r6,r16,r6,r5,r6] : List (Form 7))=some [5,6] := by
  rw [discover,altPick5]
  dsimp only
  rw [altPick5Forms,show ([5,6] : List (Fin 7)).erase 5=[6] from rfl,altTail6]
  rfl
private theorem altTail4 : discover 3 ([4,5,6] : List (Fin 7)) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=some [4,5,6] := by
  rw [discover,altPick4]
  dsimp only
  rw [altPick4Forms,show ([4,5,6] : List (Fin 7)).erase 4=[5,6] from rfl,altTail5]
  rfl
private theorem altTail3 : discover 4 ([3,4,5,6] : List (Fin 7)) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=some [3,4,5,6] := by
  rw [discover,altPick3]
  dsimp only
  rw [altPick3Forms,show ([3,4,5,6] : List (Fin 7)).erase 3=[4,5,6] from rfl,altTail4]
  rfl
private theorem altTail2 : discover 5 ([2,3,4,5,6] : List (Fin 7)) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=some [2,3,4,5,6] := by
  rw [discover,altPick2]
  dsimp only
  rw [altPick2Forms,show ([2,3,4,5,6] : List (Fin 7)).erase 2=[3,4,5,6] from rfl,altTail3]
  rfl
private theorem altTail1 : discover 6 ([1,2,3,4,5,6] : List (Fin 7)) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=some [1,2,3,4,5,6] := by
  rw [discover,altPick1]
  dsimp only
  rw [altPick1Forms,show ([1,2,3,4,5,6] : List (Fin 7)).erase 1=[2,3,4,5,6] from rfl,altTail2]
  rfl
private theorem altTail0 : discover 7 ([0,1,2,3,4,5,6] : List (Fin 7)) ([r19,r6,r16,r6,r4,r5,r6] : List (Form 7))=some [0,1,2,3,4,5,6] := by
  rw [discover,altPick0]
  dsimp only
  rw [altPick0Forms,show ([0,1,2,3,4,5,6] : List (Fin 7)).erase 0=[1,2,3,4,5,6] from rfl,altTail1]
  rfl
private theorem altOrder : discover 7 (List.finRange 7) (entries m13)=some [0,1,2,3,4,5,6] := by
  change discover 7 [0,1,2,3,4,5,6] [r19,r6,r16,r6,r4,r5,r6]=_
  exact altTail0
theorem alt_answer : ∃v,solve variant=.witness v := solve_found _ _ altChart _ altOrder

private def r20 : Form 6 := ⟨0,#v[1,0,0,0,0,0]⟩
private def r21 : Form 6 := ⟨0,#v[0,1,0,0,0,0]⟩
private def r22 : Form 6 := ⟨0,#v[0,0,1,0,0,0]⟩
private def r23 : Form 6 := ⟨0,#v[0,0,0,1,0,0]⟩
private def r24 : Form 6 := ⟨0,#v[0,0,0,0,1,0]⟩
private def r25 : Form 6 := ⟨0,#v[0,0,0,0,0,1]⟩
private def m14 : Chart 6 6 := #v[r20,r21,r22,r23,r24,r25]
private def r26 : Form 6 := ⟨1,#v[0,2,2,0,0,0]⟩
private def m15 : Chart 6 6 := #v[r26,r21,r22,r23,r24,r25]
private theorem coveredStep0 : oneRow m14 ⟨0,1,2⟩=some m15 := by rfl
private def r27 : Form 6 := ⟨1,#v[0,2,0,2,0,0]⟩
private def m16 : Chart 6 6 := #v[r27,r21,r23,r23,r24,r25]
private theorem coveredStep1 : oneRow m15 ⟨0,1,3⟩=some m16 := by rfl
private def r28 : Form 6 := ⟨1,#v[0,0,0,1,0,0]⟩
private def m17 : Chart 6 6 := #v[r28,r23,r23,r23,r24,r25]
private theorem coveredStep2 : oneRow m16 ⟨0,2,3⟩=some m17 := by rfl
private def r29 : Form 6 := ⟨1,#v[0,0,0,0,2,2]⟩
private def r30 : Form 6 := ⟨0,#v[0,0,0,0,2,2]⟩
private def m18 : Chart 6 6 := #v[r29,r30,r30,r30,r24,r25]
private theorem coveredStep3 : oneRow m17 ⟨0,4,5⟩=some m18 := by rfl
private def r31 : Form 6 := ⟨2,#v[0,0,0,0,0,1]⟩
private def r32 : Form 6 := ⟨1,#v[0,0,0,0,0,1]⟩
private def m19 : Chart 6 6 := #v[r31,r32,r32,r32,r31,r25]
private theorem coveredStep4 : oneRow m18 ⟨1,2,4⟩=some m19 := by rfl
private theorem coveredChart : eliminate line=some m19 := by
  change rows [⟨0,1,2⟩,⟨0,1,3⟩,⟨0,2,3⟩,⟨0,4,5⟩,⟨1,2,4⟩] (some (identity 6))=_
  rw [show identity 6=m14 from by rfl]
  simp only [rows,coveredStep0,coveredStep1,coveredStep2,coveredStep3,coveredStep4]
private theorem coveredPick0 : ([0,1,2,3,4,5] : List (Fin 6)).find? (fun j=>decide ((active j ([r31,r32,r32,r32,r31,r25] : List (Form 6))).length≤2))=some 0 := by rfl
private theorem coveredPick0Forms : inactive (0 : Fin 6) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=[r31,r32,r32,r32,r31,r25] := by rfl
private theorem coveredPick1 : ([1,2,3,4,5] : List (Fin 6)).find? (fun j=>decide ((active j ([r31,r32,r32,r32,r31,r25] : List (Form 6))).length≤2))=some 1 := by rfl
private theorem coveredPick1Forms : inactive (1 : Fin 6) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=[r31,r32,r32,r32,r31,r25] := by rfl
private theorem coveredPick2 : ([2,3,4,5] : List (Fin 6)).find? (fun j=>decide ((active j ([r31,r32,r32,r32,r31,r25] : List (Form 6))).length≤2))=some 2 := by rfl
private theorem coveredPick2Forms : inactive (2 : Fin 6) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=[r31,r32,r32,r32,r31,r25] := by rfl
private theorem coveredPick3 : ([3,4,5] : List (Fin 6)).find? (fun j=>decide ((active j ([r31,r32,r32,r32,r31,r25] : List (Form 6))).length≤2))=some 3 := by rfl
private theorem coveredPick3Forms : inactive (3 : Fin 6) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=[r31,r32,r32,r32,r31,r25] := by rfl
private theorem coveredPick4 : ([4,5] : List (Fin 6)).find? (fun j=>decide ((active j ([r31,r32,r32,r32,r31,r25] : List (Form 6))).length≤2))=some 4 := by rfl
private theorem coveredPick4Forms : inactive (4 : Fin 6) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=[r31,r32,r32,r32,r31,r25] := by rfl
private theorem coveredPick5 : ([5] : List (Fin 6)).find? (fun j=>decide ((active j ([r31,r32,r32,r32,r31,r25] : List (Form 6))).length≤2))=none := by rfl
private theorem coveredTail5 : discover 1 ([5] : List (Fin 6)) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=none := by
  rw [discover,coveredPick5]
private theorem coveredTail4 : discover 2 ([4,5] : List (Fin 6)) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=none := by
  rw [discover,coveredPick4]
  dsimp only
  rw [coveredPick4Forms,show ([4,5] : List (Fin 6)).erase 4=[5] from rfl,coveredTail5]
  rfl
private theorem coveredTail3 : discover 3 ([3,4,5] : List (Fin 6)) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=none := by
  rw [discover,coveredPick3]
  dsimp only
  rw [coveredPick3Forms,show ([3,4,5] : List (Fin 6)).erase 3=[4,5] from rfl,coveredTail4]
  rfl
private theorem coveredTail2 : discover 4 ([2,3,4,5] : List (Fin 6)) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=none := by
  rw [discover,coveredPick2]
  dsimp only
  rw [coveredPick2Forms,show ([2,3,4,5] : List (Fin 6)).erase 2=[3,4,5] from rfl,coveredTail3]
  rfl
private theorem coveredTail1 : discover 5 ([1,2,3,4,5] : List (Fin 6)) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=none := by
  rw [discover,coveredPick1]
  dsimp only
  rw [coveredPick1Forms,show ([1,2,3,4,5] : List (Fin 6)).erase 1=[2,3,4,5] from rfl,coveredTail2]
  rfl
private theorem coveredTail0 : discover 6 ([0,1,2,3,4,5] : List (Fin 6)) ([r31,r32,r32,r32,r31,r25] : List (Form 6))=none := by
  rw [discover,coveredPick0]
  dsimp only
  rw [coveredPick0Forms,show ([0,1,2,3,4,5] : List (Fin 6)).erase 0=[1,2,3,4,5] from rfl,coveredTail1]
  rfl
private theorem coveredOrder : discover 6 (List.finRange 6) (entries m19)=none := by
  change discover 6 [0,1,2,3,4,5] [r31,r32,r32,r32,r31,r25]=_
  exact coveredTail0
theorem covered_answer : solve line=.blocked := by simp [solve,coveredChart,greedy,coveredOrder]

private def r33 : Form 5 := ⟨0,#v[1,0,0,0,0]⟩
private def r34 : Form 5 := ⟨0,#v[0,1,0,0,0]⟩
private def r35 : Form 5 := ⟨0,#v[0,0,1,0,0]⟩
private def r36 : Form 5 := ⟨0,#v[0,0,0,1,0]⟩
private def r37 : Form 5 := ⟨0,#v[0,0,0,0,1]⟩
private def m20 : Chart 5 5 := #v[r33,r34,r35,r36,r37]
private def r38 : Form 5 := ⟨1,#v[0,0,0,2,2]⟩
private def m21 : Chart 5 5 := #v[r33,r38,r35,r36,r37]
private theorem openCaseStep0 : oneRow m20 ⟨1,3,4⟩=some m21 := by rfl
private def r39 : Form 5 := ⟨0,#v[0,0,2,1,1]⟩
private def m22 : Chart 5 5 := #v[r39,r38,r35,r36,r37]
private theorem openCaseStep1 : oneRow m21 ⟨0,1,2⟩=some m22 := by rfl
private def r40 : Form 5 := ⟨2,#v[0,0,0,2,2]⟩
private def m23 : Chart 5 5 := #v[r38,r38,r40,r36,r37]
private theorem openCaseStep2 : oneRow m22 ⟨0,3,4⟩=some m23 := by rfl
private theorem openCaseChart : eliminate stalled=some m23 := by
  change rows [⟨1,3,4⟩,⟨0,1,2⟩,⟨0,3,4⟩] (some (identity 5))=_
  rw [show identity 5=m20 from by rfl]
  simp only [rows,openCaseStep0,openCaseStep1,openCaseStep2]
private theorem openCasePick0 : ([0,1,2,3,4] : List (Fin 5)).find? (fun j=>decide ((active j ([r38,r38,r40,r36,r37] : List (Form 5))).length≤2))=some 0 := by rfl
private theorem openCasePick0Forms : inactive (0 : Fin 5) ([r38,r38,r40,r36,r37] : List (Form 5))=[r38,r38,r40,r36,r37] := by rfl
private theorem openCasePick1 : ([1,2,3,4] : List (Fin 5)).find? (fun j=>decide ((active j ([r38,r38,r40,r36,r37] : List (Form 5))).length≤2))=some 1 := by rfl
private theorem openCasePick1Forms : inactive (1 : Fin 5) ([r38,r38,r40,r36,r37] : List (Form 5))=[r38,r38,r40,r36,r37] := by rfl
private theorem openCasePick2 : ([2,3,4] : List (Fin 5)).find? (fun j=>decide ((active j ([r38,r38,r40,r36,r37] : List (Form 5))).length≤2))=some 2 := by rfl
private theorem openCasePick2Forms : inactive (2 : Fin 5) ([r38,r38,r40,r36,r37] : List (Form 5))=[r38,r38,r40,r36,r37] := by rfl
private theorem openCasePick3 : ([3,4] : List (Fin 5)).find? (fun j=>decide ((active j ([r38,r38,r40,r36,r37] : List (Form 5))).length≤2))=none := by rfl
private theorem openCaseTail3 : discover 2 ([3,4] : List (Fin 5)) ([r38,r38,r40,r36,r37] : List (Form 5))=none := by
  rw [discover,openCasePick3]
private theorem openCaseTail2 : discover 3 ([2,3,4] : List (Fin 5)) ([r38,r38,r40,r36,r37] : List (Form 5))=none := by
  rw [discover,openCasePick2]
  dsimp only
  rw [openCasePick2Forms,show ([2,3,4] : List (Fin 5)).erase 2=[3,4] from rfl,openCaseTail3]
  rfl
private theorem openCaseTail1 : discover 4 ([1,2,3,4] : List (Fin 5)) ([r38,r38,r40,r36,r37] : List (Form 5))=none := by
  rw [discover,openCasePick1]
  dsimp only
  rw [openCasePick1Forms,show ([1,2,3,4] : List (Fin 5)).erase 1=[2,3,4] from rfl,openCaseTail2]
  rfl
private theorem openCaseTail0 : discover 5 ([0,1,2,3,4] : List (Fin 5)) ([r38,r38,r40,r36,r37] : List (Form 5))=none := by
  rw [discover,openCasePick0]
  dsimp only
  rw [openCasePick0Forms,show ([0,1,2,3,4] : List (Fin 5)).erase 0=[1,2,3,4] from rfl,openCaseTail1]
  rfl
private theorem openCaseOrder : discover 5 (List.finRange 5) (entries m23)=none := by
  change discover 5 [0,1,2,3,4] [r38,r38,r40,r36,r37]=_
  exact openCaseTail0
theorem openCase_answer : solve stalled=.blocked := by simp [solve,openCaseChart,greedy,openCaseOrder]

end PhysicalPnp.WiringTernary.Fixtures
