import PhysicalPnp.WiringAdaptiveProbeSingleRail
import PhysicalPnp.SharingCircleShape

/-! Exact adaptive query bounds for a growing family on one fixed cyclic rail.
The graph of junction incidences is connected. Both the protocol simulation
and the direct upper bound operate on actual raw scalar responses. -/
namespace PhysicalPnp.WiringAdaptiveProbe

namespace Protocol

def reprogram (P : Protocol α t) (tune : Setting → Setting)
    (calibrate : Setting → Digit → Digit) : Protocol α t :=
  match P with
  | .stop a => .stop a
  | .ask s next => .ask (tune s) (fun r => (next (calibrate s r)).reprogram tune calibrate)

theorem reprogram_run (P : Protocol α t) (tune : Setting → Setting)
    (calibrate : Setting → Digit → Digit) (installed original : Setting → Digit)
    (response : ∀ s, calibrate s (installed (tune s))=original s) :
    (P.reprogram tune calibrate).run installed=P.run original := by
  induction P with
  | stop => rfl
  | ask s next ih => simp only [reprogram,run,response,ih]

end Protocol

namespace SingleRail

open SharingCircle (Order word)

def onOld (e : Order n) (P : Protocol α t) : Protocol α t :=
  P.reprogram (restrict n) (fun s r => r+offset e s)

def onCycle (e : Order n) (P : Protocol α t) : Protocol α t :=
  P.reprogram (lift e) (fun _ r => r)

theorem onOld_run (e p : Order n) (P : Protocol α t) :
    (onOld e P).run (meter (word e p))=P.run (meter (file e p)) :=
  P.reprogram_run _ _ _ _ (corrected e p)

theorem onCycle_run (e p : Order n) (P : Protocol α t) :
    (onCycle e P).run (meter (file e p))=P.run (meter (word e p)) :=
  P.reprogram_run _ _ _ _ (lifted e p)

end SingleRail

namespace Connected

open Disjointness (Bits Separate rail copies)
open SharingCircle (rot Site word)

abbrev stations (b : ℕ) := (b*6)*7
theorem station_count (b : ℕ) : stations b=42*b := by unfold stations; omega

def file (x y : Bits b) := SingleRail.file (rail b) (copies x y)

theorem file_iff (x y : Bits b) : HistoryCNF.BinarySAT (file x y) ↔ Separate x y :=
  (WiringSingleRail.file_iff ..).trans (Disjointness.file_iff x y)

theorem same_length (x y u v : Bits b) : (file x y).length=(file u v).length :=
  SharingCircle.same_length ..

theorem size (x y : Bits b) :
    (file x y).length≤1+(2*(stations b*4).size+3)*(39*stations b) :=
  SharingCircle.size ..

theorem connected (x y : Bits b) (u v : Site (stations b)) :
    SharingCircle.Path (rot _) (WiringSingleRail.copies (rail b) (copies x y)) u v :=
  SharingCircle.connected _ _ _

theorem proper (x y : Bits b) (v : Fin (stations b)) :
    v≠rot _ v ∧ rot _ v≠WiringSingleRail.copies (rail b) (copies x y) v ∧
      v≠WiringSingleRail.copies (rail b) (copies x y) v := by
  apply WiringSingleRail.proper
  intro a
  obtain ⟨⟨j,i⟩,rfl⟩ := (Disjointness.number b).surjective a
  rw [copies,Disjointness.block_at]
  exact fun h => (Disjointness.proper (x j) (y j) i).2.1
    ((congrArg Prod.snd ((Disjointness.number b).injective h)).symm)

def Decides (P : Protocol Bool t) (b : ℕ) : Prop :=
  ∀ x y : Bits b, P.run (meter (file x y))=true ↔ HistoryCNF.BinarySAT (file x y)

/-- The rail on `42*b` stations is exactly cyclic for every represented word. -/
theorem decision_capacity (P : Protocol Bool t) (correct : Decides P b) : 2^b ≤ 81^t := by
  apply Disjointness.decision_capacity (SingleRail.onOld (rail b) P)
  intro x y
  rw [Disjointness.file,SingleRail.onOld_run]
  exact (correct x y).trans (WiringSingleRail.file_iff ..)

/-- A fixed program uses at most one physical dial observation for each block. -/
def reader (b : ℕ) : Protocol Bool b := SingleRail.onCycle (rail b) (Disjointness.sequence b id)

theorem linear_reader (b : ℕ) : Decides (reader b) b := by
  intro x y
  rw [file,reader,SingleRail.onCycle_run]
  exact (Disjointness.linear_reader b x y).trans (WiringSingleRail.file_iff ..).symm

theorem digit (j : Fin b) (x y : Bits b) :
    read (SingleRail.lift (rail b) (Disjointness.pulse j)) (file x y) =
      some (if x j && y j then 0 else if x j || y j then 8 else 7) := by
  trans some (meter (file x y) (SingleRail.lift (rail b) (Disjointness.pulse j)))
  · exact meter_actual ..
  · rw [file,SingleRail.lifted]
    change some (meter (Disjointness.file x y) (Disjointness.pulse j))=_
    rw [meter,Disjointness.pulse_file,Option.getD_some]

end Connected
end PhysicalPnp.WiringAdaptiveProbe
