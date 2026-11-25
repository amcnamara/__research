import PhysicalPnp.WiringSATTriplesRaw
import PhysicalPnp.RingTapeSourceRanks

/-! The numeric port names of the unary tape stage. Names have a fixed tag
modulo twelve. Stage and occurrence indices increase in the compiler's
public clause-major order. Three unary fields in succession encode one row. -/
namespace PhysicalPnp.RingTapeTriples
open LocalReferenceSpin (Formula Acc Occ)
open SharingCircle (Triple)
open WiringSATTriples (Site)
open WiringResidue (Wiring)

def start (F : List (List α)) (extra i : ℕ) : ℕ :=
  ((F.take i).map (fun c => c.length+extra)).sum

theorem start_succ (F : List (List α)) (d : ℕ) (i : Fin F.length) :
    start F d (i.val+1)=start F d i.val+F[i].length+d := by
  unfold start
  rw [List.take_succ_eq_append_getElem i.isLt]
  simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,Nat.add_assoc]
  rfl

theorem start_mono (F : List (List α)) (d : ℕ) : Monotone (start F d) := by
  apply monotone_nat_of_le_succ
  intro j
  by_cases h : j<F.length
  · have step_ := start_succ F d ⟨j,h⟩
    simp only at step_
    omega
  · simp [start,List.take_of_length_le (Nat.le_of_not_gt h),
      List.take_of_length_le (by omega : F.length≤j+1)]

def index (F : List (List α)) (d : ℕ) (p : (c : Fin F.length) × Fin (F[c].length+d)) :=
  start F d p.1.val+p.2.val

theorem index_injective (F : List (List α)) (d : ℕ) : Function.Injective (index F d) := by
  have separated (i j : Fin F.length) (hi : i.val<j.val) (x : Fin (F[i].length+d)) :
      start F d i.val+x.val<start F d j.val := by
    have bound := start_mono F d (Nat.succ_le_of_lt hi)
    rw [start_succ F d i] at bound
    omega
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change start F d i.val+x.val=start F d j.val+y.val at h
  have same : i=j := by
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · have := separated i j lt x; omega
    · exact eq
    · have := separated j i gt y; omega
  subst j
  congr 1; exact Fin.ext (by omega)

def code (F : Formula n) : Site F → ℕ × ℕ
  | .inl k => (0,k.val)
  | .inr (.inl (i,s)) => (i.val,if s then 5 else 4)
  | .inr (.inr (.inl (p,s))) => (index F 1 p,if s then 7 else 6)
  | .inr (.inr (.inr (g,k))) => (index F 0 g,8+k.val)

def key (F : Formula n) (v : Site F) := 12*(code F v).1+(code F v).2

private theorem tags (F : Formula n) (v w : Site F) (h : key F v=key F w) :
    (code F v).1=(code F w).1 ∧ (code F v).2=(code F w).2 := by
  unfold key at h
  have bound (s : Site F) : (code F s).2<12 := by
    rcases s with f | (⟨_,s⟩ | (⟨_,s⟩ | ⟨_,k⟩))
    · exact f.isLt.trans (by decide)
    · cases s <;> simp [code]
    · cases s <;> simp [code]
    · change 8+k.val<12; omega
  have hv := bound v
  have hw := bound w
  omega

theorem key_injective (F : Formula n) : Function.Injective (key F) := by
  intro v w h
  obtain ⟨ix,tag⟩ := tags F v w h
  rcases v with a | (⟨i,b⟩ | (⟨p,b⟩ | ⟨g,k⟩)) <;>
    rcases w with a' | (⟨j,s⟩ | (⟨r,s⟩ | ⟨d,l⟩)) <;>
    (try cases b) <;> (try cases s) <;> simp [code] at ix tag ⊢
  all_goals first
    | omega
    | exact Fin.ext tag
    | exact Fin.ext ix
    | exact (index_injective F 1) ix
    | exact ⟨(index_injective F 0) ix,Fin.ext (by omega)⟩

def rows (F : Formula n) : Wiring ℕ := (WiringSATTriples.compile F).map (WiringResidue.move (key F))

def rowBytes (t : Triple ℕ) : Word :=
  RingTapeSource.unary t.a++RingTapeSource.unary t.b++RingTapeSource.unary t.c

def bytes (F : Formula n) : Word := (rows F).flatMap rowBytes

theorem rows_hold (F : Formula n) : (∃a,WiringSATTriples.Checks (rows F) a) ↔ ∃x,F.eval x=true :=
  (WiringSATTriples.map_feasible _ _ (key_injective F)).trans (WiringSATTriples.feasible F)

end PhysicalPnp.RingTapeTriples
