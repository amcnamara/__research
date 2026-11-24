import PhysicalPnp.FixedSearchDotSpacer

/-! A byte-preserving filter with bounded lookahead. Copy the initial
singleton clauses whose first name has a binary digit. At the first
other row, discard a consecutive run of the eight-bit zero-name
tautology and relay the remaining file. Encountering a second literal
in an initial row switches directly to relay mode. -/
namespace PhysicalPnp.FixedSearch.DotSpacerReader

def marker : Word := [true,true,true,false,true,false,false,false]

private def markerTail : Word → Option Word
  | true::true::true::false::true::false::false::false::xs => some xs
  | _ => none

private theorem marker_match {w rest : Word} (h : markerTail w=some rest) : w=marker++rest := by
  unfold markerTail at h
  split at h <;> simp_all [marker]

private def relay : Word → Word × ℕ
  | [] => ([],1)
  | b::bs => let r := relay bs; (b::r.1,r.2+2)

private theorem relay_spec (w : Word) : relay w=(w,2*w.length+1) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp only [relay,ih,List.length_cons,Prod.mk.injEq,true_and]; omega

private def skip (w : Word) : Word × ℕ :=
  match h : markerTail w with
  | some rest => let r := skip rest; (r.1,r.2+9)
  | none => let r := relay w; (r.1,r.2+9)
termination_by w.length
decreasing_by rw [marker_match h]; simp [marker]; omega

private theorem skip_marker (rest : Word) : (skip (marker++rest)).1=(skip rest).1 := by
  rw [skip]
  rfl

private theorem skip_stop {w : Word} (h : markerTail w=none) : (skip w).1=w := by
  rw [skip,h,relay_spec]

private theorem skip_bounds (w : Word) :
    (skip w).1.length≤w.length ∧ (skip w).2≤2*w.length+10 := by
  generalize len : w.length=n
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rw [skip]
    split
    next rest hit =>
      have shorter : n=8+rest.length := by rw [←len,marker_match hit]; simp [marker]; omega
      have bounds := ih rest.length (by omega) rest rfl
      dsimp only
      omega
    next => simp only [relay_spec]; omega

private structure Piece where
  kept : Word
  inName : Bool
  rest : Word

private def piece : Bool → Word → Option Piece
  | false,true::true::s::true::v::rest => some ⟨[true,true,s,true,v],true,rest⟩
  | true,true::v::rest => some ⟨[true,v],true,rest⟩
  | true,false::false::rest => some ⟨[false,false],false,rest⟩
  | _,_ => none

private theorem piece_spec {p : Bool} {w : Word} {c : Piece} (hit : piece p w=some c) :
    w=c.kept++c.rest ∧ 0<c.kept.length := by
  unfold piece at hit
  split at hit <;> simp only [Option.some.injEq,reduceCtorEq] at hit
  all_goals first | contradiction | (subst c; simp)

/-- Charges bit inspections and copies, including the complete relayed
suffix. Each successful piece spends five operations per retained bit
for its fixed lookahead, temporary list, length and emitted prefix.
An unsuccessful lookahead reserves six operations. -/
private def clean (p : Bool) (w : Word) : Word × ℕ :=
  match h : piece p w with
  | some c =>
    let r := clean c.inName c.rest
    (c.kept++r.1,5*c.kept.length+r.2)
  | none =>
    let r := if p then relay w else skip w
    (r.1,r.2+6)
termination_by w.length
decreasing_by
  obtain ⟨formed,pos⟩ := piece_spec h
  rw [formed,List.length_append]
  omega

private theorem clean_bounds (p : Bool) (w : Word) :
    (clean p w).1.length≤w.length ∧ (clean p w).2≤5*w.length+16 := by
  generalize len : w.length=n
  induction n using Nat.strong_induction_on generalizing p w with
  | h n ih =>
    rw [clean]
    split
    next c cmd =>
      obtain ⟨formed,pos⟩ := piece_spec cmd
      have size : n=c.kept.length+c.rest.length := by rw [←len,formed,List.length_append]
      have bounds := ih c.rest.length (by omega) c.inName c.rest rfl
      simp only [List.length_append]
      omega
    next =>
      have bounds := skip_bounds w
      cases p <;> simp only [Bool.false_eq_true,if_false,if_true,relay_spec] <;> omega

def filterReport (w : Word) : Word × ℕ := clean false w
def unspace (w : Word) : Word := (filterReport w).1

theorem filter_bounds (w : Word) :
    (unspace w).length≤w.length ∧ (filterReport w).2≤5*w.length+16 := clean_bounds false w

end PhysicalPnp.FixedSearch.DotSpacerReader
