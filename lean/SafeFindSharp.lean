import SafeFindBreak
import SafeFindCaller

namespace SafeFind.Trace
open Stacks Print

abbrev findWord (S D : Schedule) (send : Display) (c : Machine.Table) (clock : Bound) :=
  original (solve S D (reader send c clock))

variable {S D : Schedule} {send : Display} {c : Machine.Table} {clock : Bound}
  {p : Source} {w : Word} {a : Answer}

theorem nonempty_iff (pos : ∀ n, 0<S n) :
    findWord S D send c clock p ≠ [] ↔
      (∃ w, Good p w) ∧ Required S D send c clock (Padding.pack p) := by
  constructor
  · intro ne
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ ne
    have good := (original_checked _ p).2 _ hw
    have names := good.2.1
    have main : solve S D (reader send c clock) (Padding.pack p) ≠ [] := by
      intro e
      simp [findWord,original,Padding.recover,e,verify] at ne
    exact ⟨⟨w,good⟩,(required_iff (Padding.packed_shape names) (pos _)).mpr
      ((exact_path (pos _) D _).mp main).2⟩
  · rintro ⟨⟨w,good⟩,service⟩
    have names := good.2.1
    have along := (required_iff (Padding.packed_shape names) (pos _)).mp service
    have main := (exact_path (pos _) D _).mpr
      ⟨live_start.mpr ⟨_,Padding.pad_good good⟩,along⟩
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ main
    have hit := (verified (pos _) D _).2 _ hv
    obtain ⟨z,hz,_⟩ := Padding.recovered
      (f:=solve S D (reader send c clock)) ⟨_,good⟩ ⟨_,hv,hit⟩
    rw [findWord,original,if_pos ((names_iff p).mpr names)]
    exact List.ne_nil_of_mem hz

theorem singleton (check : Checked p a) (ne : a≠[]) : ∃ w, a=[w] ∧ Good p w := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil ne
  have small := check.1
  rw [List.length_cons] at small
  have e := List.length_eq_zero_iff.mp (show xs.length = 0 by omega)
  subst xs
  exact ⟨_,rfl,check.2 _ (by simp)⟩

theorem service_suffices (ok : Service S D send c clock) (shape : Padding.Shape p) :
    Required S D send c clock p :=
  fun _ h r g _ => ok p shape h r g

/-- For the actual compiled solver this is a necessary and sufficient
condition on each satisfiable input. An off-path obligation cannot be
read back from success. There is no branch testing Required. -/
theorem exactSearch (S D : Schedule) (cs : Prog S) (cd : Prog D)
    (hd : Limited (fun n => 2^D n)) (pos : ∀ n, 0<S n)
    (send : Display) (printed : Prog send) (c : Machine.Table) (clock : Bound) :
    ∃ program : Cmd, ∃ n : Bound,
      (∀ bits, (machine program n bits).1 ∈ control program) ∧
      (∀ p, ∃ a, Returns program n p a ∧ Checked p a) ∧
      (∀ p, (¬∃ w, Good p w) → Returns program n p []) ∧
      (∀ p, (∃ w, Returns program n p [w]) ↔
        (∃ w, Good p w) ∧ Required S D send c clock (Padding.pack p)) := by
  have cost := original_code (search_code (reader_code printed c clock) cs cd hd pos)
  obtain ⟨program,n,same⟩ := compile cost
  refine ⟨program,n,control_closed program n,fun p => ⟨_,same _,original_checked _ p⟩,?_,?_⟩
  · intro p no
    have eq := same p
    rw [original_no _ p no] at eq
    exact eq
  · intro p
    rw [←nonempty_iff pos]
    constructor
    · rintro ⟨w,hw⟩ none
      have eq : findWord S D send c clock p = [w] :=
        serial_inj (congrArg (fun st => st.2.1) ((same p).symm.trans hw))
      rw [none] at eq
      contradiction
    · intro yes
      obtain ⟨w,e,_⟩ := singleton (original_checked _ _) yes
      have hw := same p
      change original _ _ = _ at e
      rw [e] at hw
      exact ⟨w,hw⟩

#print axioms nonempty_iff
#print axioms exactSearch
end SafeFind.Trace
