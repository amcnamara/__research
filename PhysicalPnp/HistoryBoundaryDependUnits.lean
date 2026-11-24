import PhysicalPnp.BinarySATMembership

/-! A family of ordinary SAT files consisting of copies of one positive
unit clause. Its Boolean formula always has a model. Its signed selection
verifier has exactly one accepting mask of the required length. -/
namespace PhysicalPnp.HistoryBoundaryDepend.Units

open BinarySATGrammar

private def row : Word := [true,true,true,false,false]
private def chosenRow : Word := [false,false,true,false,false]

def input : ℕ → Word
  | 0 => [false]
  | n+1 => row ++ input n

def witness : ℕ → Word
  | 0 => [false]
  | n+1 => chosenRow ++ witness n

theorem serialized (n : ℕ) : BinarySATRaw.code (List.replicate n [([],true)])=input n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change row ++ BinarySATRaw.code (List.replicate n [([],true)]) = row ++ input n
    rw [ih]

theorem length (n : ℕ) : (input n).length=5*n+1 ∧ (witness n).length=5*n+1 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [input,witness,row,chosenRow,ih,Nat.mul_succ]

theorem satisfiable (n : ℕ) : HistoryCNF.binarySATLanguage (input n)=true := by
  apply (HistoryCNF.binarySATLanguage_correct _).mpr
  rw [←serialized]
  refine ⟨_,BinarySATRaw.parse_code _,fun _ => true,?_⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change (true && (BinarySATRaw.meaning (List.replicate n [([],true)])).eval (fun _ => true))=true
    simpa only [Bool.true_and] using ih

private theorem bad (xs : BinarySATGrammar.Tape) : run .bad xs=.bad := by
  induction xs with
  | nil => rfl
  | cons p xs ih => exact ih

private theorem block (a b c d e : Bool) :
    run .top (row.zip [a,b,c,d,e]) = if [a,b,c,d,e]=chosenRow then .top else .bad := by
  decide +revert

theorem unique (n : ℕ) (z : Word) (len : z.length=(input n).length) :
    valid (input n) z=true ↔ z=witness n := by
  change decide (run .top ((input n).zip z)=.done)=true ↔ _
  rw [decide_eq_true_eq]
  induction n generalizing z with
  | zero =>
    cases z with
    | nil => simp [input] at len
    | cons a zs =>
      have tail : zs=[] := by simpa [input] using len
      subst zs
      cases a <;> decide
  | succ n ih =>
    rcases z with _|⟨a,z⟩
    · simp [input,row] at len
    rcases z with _|⟨b,z⟩
    · simp [input,row] at len
    rcases z with _|⟨c,z⟩
    · simp [input,row] at len
    rcases z with _|⟨d,z⟩
    · simp [input,row] at len
    rcases z with _|⟨e,z⟩
    · simp [input,row] at len
    have rem : z.length=(input n).length := by simpa [input,row] using len
    change run .top (row.zip [a,b,c,d,e] ++ (input n).zip z)=.done ↔
      [a,b,c,d,e] ++ z=chosenRow ++ witness n
    have append (q : State) (s t : Tape) : run q (s++t)=run (run q s) t := List.foldl_append
    rw [append,block]
    by_cases header : [a,b,c,d,e]=chosenRow
    · simp [header,ih z rem]
    · rw [if_neg header,bad]
      simp only [reduceCtorEq,false_iff]
      intro same
      exact header (congrArg (List.take 5) same)

theorem accepts_iff (n : ℕ) (z : Word) : BinarySATVerifier.accepts (input n) z=true ↔ z=witness n := by
  constructor
  · intro yes
    obtain ⟨len,ok,_⟩ := (BinarySATMembership.accepts_iff _ _).mp yes
    exact (unique n z len).mp ok
  · rintro rfl
    obtain ⟨v,len,framed,consistent⟩ := (BinarySATGrammar.sat_iff _).mp (satisfiable n)
    have uniqueWord := (unique n v len).mp framed
    exact uniqueWord ▸ (BinarySATMembership.accepts_iff _ _).mpr ⟨len,framed,consistent⟩

end PhysicalPnp.HistoryBoundaryDepend.Units
