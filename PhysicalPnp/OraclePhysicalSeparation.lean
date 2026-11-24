import PhysicalPnp.OraclePhysicalDiagonal
import PhysicalPnp.OraclePhysicalMachine

/-! The same native machine checks the unary existential language for
every memory. Guess n bits, stream them into the address while checking
the unary input, read the selected cell once, and halt with its answer.
The joint diagonal uses all finite native tables and all polynomial clocks. -/
namespace PhysicalPnp.OraclePhysical.Native

def witnessMachine : Code where
  extraStates:=0
  workSymbols:=0
  transition _ input certificate symbol :=
    match input,certificate with
    | none,none=>.ask (.halt false) (.halt true)
    | some false,some b=>.step true true .stay symbol (.push b) (.live 0)
    | _,_=>.done false

private def single (w : Word) : Reader := .ask w (fun b=>.leaf b)

private theorem final_read (k : ℕ) (s : Config witnessMachine) :
    (fun b : Bool=>unroll witnessMachine k {s with control:=if b then .halt true else .halt false})=
      fun b=>UniqueProbeTranscript.Tree.leaf b := by
  funext b
  cases b <;> simp

private theorem scan (x w rev : Word) (p : ℤ) (tape : ℤ→Symbol witnessMachine.workSymbols)
    (t : ℕ) (h : x.length+1≤t) :
    unroll witnessMachine t ⟨p,.live 0,tape,x,w,rev⟩=
      if x=unary x.length ∧ w.length=x.length then single (rev.reverse++w) else .leaf false := by
  induction x generalizing w rev p tape t with
  | nil=>
    cases t with
    | zero=>simp at h
    | succ t=>
      cases w with
      | nil=>
        change (UniqueProbeTranscript.Tree.ask rev.reverse
          (fun b=>unroll witnessMachine t { (⟨p,.live 0,tape,[],[],rev⟩ : Config witnessMachine) with
            control:=if b then .halt true else .halt false}))=_
        rw [final_read]
        simp [unary,single]
      | cons b ws=>simp [unroll,witnessMachine,current,unary]
  | cons b xs ih=>
    cases t with
    | zero=>simp at h
    | succ t=>
      have enough : xs.length+1≤t := Nat.le_of_succ_le_succ h
      cases b with
      | true=>cases w <;> simp [unroll,witnessMachine,current,unary,List.replicate_succ]
      | false=>
        cases w with
        | nil=>simp [unroll,witnessMachine,current,unary]
        | cons b ws=>
          change unroll witnessMachine t (advance ⟨p,.live 0,tape,false::xs,b::ws,rev⟩ true true
            .stay (tape p) (.push b) (.live 0))=_
          change unroll witnessMachine t ⟨p+Direction.stay.offset,.live 0,Function.update tape p (tape p),
            xs,ws,b::rev⟩=_
          rw [ih _ _ _ _ _ enough]
          simp [unary,List.replicate_succ]

/-- Exact tree equality includes the single physical address and both
possible replies. Ill-formed certificate lengths and nonunary inputs reject. -/
theorem witness_tree (x w : Word) :
    tree witnessMachine (x.length+1) x w=verify x w := by
  have h:=scan x w [] 0 (fun i=>.inl (layout x w i)) (x.length+1) le_rfl
  simpa only [List.reverse_nil,List.nil_append,single,verify,tree,initial] using h

theorem witness_reads (a : Oracle) (x w : Word) :
    (tree witnessMachine (x.length+1) x w).cost a≤1 := by rw [witness_tree]; exact verify_cost a x w

theorem native_verifier (a : Oracle) : InNP a (language a) := by
  refine ⟨witnessMachine,Polynomial.X,Polynomial.X+1,fun x=>?_⟩
  simp only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,witness_tree]
  rw [verified]
  constructor
  · rintro ⟨w,size,hit⟩; exact ⟨w,size.le,hit⟩
  · rintro ⟨w,_,hit⟩
    have size : w.length=x.length := by
      by_contra bad
      simp [verify,bad,UniqueProbeTranscript.Tree.run] at hit
    exact ⟨w,size,hit⟩

abbrev Clocked := Code × Polynomial ℕ

theorem enumerate_clocks : ∃e : ℕ→Clocked,Function.Surjective e := by
  letI : Countable (Polynomial ℕ) := by
    letI : Countable (AddMonoidAlgebra ℕ ℕ) := (inferInstance : Countable (ℕ→₀ℕ))
    exact (Polynomial.toFinsupp_injective (R:=ℕ)).countable
  exact exists_surjective_nat Clocked

def unaryReader (m : Clocked) (n : ℕ) := tree m.1 (m.2.eval n) (unary n) []

theorem excludes_clocks (a : Oracle) (codes : ℕ→Clocked) (onto : Function.Surjective codes)
    (hard : ∀i (p : Polynomial ℕ) (lower : ℕ),∃n>lower,
      (unaryReader (codes i) n).run a≠language a (unary n) ∨ p.eval n<(unaryReader (codes i) n).cost a) :
    ¬InP a (language a) := by
  rintro ⟨M,p,decides⟩
  obtain ⟨i,hi⟩:=onto (M,p)
  obtain ⟨n,_,failure⟩:=hard i p 0
  simp only [unaryReader,hi] at failure
  rcases failure with mistake|cost
  · apply mistake
    simpa only [unary,List.length_replicate] using decides (unary n)
  · exact Nat.not_lt_of_ge (tree_cost M (p.eval n) (unary n) [] a) cost

theorem sparse_separation_extending (seed : Prefix) :
    ∃a : Oracle,Sparse a ∧ Extends seed a ∧ InNP a (language a) ∧ ¬InP a (language a) := by
  obtain ⟨codes,onto⟩:=enumerate_clocks
  obtain ⟨a,sparse,frozen,hard⟩:=defeats_with_prefix seed (fun i=>unaryReader (codes i))
  exact ⟨a,sparse,frozen,native_verifier a,excludes_clocks a codes onto hard⟩

theorem sparse_separation_after (B : ℕ) :
    ∃a : Oracle,Sparse a ∧ (∀w : Word,w.length≤B → a w=false) ∧
      InNP a (language a) ∧ ¬InP a (language a) := by
  obtain ⟨a,sparse,freeze,yes,no⟩:=sparse_separation_extending ⟨B,fun _=>none⟩
  refine ⟨a,sparse,fun w bound=>?_,yes,no⟩
  simpa [Prefix.read,bound] using freeze w bound

theorem sparse_separation : ∃a : Oracle,Sparse a ∧ InNP a (language a) ∧ ¬InP a (language a) := by
  obtain ⟨a,s,_,yes,no⟩:=sparse_separation_after 0
  exact ⟨a,s,yes,no⟩

end PhysicalPnp.OraclePhysical.Native
