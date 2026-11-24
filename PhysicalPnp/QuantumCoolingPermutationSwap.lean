import PhysicalPnp.QuantumCoolingPermutation

/-! A gate-level positive control. From an all-zero n-qubit reservoir, swap
the unknown system into the reservoir and flip precisely the system positions
where the *supplied* target has a one. -/
namespace PhysicalPnp.QuantumCoolingPermutation
abbrev Bits (n : ℕ) := Fin n→Bool
abbrev Registers (n : ℕ) := Bits n × Bits n

inductive Gate (n : ℕ) where
  | swap (site : Fin n)
  | notSystem (site : Fin n)

def act : Gate n→Registers n→Registers n
  | .swap i,(x,r) => (Function.update x i (r i),Function.update r i (x i))
  | .notSystem i,(x,r) => (Function.update x i (!(x i)),r)

def run (gates : List (Gate n)) (z : Registers n) := gates.foldl (fun w g=>act g w) z

def bitGates (i : Fin n) (target : Bool) : List (Gate n) :=
  if target then [.swap i,.notSystem i] else [.swap i]

def circuit (target : Bits n) := (List.finRange n).flatMap (fun i=>bitGates i (target i))

def knownWord (target : Bits n) : Equiv.Perm (Registers n) where
  toFun z := (fun i=>z.2 i ^^ target i,z.1)
  invFun z := (z.2,fun i=>z.1 i ^^ target i)
  left_inv z := by
    refine Prod.ext rfl ?_
    funext i
    change ((z.2 i ^^ target i) ^^ target i)=z.2 i
    cases z.2 i <;> cases target i <;> rfl
  right_inv z := by
    refine Prod.ext ?_ rfl
    funext i
    change ((z.1 i ^^ target i) ^^ target i)=z.1 i
    cases z.1 i <;> cases target i <;> rfl

private def site (z : Registers n) (j : Fin n) := (z.1 j,z.2 j)
private def written (target : Bool) (bits : Bool×Bool) := (bits.2 ^^ target,bits.1)

private theorem bit_effect (i j : Fin n) (t : Bool) (z : Registers n) :
    site (run (bitGates i t) z) j=if j=i then written t (site z j) else site z j := by
  obtain ⟨x,r⟩ := z
  by_cases same : j=i
  · subst j
    cases t <;> simp [run,bitGates,site,act,written]
  · cases t <;> simp [run,bitGates,site,act,Function.update_of_ne same,same]

private theorem distinct_effect (target : Bits n) (indices : List (Fin n)) (nd : indices.Nodup)
    (z : Registers n) (j : Fin n) :
    site (run (indices.flatMap (fun i=>bitGates i (target i))) z) j=
      if j∈indices then written (target j) (site z j) else site z j := by
  induction indices generalizing z with
  | nil => simp [run]
  | cons i is ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,show ∀(g h : List (Gate n)),run (g++h) z=run h (run g z) from fun _ _=>List.foldl_append ..,
      ih tail,bit_effect]
    by_cases same : j=i
    · subst j; simp [fresh]
    · simp [same]

theorem circuit_implements (target : Bits n) (z : Registers n) : run (circuit target) z=knownWord target z := by
  have atSite (i : Fin n) : site (run (circuit target) z) i=written (target i) (site z i) := by
    simpa only [circuit,List.mem_finRange,if_true] using distinct_effect target _ (List.nodup_finRange n) z i
  exact Prod.ext (funext fun i=>congrArg Prod.fst (atSite i)) (funext fun i=>congrArg Prod.snd (atSite i))

theorem clean_prepare (target x : Bits n) : run (circuit target) (x,fun _=>false)=(target,x) := by
  rw [circuit_implements]
  refine Prod.ext ?_ rfl
  funext i
  change (false ^^ target i)=target i
  simp

theorem gate_count (target : Bits n) : (circuit target).length=n+(List.finRange n).countP target := by
  have count (is : List (Fin n)) :
      (is.flatMap (fun i=>bitGates i (target i))).length=is.length+is.countP target := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.countP_cons,List.length_cons]
      cases h : target i <;> simp [bitGates,h] <;> omega
  simpa only [circuit,List.length_finRange] using count (List.finRange n)

/-- With the target already prepared in the reservoir, n ordinary SWAPs
suffice and the old system word is preserved in the reservoir. -/
theorem swap_prepared (x target : Bits n) :
    run (circuit (fun _ : Fin n=>false)) (x,target)=(target,x) ∧
      (circuit (fun _ : Fin n=>false)).length=n := by
  constructor
  · rw [circuit_implements]; refine Prod.ext ?_ rfl; funext i; exact Bool.xor_false _
  · simp [gate_count]

end PhysicalPnp.QuantumCoolingPermutation
