import PhysicalPnp.IncidenceBagColorSATMenuDirect
import PhysicalPnp.Transmission

/-! A finite retained record and later adaptive binary replies select a menu of
complete third color classes. Local operations and the source-side predicates
are unrestricted. A stopped branch has no extra timing or length channel. -/

namespace PhysicalPnp.IncidenceBag.Color.SAT.Menu.Channel

abbrev Proposal := ℕ → Bool
abbrev MenuList (t : ℕ) := Fin t → Option Proposal

/-- Every reply is an arbitrary Boolean function of the original binary file.
The next question can depend on the entire preceding branch. -/
inductive Tree (t : ℕ) : ℕ → Type where
  | done {q : ℕ} (proposals : MenuList t) : Tree t q
  | ask {q : ℕ} (test : Word → Bool) (branch : Bool → Tree t q) : Tree t (q+1)

namespace Tree

def run : Tree t q → Word → MenuList t
  | .done ps,_ => ps
  | .ask test branch,x => (branch (test x)).run x

/-- Pad an early-stopped transcript with zeros. Stopping is prescribed by
the receiver's tree and preceding replies. -/
def transcript : Tree t q → Word → Bits q
  | .done _,_ => fun _=>false
  | .ask test branch,x => Fin.cons (test x) ((branch (test x)).transcript x)

def menuAt : Tree t q → Bits q → MenuList t
  | .done ps,_ => ps
  | .ask _ branch,bs => (branch (bs 0)).menuAt (Fin.tail bs)

theorem replay (T : Tree t q) (x : Word) : T.menuAt (T.transcript x)=T.run x := by
  induction T with
  | done=>rfl
  | ask test branch ih=>simpa only [menuAt,transcript,run,Fin.cons_zero,Fin.tail_cons] using ih (test x)

end Tree

/-- Separate the information available before and after the source file
has left the receiver. -/
structure Protocol (R : Type*) (q t : ℕ) where
  prepare : Word → R
  reader : R → Tree t q

def passes (s : Bits k) (H : Proposal) : Bool :=
  let board:=raw (file s)
  (Third.check board.edges Finset.univ (sites H board.sites)).value.isSome

theorem decoded (s : Bits k) (H : Proposal) (yes : passes s H=true) : decode k H=s := by
  unfold passes at yes
  dsimp only at yes
  rw [raw_board] at yes
  exact decode_valid s H ((Third.check_iff ..).mp yes)

/-- A menu position can be vacant, including when every position is vacant. -/
def succeeds (P : Protocol R q t) (s : Bits k) : Bool :=
  let x:=file s
  let ps:=(P.reader (P.prepare x)).run x
  (List.finRange t).any fun j=>(ps j).any (passes s)

theorem succeeds_iff (P : Protocol R q t) (s : Bits k) :
    succeeds P s=true ↔ ∃ j H, (P.reader (P.prepare (file s))).run (file s) j=some H ∧ passes s H=true := by
  unfold succeeds
  simp only [List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨j,h⟩
    cases ans:(P.reader (P.prepare (file s))).run (file s) j with
    | none=>simp [ans] at h
    | some H=>exact ⟨j,H,ans,by simpa [ans] using h⟩
  · rintro ⟨j,H,found,yes⟩
    exact ⟨j,by simp [found,yes]⟩

def covered (k : ℕ) (P : Protocol R q t) : Finset (Bits k) :=
  Finset.univ.filter (fun s=>succeeds P s=true)

/-- Every successful input is the decoding of a triple consisting of a
record, padded reply transcript and proposal index. -/
theorem covered_card [Fintype R] (k : ℕ) (P : Protocol R q t) :
    (covered k P).card ≤ Fintype.card R * 2^q * t := by
  classical
  let image (z : R × Bits q × Fin t) : Bits k :=
    decode k (((P.reader z.1).menuAt z.2.1 z.2.2).getD (fun _=>false))
  have incl : covered k P ⊆ (Finset.univ : Finset (R × Bits q × Fin t)).image image := by
    intro s hs
    obtain ⟨j,H,win,ok⟩:=(succeeds_iff P s).mp (Finset.mem_filter.mp hs).2
    let T:=P.reader (P.prepare (file s))
    refine Finset.mem_image.mpr ⟨(P.prepare (file s),T.transcript (file s),j),Finset.mem_univ _,?_⟩
    change decode k ((T.menuAt (T.transcript (file s)) j).getD _)=s
    rw [T.replay,show T.run (file s) j=some H from win]
    exact decoded s H ok
  simpa [Bits,Nat.mul_assoc] using (Finset.card_le_card incl).trans (Finset.card_image_le)

theorem covered_clipped [Fintype R] (k : ℕ) (P : Protocol R q t) :
    (covered k P).card ≤ min (2^k) (Fintype.card R*2^q*t) := by
  exact le_min (by simpa [Bits] using Finset.card_le_card (Finset.subset_univ (covered k P)))
    (covered_card k P)

theorem cover_all [Fintype R] (k : ℕ) (P : Protocol R q t) (ok : ∀ s : Bits k,succeeds P s=true) :
    2^k ≤ Fintype.card R*2^q*t := by
  have full : covered k P=Finset.univ := by ext s; simp [covered,ok]
  simpa [full,Bits] using covered_card k P

/-- A proposal may be tested before the next binary transmission. A
successful test finishes the task, and a failed test returns its single
rejection flag. Each later question may depend on all previous replies. -/
inductive Script : ℕ → ℕ → Type where
  | stop {q t : ℕ} : Script q t
  | ask {q t : ℕ} (test : Word→Bool) (branch : Bool→Script q t) : Script (q+1) t
  | offer {q t : ℕ} (proposal : Proposal) (onFailure : Script q t) : Script q (t+1)

namespace Script

def success : Script q t → Bits k → Bool
  | .stop,_=>false
  | .ask test branch,s=>(branch (test (file s))).success s
  | .offer H later,s=>passes s H || later.success s

private def prepend (H : Proposal) : Tree t q → Tree (t+1) q
  | .done ps=>.done (Fin.cons (some H) ps)
  | .ask test branch=>.ask test (fun b=>prepend H (branch b))

private theorem prepend_run (H : Proposal) (T : Tree t q) (x : Word) :
    (prepend H T).run x=Fin.cons (some H) (T.run x) := by
  induction T with
  | done=>rfl
  | ask test branch ih=>exact ih (test x)

/-- Simulate earlier proposals as failed when assembling a transcript's
menu. If any earlier proposal succeeds then the entire run has succeeded. -/
def menu : Script q t → Tree t q
  | .stop=>.done (fun _=>none)
  | .ask test branch=>.ask test (fun b=>(branch b).menu)
  | .offer H later=>prepend H later.menu

theorem menu_success (S : Script q t) (s : Bits k) :
    ((List.finRange t).any fun j=>(S.menu.run (file s) j).any (passes s))=S.success s := by
  induction S with
  | stop=>simp [menu,Tree.run,success]
  | ask test branch ih=>exact ih (test (file s))
  | offer H later ih=>
    simp only [menu,prepend_run,List.finRange_succ,List.any_cons,Fin.cons_zero,Option.any_some,
      List.any_map,Function.comp_def,Fin.cons_succ,success,←ih]

end Script

theorem interleaved_card [Fintype R] (k : ℕ) (prepare : Word→R) (reader : R→Script q t) :
    (Finset.univ.filter (fun s : Bits k=>(reader (prepare (file s))).success s=true)).card
      ≤ Fintype.card R*2^q*t := by
  let P : Protocol R q t:=⟨prepare,fun r=>(reader r).menu⟩
  simpa only [covered,succeeds,P,Script.menu_success] using covered_card k P

/-- Uniform forced signs and an input-independent finite shared random
seed. Each seed fixes the preparation, all adaptive questions and menus. -/
def fraction (k : ℕ) (P : Protocol R q t) : ℚ := ((covered k P).card:ℚ)/(2:ℚ)^k

theorem shared_bound [Fintype R] [Fintype I] (k : ℕ) (plans : I → Protocol R q t)
    (mass : I→ℚ) (pos : ∀i,0≤mass i) (normal : ∑i,mass i=1) :
    ∑i,mass i*fraction k (plans i) ≤ ((Fintype.card R:ℚ)*2^q*t)/(2:ℚ)^k := by
  let cap:ℚ:=((Fintype.card R:ℚ)*2^q*t)/(2:ℚ)^k
  have each (i : I) : fraction k (plans i) ≤ cap := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast covered_card k (plans i)
  calc
    _ ≤ ∑i,mass i*cap := Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (each i) (pos i)
    _ = _ := by rw [←Finset.sum_mul,normal,one_mul]

theorem decision (s : Bits k) : HistoryCNF.binarySATLanguage (file s)=true :=
  (HistoryCNF.binarySATLanguage_correct _).2 (file_sat s)

theorem raw_count (k : ℕ) (P : Protocol R q t) :
    ((covered k P).image file).card=(covered k P).card :=
  Finset.card_image_of_injective _ (file_injective k)

/-- Success probability for the fixed raw file corresponding to one sign word. -/
def chance [Fintype I] (plans : I → Protocol R q t) (mass : I→ℚ) (s : Bits k) : ℚ :=
  ∑i,mass i*(if succeeds (plans i) s=true then 1 else 0)

theorem average_eq [Fintype I] (k : ℕ) (plans : I → Protocol R q t) (mass : I→ℚ) :
    (∑s : Bits k,chance plans mass s)/(2:ℚ)^k=∑i,mass i*fraction k (plans i) := by
  unfold chance fraction
  rw [Finset.sum_comm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Finset.mul_sum,Finset.sum_boole]
  unfold covered
  ring

theorem hard_file [Fintype R] [Fintype I] (k : ℕ) (plans : I → Protocol R q t)
    (mass : I→ℚ) (pos : ∀i,0≤mass i) (normal : ∑i,mass i=1) :
    ∃s : Bits k,chance plans mass s ≤ ((Fintype.card R:ℚ)*2^q*t)/(2:ℚ)^k := by
  let cap:ℚ:=((Fintype.card R:ℚ)*2^q*t)/(2:ℚ)^k
  have h:=(div_le_iff₀ (by positivity : 0<(2:ℚ)^k)).mp
    ((average_eq k plans mass).trans_le (shared_bound k plans mass pos normal))
  have sum : (∑s : Bits k,chance plans mass s) ≤ ∑_ : Bits k,cap := by
    change _≤cap*(2:ℚ)^k at h
    simpa [Bits,nsmul_eq_mul,mul_comm] using h
  obtain ⟨s,_,hs⟩:=Finset.exists_le_of_sum_le Finset.univ_nonempty sum
  exact ⟨s,hs⟩

theorem guarantee [Fintype R] [Fintype I] (k : ℕ) (plans : I → Protocol R q t)
    (mass : I→ℚ) (pos : ∀i,0≤mass i) (normal : ∑i,mass i=1) (p : ℚ)
    (works : ∀s : Bits k,p≤chance plans mass s) :
    p*(2:ℚ)^k ≤ (Fintype.card R:ℚ)*2^q*t := by
  obtain ⟨s,small⟩:=hard_file k plans mass pos normal
  exact (le_div_iff₀ (by positivity)).mp ((works s).trans small)

/-- The construction uses the signed singleton clauses in the actual file. -/
def signWord (k : ℕ) (x : Word) : Bits k :=
  match HistoryCNF.parse x with
  | none=>fun _=>false
  | some F=>signs F k

theorem signWord_file (s : Bits k) : signWord k (file s)=s := by
  simp only [signWord,file,HistoryCNF.parse_serialize,signs_read]

/-- A fixed schedule of Boolean questions is one instance of the adaptive tree. -/
def polls : {q : ℕ} → (Fin q→Word→Bool) → (Bits q→MenuList t) → Tree t q
  | 0,_,out=>.done (out Fin.elim0)
  | _+1,test,out=>.ask (test 0) (fun b=>polls (Fin.tail test) (fun bs=>out (Fin.cons b bs)))

theorem run_polls (test : Fin q→Word→Bool) (out : Bits q→MenuList t) (x : Word) :
    (polls test out).run x=out (fun i=>test i x) := by
  induction q with
  | zero=>exact congrArg out (Subsingleton.elim ..)
  | succ q ih=>
    rw [polls,Tree.run,ih]
    exact congrArg out (Fin.cons_self_tail (fun i=>test i x))

def joinSigns (a : Bits b) (u : Bits q) (v : Bits h) : Bits (b+(q+h)) :=
  Fin.append a (Fin.append u v)

private def first (b q h : ℕ) (s : Bits (b+(q+h))) : Bits b := fun i=>s (i.castAdd (q+h))
private def middle (b q h : ℕ) (s : Bits (b+(q+h))) : Bits q := fun i=>s ((i.castAdd h).natAdd b)
private def last (b q h : ℕ) (s : Bits (b+(q+h))) : Bits h := fun i=>s ((i.natAdd q).natAdd b)

private theorem first_join (a : Bits b) (u : Bits q) (v : Bits h) :
    first b q h (joinSigns a u v)=a := by funext i; exact Fin.append_left ..
private theorem middle_join (a : Bits b) (u : Bits q) (v : Bits h) :
    middle b q h (joinSigns a u v)=u := by funext i; simp [middle,joinSigns,Fin.append_left,Fin.append_right]
private theorem last_join (a : Bits b) (u : Bits q) (v : Bits h) :
    last b q h (joinSigns a u v)=v := by funext i; simp [last,joinSigns,Fin.append_right]

private theorem parts (s : Bits (b+(q+h))) :
    joinSigns (first b q h s) (middle b q h s) (last b q h s)=s := by
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · exact Fin.append_left ..
  · rw [joinSigns,Fin.append_right]
    refine Fin.addCases (fun j=>?_) (fun j=>?_) j
    · exact Fin.append_left ..
    · exact Fin.append_right ..

/-- Store the first b signs, read the next q, and enumerate at most t
suffixes in a fixed binary order. Surplus proposal slots are vacant. -/
def prefixPlan (b q h t : ℕ) : Protocol (Bits b) q t where
  prepare x:=first b q h (signWord _ x)
  reader a:=polls (fun i x=>middle b q h (signWord _ x) i) (fun u j=>
    if hj:j.val<2^h then some (choice (joinSigns a u ((Transmission.wordIndex h).symm ⟨j.val,hj⟩)))
    else none)

private theorem prefix_menu (a : Bits b) (u : Bits q) (v : Bits h) (j : Fin t) :
    let s:=joinSigns a u v
    let P:=prefixPlan b q h t
    (P.reader (P.prepare (file s))).run (file s) j=
      if hj:j.val<2^h then some (choice (joinSigns a u ((Transmission.wordIndex h).symm ⟨j.val,hj⟩))) else none := by
  simp only [prefixPlan,signWord_file,run_polls,first_join,middle_join]

theorem prefix_wins (a : Bits b) (u : Bits q) (v : Bits h) (fits : ((Transmission.wordIndex h) v).val<t) :
    succeeds (prefixPlan b q h t) (joinSigns a u v)=true := by
  let j:Fin t:=⟨((Transmission.wordIndex h) v).val,fits⟩
  apply (succeeds_iff ..).mpr
  refine ⟨j,choice (joinSigns a u v),?_,accepted_choice _⟩
  rw [prefix_menu]
  simp [j,(Transmission.wordIndex h v).isLt]

theorem exact_prefix (b q h t : ℕ) :
    (covered (b+(q+h)) (prefixPlan b q h t)).card=2^b*2^q*min t (2^h) := by
  let P:=prefixPlan b q h t
  let rank (j : Fin (min t (2^h))) : Fin (2^h):=⟨j.val,j.isLt.trans_le (min_le_right ..)⟩
  let word (z : Bits b × Bits q × Fin (min t (2^h))) :=
    joinSigns z.1 z.2.1 ((Transmission.wordIndex h).symm (rank z.2.2))
  have passes_word (z) : succeeds P (word z)=true := by
    apply prefix_wins
    rw [Equiv.apply_symm_apply]
    exact z.2.2.isLt.trans_le (min_le_left ..)
  have inject : Function.Injective word := by
    rintro ⟨a,u,j⟩ ⟨a',u',j'⟩ eq
    change joinSigns a u _=joinSigns a' u' _ at eq
    have ha:=congrArg (first b q h) eq
    have hu:=congrArg (middle b q h) eq
    have hj:=congrArg (last b q h) eq
    simp only [first_join] at ha
    simp only [middle_join] at hu
    simp only [last_join,Equiv.apply_eq_iff_eq] at hj
    exact Prod.ext ha (Prod.ext hu (Fin.ext (congrArg (fun z : Fin (2^h)=>z.val) hj)))
  have low : 2^b*2^q*min t (2^h) ≤ (covered (b+(q+h)) P).card := by
    let assign (z) : ↥(covered (b+(q+h)) P):=⟨word z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,passes_word z⟩⟩
    have cap:=Fintype.card_le_of_injective assign (fun _ _ eq=>inject (congrArg Subtype.val eq))
    simpa [Bits,Nat.mul_assoc] using cap
  apply Nat.le_antisymm _ low
  by_cases few:t≤2^h
  · simpa [P,Bits,min_eq_left few] using covered_card (b+(q+h)) P
  · have capped:=Finset.card_le_card (Finset.subset_univ (covered (b+(q+h)) P))
    simpa [Bits,min_eq_right (Nat.le_of_not_ge few),pow_add,Nat.mul_assoc,P] using capped

theorem exact_prefix_of_le (k b q t : ℕ) (room : b+q≤k) :
    (covered k (prefixPlan b q (k-(b+q)) t)).card=2^b*2^q*min t (2^(k-(b+q))) := by
  have dim : b+(q+(k-(b+q)))=k := by omega
  exact (congrArg (fun j=>(covered j (prefixPlan b q (k-(b+q)) t)).card) dim.symm).trans
    (exact_prefix b q _ t)

/-- When all suffixes are offered, every individual file obtains a successful
complete class. This includes zero stored bits, zero replies and no suffix. -/
theorem prefix_all (s : Bits (b+(q+h))) :
    succeeds (prefixPlan b q h (2^h)) s=true := by
  conv_lhs=>arg 2; rw [←parts s]
  exact prefix_wins _ _ _ (Transmission.wordIndex h (last b q h s)).isLt

theorem twelve (P : Protocol (Bits 4) 3 4) :
    (covered 12 P).card≤512 ∧ (covered 12 (prefixPlan 4 3 5 4)).card=512 := by
  constructor
  · simpa [Bits] using covered_card 12 P
  · exact exact_prefix 4 3 5 4

theorem twelve_random [Fintype I] (plans : I → Protocol (Bits 4) 3 4)
    (mass : I→ℚ) (pos : ∀i,0≤mass i) (normal : ∑i,mass i=1) :
    ∃s : Bits 12, chance plans mass s ≤ 1/8 := by
  obtain ⟨s,small⟩:=hard_file 12 plans mass pos normal
  exact ⟨s,by norm_num [Bits] at small; exact small⟩

end PhysicalPnp.IncidenceBag.Color.SAT.Menu.Channel
