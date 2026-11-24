import PhysicalPnp.ClauseTwoTerminalRaw

/-! A short ordinary binary witness for an independently received panel file.
Two bits program each switch. The verifier replays the parity changes without
enumerating trajectories or invoking the public search procedure. -/
namespace PhysicalPnp.ClauseTwoTerminal.Ticket

open ClauseSyndrome (Choice Signal Cell reading)
open Codec
open private frame unframe unframeFuel from PhysicalPnp.HistoryCNF
open private frame_cover from PhysicalPnp.BinarySATRaw

private theorem number_source (bs : Word) (n : ℕ) (rest : Word) (ok : getNumber bs=some (n,rest)) :
    bs=number n++rest := by
  induction bs generalizing n rest with
  | nil=>simp [getNumber] at ok
  | cons b bs ih=>
    cases b with
    | false=>obtain ⟨rfl,rfl⟩ := (by simpa [getNumber] using ok : 0=n ∧ bs=rest); rfl
    | true=>
      obtain ⟨⟨k,xs⟩,sub,eq⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simpa [number,List.replicate_succ] using congrArg (true::·) (ih k xs sub)

private theorem index_source (bs : Word) (i : Fin r) (rest : Word) (ok : readIndex r bs=some (i,rest)) :
    bs=number i.val++rest := by
  obtain ⟨⟨n,z⟩,h,last⟩ := Option.bind_eq_some_iff.mp ok
  by_cases lt : n<r
  · obtain ⟨eq,rfl⟩ := (by simpa [lt] using last : (⟨n,lt⟩ : Fin r)=i ∧ z=rest)
    subst i; exact number_source _ _ _ h
  · simp [lt] at last

private theorem arc_source (bs : Word) (a : Arc r) (rest : Word) (ok : readArc r bs=some (a,rest)) :
    bs=arc a++rest := by
  obtain ⟨⟨i,more⟩,h,remaining⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨j,tail⟩,k,eq⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  simp [arc,List.append_assoc,index_source _ _ _ h,index_source _ _ _ k]

private theorem pair_source (bs : Word) (a : Contact r) (rest : Word) (ok : readPair r bs=some (a,rest)) :
    bs=pair a++rest := by
  obtain ⟨⟨l,more⟩,h,remaining⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨u,tail⟩,k,eq⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  simp [pair,List.append_assoc,arc_source _ _ _ h,arc_source _ _ _ k]

theorem original_bytes (bs : Word) (P : Public) (ok : parse bs=some P) : bs=encode P := by
  obtain ⟨⟨r,more⟩,h,remaining⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨ends,body⟩,k,remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨⟨cs,rem⟩,z,last⟩ := Option.bind_eq_some_iff.mp remaining
  cases rem with
  | cons b zs=>simp at last
  | nil=>
    obtain rfl : (⟨r,ends.src,ends.dst,cs⟩ : Public)=P := by simpa using last
    obtain ⟨vs,words,back⟩ := frame_cover (pair (r:=r)) id (readPair r)
      (fun input y t yes=>⟨y,pair_source _ _ _ yes,rfl⟩) body cs [] body.length z
    simp only [List.map_id_fun,List.map_id] at back
    subst cs
    simp [encode,number_source _ _ _ h,arc_source _ _ _ k,words,List.append_assoc]

def bits : List Choice→Word
  | []=>[]
  | .off::xs=>false::false::bits xs
  | .left::xs=>false::true::bits xs
  | .right::xs=>true::false::bits xs

def unpack : Word→Option (List Choice)
  | []=>some []
  | false::false::xs=>(unpack xs).map (.off::·)
  | false::true::xs=>(unpack xs).map (.left::·)
  | true::false::xs=>(unpack xs).map (.right::·)
  | _=>none

theorem program (ks : List Choice) : unpack (bits ks)=some ks ∧ (bits ks).length=2*ks.length := by
  induction ks with
  | nil=>simp [bits,unpack]
  | cons k ks ih=>cases k <;> simp [bits,unpack,ih.1,ih.2,Nat.mul_add]

def check (bs cert : Word) : Bool :=
  match parse bs,unpack cert with
  | some P,some ks=>P.proper && decide (reading P.board ks=some P.target)
  | _,_=>false

private theorem room (P : Public) : 2*P.switches.length≤(encode P).length := by
  have enough (cs : List (Contact P.width)) : 2*cs.length≤(frame pair cs).length := by
    induction cs with
    | nil=>simp
    | cons a cs ih=>
      have n : 0<(pair a).length := by simp [pair,arc,number]
      simp only [frame,List.length_cons,List.length_append,Nat.mul_add,Nat.mul_one]
      omega
  simp only [encode,List.length_append]
  have := enough P.switches
  omega

private theorem size_read (cs : List (Cell r)) (ks : List Choice) (s : Signal r) (ok : reading cs ks=some s) :
    ks.length=cs.length := by
  induction cs generalizing ks s with
  | nil=>cases ks <;> simp_all [reading]
  | cons a cs ih=>
    cases ks with
    | nil=>simp [reading] at ok
    | cons k ks=>obtain ⟨t,h,_⟩:=Option.map_eq_some_iff.mp ok
                 simp [ih ks t h]

theorem short_witness (bs : Word) : verdict bs=true ↔ ∃cert : Word, cert.length≤bs.length ∧ check bs cert=true := by
  cases parsed : parse bs with
  | none=>simp [check,verdict,machine,parsed]
  | some P=>
    by_cases yes : P.proper=true
    · have run : machine bs=ClauseSyndrome.Cut.solve P.board P.target := by simp [machine,parsed,yes]
      rw [verdict,run,ClauseSyndrome.Cut.complete,ClauseSyndrome.reachable]
      constructor
      · rintro ⟨ks,ok⟩
        have len := size_read _ _ _ ok
        simp only [Public.board,List.length_map] at len
        refine ⟨bits ks,?_,by simp [check,parsed,(program ks).1,yes,ok]⟩
        rw [(program ks).2,len,original_bytes bs P parsed]
        exact room P
      · rintro ⟨cert,_,hit⟩
        cases h : unpack cert with
        | none=>simp [check,parsed,h] at hit
        | some ks=>exact ⟨ks,by simpa [check,parsed,h,yes] using hit⟩
    · simp [check,verdict,machine,parsed,yes]
      intro cert _; cases unpack cert <;> simp [yes]

theorem native_transfer (encoder : MachineReduction.Writes translate) (decider : InP verdict) : PEqualsNP :=
  native_iff.mp (MachineReduction.pullback translate encoder decider)

end PhysicalPnp.ClauseTwoTerminal.Ticket
