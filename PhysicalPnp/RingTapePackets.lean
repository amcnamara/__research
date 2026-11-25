import PhysicalPnp.SharingCircle
import PhysicalPnp.HistoryWriterRecordCode

/-! An itinerary lists just the three station numbers of every sharing-circle
row. Each number has its canonical little-endian digits and one list frame.
There are no other input markers. The output uses the original CNF serializer. -/
namespace PhysicalPnp.RingTapePackets
open Std.Sat
open SharingCircle (Triple Order)
open HistoryWriter.RecordCode (tokens)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF
open private digits from PhysicalPnp.HistoryWriterRecordCode

def field (i : ℕ) : Word := BinarySATRaw.digitsCode i.bits
def packet (i e p : ℕ) : Word := field i ++ field e ++ field p

def itinerary (e p : Order n) : Word :=
  (List.finRange n).flatMap (fun i=>packet i.val (e i).val (p i).val)

/-- Two low binary digits for a genuine higher digit, but canonical natural
digits of the lane itself for station zero. The bits are already framed. -/
def lanePrefix (lane : Fin 4) (high : Bool) : Word :=
  tokens (if high then (![ [false,false], [true,false], [false,true], [true,true] ] : Fin 4→Word) lane
    else lane.val.bits)

def nonempty (s : Word) := s.head? == some true

private theorem field_tag (i : ℕ) : nonempty (field i)=decide (i≠0) := by
  induction i using Nat.binaryRec' with
  | z => simp [nonempty,field,BinarySATRaw.digitsCode,frame]
  | f b k hk _ =>
    have nz : Nat.bit b k≠0 := by
      by_cases z:k=0
      · subst k; obtain rfl:=hk rfl; decide
      · exact Nat.bit_ne_zero _ z
    simp only [field,Nat.bits_append_bit k b hk,nz,ne_eq,not_false_eq_true,decide_true]
    rfl

theorem field_lane (i : ℕ) (c : Fin 4) :
    field (c.val+4*i)=lanePrefix c (nonempty (field i))++field i := by
  rw [field_tag]
  by_cases h:i=0
  · subst i
    simp [field,lanePrefix,digits,tokens]
  · have pair (a b : Bool) : (Nat.bit a (Nat.bit b i)).bits=a::b::i.bits := by
      have ne : Nat.bit b i≠0:=Nat.bit_ne_zero b (fun z=>(h z).elim)
      rw [Nat.bits_append_bit _ _ (fun z=>(ne z).elim),Nat.bits_append_bit _ _ (fun z=>(h z).elim)]
    fin_cases c <;> simp only [field,lanePrefix,h,ne_eq,not_false_eq_true,decide_true,ite_true]
    all_goals first
      | rw [show 0+4*i=Nat.bit false (Nat.bit false i) by simp [Nat.bit];omega,pair];rfl
      | rw [show 1+4*i=Nat.bit true (Nat.bit false i) by simp [Nat.bit];omega,pair];rfl
      | rw [show 2+4*i=Nat.bit false (Nat.bit true i) by simp [Nat.bit];omega,pair];rfl
      | rw [show 3+4*i=Nat.bit true (Nat.bit true i) by simp [Nat.bit];omega,pair];rfl

abbrev Port := Fin 3 × Fin 4

def template : CNF Port :=
  (Triple.mk (0,0) (1,0) (2,1)).rows ++
  (Triple.mk (0,0) (0,2) (0,3)).rows ++ (Triple.mk (0,1) (0,2) (0,3)).rows

def clause (addr : A→Word) (c : CNF.Clause A) : Word :=
  c.flatMap (fun l=>[true,l.2]++addr l.1)++[false]

def render (addr : A→Word) (F : CNF A) : Word := F.flatMap (fun c=>true::clause addr c)

def pick (a b c : A) (role : Fin 3) := (![a,b,c] : Fin 3→A) role

/-- The argument of each role is an entire framed station field. -/
def body (a b c : Word) : Word := render (fun p:Port=>
  let high := pick a b c p.1
  lanePrefix p.2 (nonempty high) ++ high) template

private theorem render_relabel (g : A→B) (addr : B→Word) (F : CNF A) :
    render addr (F.relabel g)=render (addr ∘ g) F := by
  simp [render,clause,CNF.relabel,CNF.Clause.relabel,List.flatMap_map,Function.comp_def]

private theorem clause_written (c : CNF.Clause ℕ) : clause field c=frame emitLiteral c := by
  induction c with
  | nil=>rfl
  | cons l ls ih=>
    change true::l.2::((field l.1++_)++[false])=true::l.2::(field l.1++_)
    rw [List.append_assoc,←ih]
    rfl

private theorem written (F : CNF ℕ) : render field F++[false]=emitFormula F := by
  induction F with
  | nil=>rfl
  | cons c F ih=>
    change (true::(clause field c++render field F))++[false]=true::(frame emitLiteral c++emitFormula F)
    simp only [List.cons_append,List.append_assoc,clause_written,ih]

private def named (e p : Order n) (i : Fin n) (v : Port) : SharingCircle.Site n :=
  (pick i (e i) (p i) v.1,v.2)

private theorem station (e p : Order n) (i : Fin n) :
    render (fun s:SharingCircle.Site n =>field (finProdFinEquiv s).val) (SharingCircle.block e p i)=
      body (field i.val) (field (e i).val) (field (p i).val) := by
  rw [show SharingCircle.block e p i=template.relabel (named e p i) from rfl,render_relabel]
  unfold body
  apply congrArg (fun f=>render f template)
  funext v
  rcases v with ⟨r,c⟩
  fin_cases r <;> exact field_lane _ c

theorem rendering (e p : Order n) :
    (List.finRange n).flatMap (fun i=>body (field i.val) (field (e i).val) (field (p i).val))++[false]=
      SharingCircle.word e p := by
  rw [SharingCircle.word,HistoryCNF.serialize,←written,render_relabel,SharingCircle.coded,render_relabel]
  unfold SharingCircle.formula
  have concat (ids : List (Fin n)) : render (fun s:SharingCircle.Site n=>field (finProdFinEquiv s).val)
      (ids.flatMap (SharingCircle.block e p))=ids.flatMap (fun i=>body (field i.val) (field (e i).val) (field (p i).val)) := by
    induction ids with
    | nil=>rfl
    | cons i ids ih=>
      rw [List.flatMap_cons,List.flatMap_cons,←station,←ih]
      exact List.flatMap_append ..
  rw [←concat]
  rfl

/-- Consume through the first field terminator or until the physical input
ends. A dangling digit tag is copied only if it belongs to a selected field. -/
def cut : Word→Word×Word
  | []=>([],[])
  | false::s=>([false],s)
  | [true]=>([true],[])
  | true::b::s=>let h:=cut s;(true::b::h.1,h.2)

theorem cut_split (x : Word) : (cut x).1++(cut x).2=x := by
  match x with
  | [] | false::_ | [true]=>rfl
  | true::b::s=>exact congrArg (fun l=>true::b::l) (cut_split s)

theorem cut_used (x : Word) (h:x≠[]) : (cut x).1≠[] := by
  rcases x with _|⟨b,s⟩;exact (h rfl).elim
  cases b <;> cases s <;> simp [cut]

theorem cut_digits (ds rest : Word) :
    cut (BinarySATRaw.digitsCode ds++rest)=(BinarySATRaw.digitsCode ds,rest) := by
  induction ds with
  | nil=>rfl
  | cons b ds ih=>
    change (true::b::(cut (BinarySATRaw.digitsCode ds++rest)).1,(cut (BinarySATRaw.digitsCode ds++rest)).2)=_
    rw [ih]
    rfl

structure Parts where
  first : Word
  second : Word
  third : Word
  rest : Word

def parts (x : Word) : Parts :=
  let a:=cut x
  let b:=cut a.2
  let c:=cut b.2
  ⟨a.1,b.1,c.1,c.2⟩

theorem parts_split (x : Word) : let s:=parts x; s.first++s.second++s.third++s.rest=x := by
  simp only [parts,List.append_assoc,cut_split]

theorem parts_short (x : Word) (h:x≠[]) : (parts x).rest.length<x.length := by
  have eq := congrArg List.length (parts_split x)
  have pos := List.length_pos_iff.mpr (cut_used x h)
  change 0<(parts x).first.length at pos
  simp only [List.length_append] at eq
  omega

theorem parts_packet (i e p : ℕ) (s : Word) :
    parts (packet i e p ++s)=⟨field i,field e,field p,s⟩ := by
  simp only [parts,packet,List.append_assoc,field,cut_digits]

def expandFuel : ℕ→Word→Word
  | 0,_=>[false]
  | _+1,[]=>[false]
  | k+1,b::bs=>let s:=parts (b::bs);body s.first s.second s.third++expandFuel k s.rest

def expand (x : Word) := expandFuel x.length x

private theorem field_ne (i : ℕ) : field i≠[] := by simp [field,digits]

theorem expand_packets (rows : List (ℕ×ℕ×ℕ)) (fuel : ℕ) (enough : rows.length≤fuel) :
    expandFuel fuel (rows.flatMap fun r=>packet r.1 r.2.1 r.2.2)=
      rows.flatMap (fun r=>body (field r.1) (field r.2.1) (field r.2.2))++[false] := by
  induction rows generalizing fuel with
  | nil=>cases fuel <;> rfl
  | cons r rs ih=>
    cases fuel with
    | zero=>simp at enough
    | succ k=>
      simp only [List.flatMap_cons]
      have nonempty_ : packet r.1 r.2.1 r.2.2++(rs.flatMap fun s=>packet s.1 s.2.1 s.2.2)≠[] := by
        simp [packet,field_ne]
      rw [show ∀k (x:Word),x≠[] → expandFuel (k+1) x=
          body (parts x).first (parts x).second (parts x).third++expandFuel k (parts x).rest from
        fun k x h=>by cases x with | nil=>exact (h rfl).elim | cons=>rfl]
      · rw [parts_packet,ih k (by simpa using enough),List.append_assoc]
      · exact nonempty_

theorem expand_itinerary (e p : Order n) : expand (itinerary e p)=SharingCircle.word e p := by
  let rows := (List.finRange n).map (fun i=>(i.val,(e i).val,(p i).val))
  have length_ok (rs : List (ℕ×ℕ×ℕ)) : rs.length≤(rs.flatMap fun s=>packet s.1 s.2.1 s.2.2).length := by
    induction rs with
    | nil=>simp
    | cons s rs ih=>
      have h := List.length_pos_iff.mpr (field_ne s.1)
      simp only [List.length_cons,List.flatMap_cons,List.length_append,packet] at *
      omega
  have ex := expand_packets rows _ (length_ok rows)
  simpa only [rows,List.flatMap_map,Function.comp_def,expand,itinerary,rendering] using ex

end PhysicalPnp.RingTapePackets
