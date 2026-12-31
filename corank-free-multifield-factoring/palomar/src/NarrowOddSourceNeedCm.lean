/- SPDX-License-Identifier: Apache-2.0 -/
module

public import NarrowOddHitSelectCm
public import NarrowOddShellParityCm
public import BandShellRequestsCm
public import BitYFlagCoefficients
import all BitYFlagCoefficients
import all NarrowOddHitSelectCm

public section

/-! Build the source-local odd-shell trie from the full reached
algebraic factor report. Reduce repeated prime entries over ZMod 2
before filtering to the actual shell and counting required keys. -/
noncomputable section
namespace NarrowOddSourceNeedCm

open BitTape BitXCode BitYCost BitYFeasible BitTape.Packing
open TreeIO (width)
open BandShellRequestsCm (Request)
open BandLowerDependenciesCm (within bounds)
open BitYFlag (Factors)
open BitYPrivate (listTree)
open SparseParityRuns (flags weight)
open NarrowOddHitSelectCm (Context required)
open BitYPre (lt_apply le_apply and_apply succ_apply)
open scoped Classical

set_option autoImplicit false
set_option maxRecDepth 38500
set_option maxHeartbeats 9200000
set_option synthInstance.maxSize 174000

@[expose] noncomputable def terms (s : Request) : List (SparseParityRuns.Entry ℕ) :=
  s.archive.algebraic.factors.map (fun pe=>(pe.1,(pe.2:ZMod 2)))

@[expose] noncomputable def room (s : Request) :=
  width (BandShellRequestsCm.input s)+(BitFlagScan.walk BitFlagScan.pair s.archive.algebraic.factors).bits+1

private theorem factorInput : Factors BandShellRequestsCm.input room (fun s=>s.archive.algebraic.factors) := by
  refine ⟨fun s=>?_,_,(Fast.input (e:=BandShellRequestsCm.input) (w:=room)).right.right.right,
    fun s=>BitYPrivate.factors_repr s.archive.algebraic.factors⟩
  unfold room
  omega

private theorem packed : Fast BandShellRequestsCm.input room (fun s=>BitYFlag.pack id (terms s)) := by
  have n := BitYFlag.factors factorInput
  simpa only [BitYFlag.pack,terms,List.map_map,Function.comp_def,id_eq] using
    (BitYFlag.Block.map factorInput.seq (fun (_ : Request) pe=>BitYFlag.entry pe.1
      (pe.2:ZMod 2)) (BitYFlag.item n.1 (BitYFlag.castBit n.2))).fast

@[expose] noncomputable def shell (s : Request) := (flags id (terms s)).filter (within s.lower s.upper)

@[expose] noncomputable def need (lo hi : ℕ) : List ℕ → Context
  | []=>⟨.nil,0⟩
  | p::ps=>
    let rest := need lo hi ps
    if within lo hi p=true then ⟨BitYTrie.write rest.need p (.bit true),rest.count+1⟩ else rest

private noncomputable def addNeed : T :=
  let rest := T.arg.fst
  let p := T.arg.snd
  let index := rest.fst.mk (p.mk (.literal (.bit true)))
  (T.app (.lam BitYTrie.writeBody) index).mk (T.app succCode rest.snd)

private noncomputable def dictBody : T :=
  let primes := T.arg.fst
  let cuts := T.arg.snd
  let p := primes.fst
  let tail := T.app .self (primes.snd.mk cuts)
  let test := T.app (T.app YPrograms.code.Bool.and (T.app (T.app ltCode cuts.fst) p))
    (T.app (T.app leCode p) cuts.snd)
  .branch primes (.literal (Context.tree ⟨.nil,0⟩)) (.branch test tail (.app (.lam addNeed) (tail.mk p)))

@[expose] noncomputable def fee (lo hi : ℕ) : List ℕ→ℕ
  | []=>10
  | p::ps=>fee lo hi ps+150*(lo.size+hi.size+p.size+(need lo hi ps).count.size+2)+250

private theorem dict (lo hi : ℕ) (ps : List ℕ) (cap : T) :
    Within dictBody (TreeIO.frame dictBody (.pair (listTree num ps) (bounds lo hi)) cap)
      (need lo hi ps).tree (fee lo hi ps) := by
  induction ps with
  | nil=>
    let env := TreeIO.frame dictBody (.pair .nil (bounds lo hi)) cap
    have input : Within .arg env (.pair .nil (bounds lo hi)) 2 := Within.arg
    have leaf : Within dictBody env (Context.tree ⟨.nil,0⟩) 5 :=
      input.left.no (Within.literal (y:=Context.tree ⟨.nil,0⟩))
    exact leaf.mono (show 5 ≤ 10 from by decide)
  | cons p rest ih=>
    let env := TreeIO.frame dictBody (.pair (listTree num (p::rest)) (bounds lo hi)) cap
    have x : Within .arg env (.pair (listTree num (p::rest)) (bounds lo hi)) 2 := .arg
    have a := x.left
    have m := x.right
    have prime := a.left
    have b := Within.app Within.self (a.right.mk m) ih
    have compared := and_apply (lt_apply m.left prime) (le_apply prime m.right)
    change Within _ env (.bit (within lo hi p)) _ at compared
    cases ok : within lo hi p with
    | false=>
      rw [ok] at compared
      have no : ¬within lo hi p=true := by rw [ok]; decide
      rw [need,ite_eq_right no]
      have step : Within dictBody env (need lo hi rest).tree _ := a.yes (compared.no b)
      exact step.mono (by
        change _ ≤ fee lo hi rest+150*(lo.size+hi.size+p.size+(need lo hi rest).count.size+2)+250
        have h₁ := min_le_left lo.size p.size
        have h₂ := min_le_right p.size hi.size
        omega)
    | true=>
      rw [ok] at compared
      let out := need lo hi rest
      let e := TreeIO.frame addNeed (.pair out.tree (num p)) env
      have u : Within .arg e (.pair out.tree (num p)) 2 := .arg
      have old : Within T.arg.fst.fst e out.need 4 := u.left.left
      have key : Within T.arg.snd e (num p) 3 := u.right
      have next := succ_apply u.left.right
      have written : Within (.app (.lam BitYTrie.writeBody) (T.arg.fst.fst.mk
          (T.arg.snd.mk (.literal (.bit true))))) e (BitYTrie.write out.need p (.bit true)) (41*p.size+28) := by
        obtain ⟨_,_,args⟩ := old.mk (key.mk (Within.literal (y:=T.bit true)))
        exact ⟨_,by omega,BitYTrie.write_app args⟩
      have update : Within addNeed e
          (Context.tree ⟨BitYTrie.write out.need p (.bit true),out.count+1⟩) _ := written.mk next
      have step : Within dictBody env
          (Context.tree ⟨BitYTrie.write out.need p (.bit true),out.count+1⟩) _ :=
        a.yes (compared.yes (Within.app Within.lam (b.mk prime) update))
      rw [need,ite_eq_left ok]
      exact step.mono (by
        change _ ≤ fee lo hi rest+150*(lo.size+hi.size+p.size+out.count.size+2)+250
        have h₁ := min_le_left lo.size p.size
        have h₂ := min_le_right p.size hi.size
        omega)

private noncomputable def body : T :=
  let reduced := T.app (.lam BitYFlag.reduceBody) (BitYSeed.body packed)
  (T.app (.lam dictBody) (reduced.mk T.arg.fst)).mk (.literal (.bit false))

noncomputable def program : T := .pair body .nil

@[expose] noncomputable def initial (s : Request) := need s.lower s.upper (flags id (terms s))

noncomputable def visits (s : Request) (W : ℕ) :=
  (room s+2)^BitYSeed.exp packed+BitYFlag.reduceCost (terms s).length W+
    fee s.lower s.upper (flags id (terms s))+30

private theorem data (xs : List ℕ) : BitYSparseMount.data id xs=listTree num xs := by
  induction xs with
  | nil=>rfl
  | cons q qs ih=>
    change T.pair (num q) (BitYSparseMount.data id qs)=T.pair (num q) (listTree num qs)
    rw [ih]

theorem counted (s : Request) (W : ℕ) (fits : ∀ e∈terms s,e.1.size ≤ W) :
    Call program (BandShellRequestsCm.input s) (.pair (initial s).tree (.bit false)) (visits s W) := by
  apply Call.body
  let e := TreeIO.frame body (BandShellRequestsCm.input s) .nil
  have x : Within .arg e (BandShellRequestsCm.input s) 2 := .arg
  have flagsPacked := BitYSeed.priced packed s (.pair body .nil)
  have combine := BitYFlag.reduce_run (code:=id) Function.injective_id (terms s) fits e
  rw [data] at combine
  have even := Within.app Within.lam flagsPacked combine
  have loaded := Within.app Within.lam (even.mk x.left)
    (dict s.lower s.upper (flags id (terms s)) e)
  exact (loaded.mk Within.literal).mono (by unfold visits; omega)

theorem read_need (lo hi p : ℕ) (ps : List ℕ) :
    required (need lo hi ps) p ↔ p∈ps ∧ within lo hi p=true := by
  induction ps with
  | nil=>simp [need,required]
  | cons a rest ih=>
    cases ok : within lo hi a
    · have no : ¬within lo hi a=true := by simp [ok]
      rw [need,ite_eq_right no,ih]
      simp only [List.mem_cons]
      constructor
      · exact fun ⟨h,b⟩=>⟨Or.inr h,b⟩
      · rintro ⟨rfl|later,allowed⟩
        · rw [ok] at allowed
          cases allowed
        · exact ⟨later,allowed⟩
    · rw [need,ite_eq_left ok]
      change BitYTrie.read (BitYTrie.write (need lo hi rest).need a (.bit true)) p≠.nil ↔_
      rw [BitYTrie.read_write]
      by_cases same : p=a
      · subst p
        simp [ok,T.bit]
      · simpa only [required,same,ite_false,List.mem_cons,false_or] using ih

theorem count_need (lo hi : ℕ) (ps : List ℕ) :
    (need lo hi ps).count=(ps.filter (within lo hi)).length := by
  induction ps with
  | nil=>rfl
  | cons p rest ih=>
    cases h : within lo hi p <;> simp [need,h,ih]

private theorem exponent (fs : SmallPart.Factors) (p : ℕ) :
    weight id p (fs.map (fun pe=>(pe.1,(pe.2:ZMod 2))))=
      (MainInternalRecognizedSearch.ledgerExponent p fs:ZMod 2) := by
  induction fs with
  | nil=>rfl
  | cons e rest ih=>
    rcases e with ⟨q,n⟩
    change (if q=p then (n:ZMod 2) else 0)+weight id p (rest.map _) =
      (((if q=p then n else 0)+MainInternalRecognizedSearch.ledgerExponent p rest:ℕ):ZMod 2)
    rw [ih,Nat.cast_add]
    by_cases same : q=p <;> simp [same]

theorem keys (s : Request) (bounded : ∀ pe∈s.archive.algebraic.factors,pe.1 ≤ s.upper) (p : ℕ) :
    required (initial s) p↔p∈NarrowOddShellParityCm.odd s.lower s.archive := by
  rw [initial,read_need,SparseParityRuns.mem_flags id Function.injective_id]
  change weight id p (s.archive.algebraic.factors.map _)≠0 ∧ within s.lower s.upper p=true ↔ _
  rw [exponent,NarrowOddShellParityCm.mem_iff]
  constructor
  · rintro ⟨nonzero,inShell⟩
    obtain ⟨lo,_⟩ := Bool.and_eq_true_iff.mp inShell
    exact ⟨of_decide_eq_true lo,(BitYSparseCode.bits_cases _).resolve_left nonzero⟩
  · rintro ⟨above,one⟩
    have live := (NarrowOddShellParityCm.mem_iff _ _ _).mpr ⟨above,one⟩
    obtain ⟨e,seen⟩ := NarrowOddShellParityCm.tag_origin live
    exact ⟨by rw [one]; decide,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true above,decide_eq_true (bounded (p,e) seen)⟩⟩

theorem measured (s : Request) (bounded : ∀ pe∈s.archive.algebraic.factors,pe.1 ≤ s.upper) :
    (initial s).count=(NarrowOddShellParityCm.odd s.lower s.archive).card := by
  have equal : (shell s).toFinset=NarrowOddShellParityCm.odd s.lower s.archive := by
    ext p
    rw [List.mem_toFinset,←keys s bounded p]
    simp only [shell,initial,read_need,List.mem_filter]
  have distinct : (shell s).Nodup :=
    (SparseParityRuns.flags_nodup id (terms s)).filter _
  have size := congrArg Finset.card equal
  rw [List.toFinset_card_of_nodup distinct] at size
  exact (count_need s.lower s.upper (flags id (terms s))).trans size

end NarrowOddSourceNeedCm

#print axioms NarrowOddSourceNeedCm.counted
#print axioms NarrowOddSourceNeedCm.read_need
#print axioms NarrowOddSourceNeedCm.count_need

#print axioms NarrowOddSourceNeedCm.keys
#print axioms NarrowOddSourceNeedCm.measured
