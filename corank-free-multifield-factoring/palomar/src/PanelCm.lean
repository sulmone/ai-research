module

public import EngineCm
public import BitTapePanelPlay
public import BitTapePanelSample
import all BitTapePanelPlay
import all BitTapePanelSample

@[expose] public section

/-! Budget-dependent portions of Brown's OneNorm panel, adapted from
the MIT-licensed BitTapePanel, Trial, Play and Sample sources. -/
noncomputable section
namespace BitTape.PanelCm

open BitTape.Compact (Stack bin setup source output)
open BitTape.Panel (load active clockLink coinLink unitLink reject reject_exec Shot Runs add
  run_seq covers ready guess guessBlock guess_exec digits token indexOf token_length
  inspectLink start tested win answer isPrime tidy leaf tested_exec leafPrice leaf_exec tidy_exec found)
open BitXHeap (encode Safe)
open NativeLiteralPrimeTest (test)
open BitZFair (readPrefix)
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

variable {f : ℕ → ℕ → ℕ}

def flip := coinLink.drawSub Engine.once.block
def prepare (P : EngineCm f) := (clockLink.subcall P.clock.block).draw.seq flip
def width (_P : EngineCm f) (N k : ℕ) := (f k N).size
def prepCost (P : EngineCm f) (N k : ℕ) := (N.size+k+2)^P.clock.degree+1+(4*(f k N).size+2)

theorem prep (P : EngineCm f) (N k : ℕ) (pos : 0<N) (w : List Bool) (size : w.length=width P N k) :
    (prepare P).Exec (Panel.load N k) (active N (P.clock.index k N) (f k N) (Thin.wins w)) w (prepCost P N k) := by
  have a := clockLink.subrun (P.clock.run N k pos) (m:=Panel.load N k)
    (s:=source N (P.clock.index k N) (f k N))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  have v := Engine.once.exec (bin (f k N)) w (by rw [Compact.bin_len]; change w.length = 1 * (f k N).size; simpa only [one_mul, width] using size)
  rw [Compact.bin_len] at v
  have b := coinLink.drawRun v (m:=source N (P.clock.index k N) (f k N))
    (s:=active N (P.clock.index k N) (f k N) (Thin.wins w))
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by intro i h; cases i <;> first | rfl | cases h)
  exact a.draw.seq b

def runBlock (P : EngineCm f) :=
  Draw.Block.choose Panel.ready ((Block.clear .clock).draw.seq (P.block)) reject.draw

def run (P : EngineCm f) (N k : ℕ) (go : Bool) (w : Stream) : Shot :=
  if go then ⟨P.coins N k w,P.out N k w,3+1+P.scale N k * 2^width P N k+2⟩
  else ⟨[],none,(P.clock.index k N).size+(f k N).size+7+2⟩

theorem run_exec (P : EngineCm f) (N k : ℕ) (pos : 0<N) (go : Bool) (w : Stream) :
    Panel.Runs (runBlock P) N (active N (P.clock.index k N) (f k N) go) w (run P N k go w) := by
  cases go
  · exact ⟨Draw.Block.choose_no rfl (reject_exec N _ _).draw,True.intro,by intro d e; cases e⟩
  · have c := Block.clear_exec (m:=active N (P.clock.index k N) (f k N) true)
      (s:=source N (P.clock.index k N) (f k N)) (a:=[.mark]) .clock rfl rfl
      (by intro i h; cases i <;> first | rfl | cases (h rfl))
    exact ⟨Draw.Block.choose_yes rfl (c.draw.seq (P.exec N k pos w)),P.reads N k pos w,
      P.safe N k pos w⟩

def trial (P : EngineCm f) := (prepare P).seq (runBlock P)
def attempt (P : EngineCm f) (N k : ℕ) (w : Stream) : Shot :=
  let x := readPrefix (width P N k) w
  add x (prepCost P N k) (run P N k (Thin.wins x) (Fair.drop x.length w))

theorem trial_exec (P : EngineCm f) (N k : ℕ) (pos : 0<N) (w : Stream) :
    Panel.Runs (trial P) N (Panel.load N k) w (attempt P N k w) :=
  run_seq (prep P N k pos (readPrefix (width P N k) w) (by simp [readPrefix])) (covers w (width P N k)) (run_exec P N k pos _ _)

def pick (P : EngineCm f) :=
  Draw.Block.choose Panel.ready (trial P) guessBlock
def chosen (P : EngineCm f) (N k : ℕ) (w : Stream) :=
  if k=0 then guess N w else attempt P N k w

theorem pick_exec (P : EngineCm f) (N k : ℕ) (pos : 0<N) (w : Stream) :
    let s := chosen P N k w
    Panel.Runs (pick P) N (Panel.load N k) w {s with cost:=s.cost+2} := by
  by_cases e : k=0
  · subst k
    have a := guess_exec N w
    exact ⟨Draw.Block.choose_no rfl a.exec,a.reads,a.safe⟩
  · simp only [chosen,ite_eq_right e]
    have a := trial_exec P N k pos w
    have test : Panel.ready (peek (Panel.load N k))=true := by
      change (bin k).head?.isSome=true
      have v : 0<(bin k).length := by rw [Compact.bin_len];exact Nat.lt_size.mpr (by rw [pow_zero]; omega)
      cases h : bin k
      · rw [h] at v; contradiction
      · rfl
    exact ⟨Draw.Block.choose_yes test a.exec,a.reads,a.safe⟩

def options (P : EngineCm f) :=
  ((unitLink .clock).drawSub (SampleWord.block true true)).seq (pick P)

def play (P : EngineCm f) (N : ℕ) (w : Stream) :=
  let s := chosen P N (indexOf N w) (Fair.drop (Panel.digits N) w)
  add (token N w) (2*Panel.digits N+3) {s with cost:=s.cost+2}

theorem options_exec (P : EngineCm f) (N : ℕ) (pos : 0<N) (w : Stream) :
    Panel.Runs (options P) N (Panel.load N N.size) w (play P N w) := by
  have h := SampleWord.index (encode (Panel.digits N) N.size) (token N w) (by rw [BitXHeap.encode_length,token_length])
  rw [BitXHeap.encode_length] at h
  have a := (unitLink .clock).drawRun h (m:=Panel.load N N.size) (s:=Panel.load N (indexOf N w))
    (by intro i; rfl) (by intro i; rfl) (by intro i e; cases i <;> first | rfl | cases e)
  unfold play
  apply run_seq a (covers w _)
  rw [token_length]
  exact pick_exec P N _ pos _

def sample (P : EngineCm f) :=
  (inspectLink.subcall Inspect.block).draw.seq
    (Draw.Block.choose isPrime leaf.draw ((options P).seq tidy))

def reply (P : EngineCm f) (N : ℕ) (w : Stream) :=
  if test N then some none else found (play P N w).out
def read (P : EngineCm f) (N : ℕ) (w : Stream) :=
  if test N then [] else (play P N w).coins
def price (P : EngineCm f) (N : ℕ) (w : Stream) :=
  Inspect.price N+1+((if test N then leafPrice N else (play P N w).cost+1+(N.size+5))+2)

theorem sample_exec (P : EngineCm f) (N : ℕ) (pos : 0<N) (w : Stream) :
    (sample P).Exec (start N) (answer N (reply P N w)) (read P N w) (price P N w) ∧
    Draw.Covers w 0 (read P N w) := by
  have a := tested_exec N
  cases e : test N <;> rw [e] at a <;>
    simp only [reply,price,read,e,Bool.false_eq_true,ite_false,ite_true]
  · have b := options_exec P N pos w
    have c := b.exec.seq (tidy_exec N _)
    rw [List.append_nil] at c
    refine ⟨?_,b.reads⟩
    exact a.draw.seq (Draw.Block.choose_no (cond:=isPrime) (P:=leaf.draw) rfl c)
  · exact ⟨a.draw.seq (Draw.Block.choose_yes (cond:=isPrime) (D:=(options P).seq tidy)
      rfl (leaf_exec N).draw),True.intro⟩

theorem reply_safe {P : EngineCm f} {N : ℕ} {w : Stream} {d : Option ℕ}
    (pos : 0<N) (h : reply P N w=some d) :
    match d with
    | none => test N=true
    | some u => Safe N u := by
  unfold reply at h
  split at h
  next e => cases h; exact e
  next =>
    unfold found at h
    cases e : (play P N w).out <;> rw [e] at h <;> cases h
    exact (options_exec P N pos w).safe _ e

end BitTape.PanelCm

#print axioms BitTape.PanelCm.sample_exec
