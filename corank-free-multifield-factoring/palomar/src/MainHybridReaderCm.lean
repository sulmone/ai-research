module

public import MainActualFloorWorkCm

@[expose] public section

/-! The live retimed Main reader enters the exact ordinary floor at the
marked branch. Every normal frame invokes this same recursive reader. -/
noncomputable section
namespace MainHybridReaderCm

open BitTape.Private.Entry (Setting)
open BitYSource.Rank (Request)
open MainInternalChildLoop (Outcome)
open MainInternalRequestLoop (Word)
open RetimedMainCallbackCm (Plan routes)
open SmallFactorStreamedTrials (Input ret)
open RetimedMainFloorOrdinaryCm (completed)

set_option autoImplicit false
set_option maxRecDepth 26500
set_option maxHeartbeats 3500000

variable {N k : ℕ}

def withChild (r : Request N) (child : BitYSource.Kids.Branch N) : Request N :=
  {r with params := {r.params with child}}

theorem withChild_tree (r : Request N) (child : BitYSource.Kids.Branch N) (ctx : BitXCode.T) :
    BitTape.Trial.request ctx (withChild r child) = BitTape.Trial.request ctx r := by rfl

def descend (c : Plan N) (a : Setting k N) : ℕ → ℕ → (q : ℕ) → ZMod q → Input (Outcome N Word)
  | 0,_,_,_ => ret .failed
  | h+1,j,q,s =>
    if q ≤ 2^(c.level (j+1)).bits then
      if q ≤ 2^(c.level (j+1)).frame.cut then descend c a h (j+1) q s
      else if (c.cut (j+1)).next = c.schedule.terminal then (completed c a s h (j+1)).read
      else
        let child := fun p u => if p ≤ 2^c.schedule.terminal then ret .failed
          else if p ≤ 2^c.schedule.maxLabel then descend c a h (j+1) p u else ret .failed
        let r := withChild (c.later a q s h (j+1)) child
        let b := (c.cut (j+1)).limits
        BitYSource.Frame.run (a.once true r) b.raw b.alg b.cand
    else ret .failed

def branch (c : Plan N) (a : Setting k N) (inside : Bool) (h j : ℕ) (q : ℕ) (s : ZMod q) : Input (Outcome N Word) :=
  if q ≤ 2^c.schedule.terminal then if inside then ret .failed else ret (.row [])
  else if q ≤ 2^c.schedule.maxLabel then descend c a h j q s else ret .failed

def source (c : Plan N) (a : Setting k N) (p : ℕ) : Input (Outcome N Word) :=
  let r := withChild (c.first a p) (branch c a false N.size.size (routes (c.tag p)))
  let b := c.root (c.tag p)
  BitYSource.Frame.run (a.once false r) b.raw b.alg b.cand

theorem descend_step (c : Plan N) (a : Setting k N) (h j q : ℕ) (s : ZMod q) :
    descend c a (h+1) j q s =
      if q ≤ 2^(c.level (j+1)).bits then
        if q ≤ 2^(c.level (j+1)).frame.cut then descend c a h (j+1) q s
        else if (c.cut (j+1)).next = c.schedule.terminal then (completed c a s h (j+1)).read
        else
          let r := withChild (c.later a q s h (j+1)) (branch c a true h (j+1))
          let b := (c.cut (j+1)).limits
          BitYSource.Frame.run (a.once true r) b.raw b.alg b.cand
      else ret .failed := by
  rw [descend]
  rfl

end MainHybridReaderCm

#print axioms MainHybridReaderCm.descend_step
