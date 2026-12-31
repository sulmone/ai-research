module

public import ModularAnchorCm

public section

/-! Screen the rational side first. The algebraic program only runs if
the first report certifies its full cofactor. -/
noncomputable section
namespace BandPointCm

open BitTape BitXCode BitYCost
open TreeIO (state)

private def openCall : T := .pair (.mk T.arg.fst (.literal (.bit true))) .nil

private def firstBody : T :=
  let reply := T.arg.fst
  let next := T.arg.snd.snd
  .branch reply.fst (.mk reply (.literal (.bit false)))
    (.mk (.mk next reply) (.literal (.bit true)))

private def firstCommit : T := .pair firstBody .nil

private def lastCommit : T := .pair
  (.mk (.mk T.arg.snd.snd T.arg.fst) (.literal (.bit false))) .nil

def first := Suspend.step openCall firstCommit BandParentCm.block

def second (algebraic : Draw.Block Pair.Port) := Suspend.step openCall lastCommit algebraic

def block (algebraic : Draw.Block Pair.Port) := first.seq ((second algebraic).again .second)

private theorem open_run (job carry : T) :
    Call openCall (.pair job carry) (.pair job (.bit true)) 5 :=
  Call.body (Within.mk Within.arg.left Within.literal)

private theorem first_run (job next payload : T) (accepted : Bool) :
    Call firstCommit (.pair (.pair (.bit accepted) payload) (.pair job next))
      (.pair (if accepted then .pair next (.pair (.bit accepted) payload) else .pair (.bit accepted) payload)
        (.bit accepted)) 20 := by
  apply Call.body
  have root : Within .arg (TreeIO.frame firstBody (.pair (.pair (.bit accepted) payload) (.pair job next)) .nil)
      (.pair (.pair (.bit accepted) payload) (.pair job next)) 2 := Within.arg
  cases accepted
  · exact (root.left.left.no (root.left.mk Within.literal)).mono (by decide)
  · exact (root.left.left.yes ((root.right.right.mk root.left).mk Within.literal)).mono (by decide)

private theorem last_run (next firstResult secondResult : T) :
    Call lastCommit (.pair secondResult (.pair next firstResult))
      (.pair (.pair firstResult secondResult) (.bit false)) 11 :=
  Call.body (((Within.arg.right.right.mk Within.arg.left).mk Within.literal).mono (by decide))

def firstPrice (job next payload : T) (accepted : Bool) (work : ℕ) :=
  let reply := T.pair (.bit accepted) payload
  Suspend.roundFee openCall firstCommit (.pair job next) job reply
    (if accepted then .pair next reply else reply) true accepted 5 20 work

def secondPrice (next firstResult secondResult : T) (work : ℕ) :=
  Suspend.roundFee openCall lastCommit (.pair next firstResult) next secondResult
    (.pair firstResult secondResult) true false 5 11 work

theorem rational_rejects (algebraic : Draw.Block Pair.Port) {job next factors : T}
    {coins : List Bool} {work : ℕ}
    (run : BandParentCm.block.Exec (state job true) (state (.pair (.bit false) factors) false) coins work) :
    (block algebraic).Exec (state (.pair job next) true) (state (.pair (.bit false) factors) false)
      coins (firstPrice job next factors false work + 1 + 1) := by
  have rat := Suspend.go (open_run job next) run (first_run job next factors false)
  simpa only [block, first, second, List.append_nil, firstPrice] using
    rat.seq (Suspend.bypass (P := second algebraic) (y := .pair (.bit false) factors))

theorem both_reached (algebraic : Draw.Block Pair.Port) {job next factors output : T}
    {firstCoins secondCoins : List Bool} {firstWork secondWork : ℕ}
    (rat : BandParentCm.block.Exec (state job true) (state (.pair (.bit true) factors) false)
      firstCoins firstWork)
    (alg : algebraic.Exec (state next true) (state output false) secondCoins secondWork) :
    (block algebraic).Exec (state (.pair job next) true)
      (state (.pair (.pair (.bit true) factors) output) false) (firstCoins ++ secondCoins)
      (firstPrice job next factors true firstWork + 1 +
        (secondPrice next (.pair (.bit true) factors) output secondWork + 2 + 1)) := by
  have first := Suspend.go (open_run job next) rat (first_run job next factors true)
  have second := Suspend.go (open_run next (.pair (.bit true) factors)) alg
    (last_run next (.pair (.bit true) factors) output)
  exact first.seq (Suspend.once second)

def source := block BandScreenCm.block

def anchor := block ModularAnchorCm.block

end BandPointCm

#print axioms BandPointCm.rational_rejects
#print axioms BandPointCm.both_reached
