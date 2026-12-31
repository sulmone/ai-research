module

public import MainCofinalLevelMountCm
public import MainActualFloorPacketCm

public section

/-! Install the uniform level closure and exact ordinary-floor packet
into the original settled field key. The field and probe book stay
on their reached resident record. -/
noncomputable section
namespace MainCofinalResidentMountCm

open BitTape BitXCode BitYCost
open BitTape.Private.Entry (Setting)
open ProbePlanNumbersCm (Query)
open MainRetimedCutRecurrenceCm (plan)
open MainLevelTapeNumbersCm (B config)
open MainSettledSettingCm (carry)
open MainActualResidentDispatchCm (numerals Bound)
open MainResidentFloorDispatchCm (stored floorPacket)
open MainActualLevelTapeCm (selector)

set_option autoImplicit false
set_option maxRecDepth 31000
set_option maxHeartbeats 4900000

variable {N k : ℕ}

@[expose] def resident (a : Setting k N) (numeric probes : T) : Setting k N :=
  {a with key := carry a.data numeric probes}

private def savedHeader (x : T) : T :=
  let rates := x.snd.snd.snd.snd.fst
  x.fst.mk (rates.fst.mk rates.snd.fst)

private def finish : T :=
  let old := T.arg.fst
  let incoming := T.arg.snd
  let probes := old.snd.snd.snd.mk incoming.snd
  (old.fst.mk (old.snd.fst.mk (incoming.fst.mk probes))).mk (.literal (.bit true))

private def start : T :=
  let req := T.arg.snd
  let numeric := (T.app (.literal MainCofinalLevelMountCm.program) req).fst
  let header := savedHeader req.snd
  let floor := T.app (.literal MainActualFloorPacketCm.program) (header.mk (.literal (num 1)))
  T.app (.lam finish) (T.arg.fst.mk (numeric.mk floor))

def program : T := .pair start .nil

@[expose] def fare (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) :=
  MainCofinalLevelMountCm.fare q a b positive lo+
    MainActualFloorPacketCm.fare (MainCofinalLevelMountCm.query q a b positive lo)+100

theorem mounted (q : Query) (a b : ℕ) (positive : 0<b) (lo : a≤b) (tail tag oldNumerals probes : T)
    (field : Setting k q.N) (bond : field.key = carry field.data oldNumerals probes)
    (rates : q.tail.right.left = .pair (num a) (.pair (num b) tail)) :
    let s := MainCofinalLevelMountCm.query q a b positive lo
    let c := plan q.N (B s)
    let key := resident field (numerals c tag (selector (config s))) (stored c probes)
    Call program (.pair field.key (.pair tag (ProbePlanNumbersCm.saved q)))
      (.pair key.key (.bit true)) (fare q a b positive lo) ∧
      Bound c key tag (selector (config s)) (stored c probes) := by
  intro s c key
  refine ⟨?_,rfl⟩
  apply Call.body
  let entry := T.pair field.key (.pair tag (ProbePlanNumbersCm.saved q))
  let env := T.pair entry program
  have x : Within .arg env entry 2 := .arg
  have source := x.right.right
  have rates0 := source.right.right.right.snd.fst
  change Within _ _ q.tail.right.left _ at rates0
  rw [rates] at rates0
  have binary : Within (savedHeader T.arg.snd.snd) env (config s) _ :=
    source.left.mk (rates0.left.mk rates0.right.left)
  have numerical := (MainCofinalLevelMountCm.mounted q a b positive lo tail tag rates).run Within.literal x.right
  have floor := (MainActualFloorPacketCm.computed s).run Within.literal (binary.mk (Within.literal (y:=num 1)))
  let values := T.pair (numerals c tag (selector (config s))) (floorPacket c)
  let request := T.pair field.key values
  let final := BitTape.TreeIO.frame finish request env
  have arg : Within .arg final request 2 := .arg
  have f := arg.left
  rw [bond] at f
  have result : Within finish final (.pair key.key (.bit true)) _ :=
    ((f.left.mk (f.right.left.mk (arg.right.left.mk (f.right.right.right.mk arg.right.right)))).mk Within.literal)
  exact (Within.app Within.lam (x.left.mk (numerical.left.mk floor)) result).mono (by dsimp only [fare,s]; omega)

end MainCofinalResidentMountCm

#print axioms MainCofinalResidentMountCm.mounted
