import Round22
namespace Round23
open Ledger

theorem standingMaximum :
    Round22.charges.max? = some (194571/100000) ∧ Round22.charges.count (194571/100000) = 38 ∧
    (Round22.charges.filter (fun p => decide (p < (194571/100000)))).max? = some Round22.privateScreens :=
  Round22.roundMaximum

theorem screeningHeadroom : (194571/100000:Q) - Round22.privateScreens =
    336534226167855543475843409668829/68994124176862568849080320000000000000 := by decide +kernel

#print axioms standingMaximum
#print axioms screeningHeadroom
end Round23
