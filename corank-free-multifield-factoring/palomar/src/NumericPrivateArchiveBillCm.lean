/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PrivateArchiveCapMountCm
public import Batteries.Tactic.OpenPrivate
import all PrivateArchiveCapMountCm
public import PrivateQuotaPortsCm
import all PrivateQuotaPortsCm

public section

/-! Expose the four actual costs in the capped private archive:
quota output, whole-stream rewind, tally expansion, and prefix transfer. -/
noncomputable section
namespace NumericPrivateArchiveBillCm

open BitTape BitXCode
open PrivateArrayQuotaMountCm (Query output target)
open PrivateArchiveCapCm (Record stream)
open PrivateArchiveCapMountCm (Base bank live numerical ledger)
open private quotaLink rotateLink tallyLink limitLink from PrivateArchiveCapMountCm
open private link off quotaPort rotatePort limitPort from PrivateArchiveCapMountCm
open private arm packed fast decode extract from PrivateQuotaPortsCm
open scoped Classical

set_option maxRecDepth 30000
set_option maxHeartbeats 5900000

def quotaPrice (q : Query) : ℕ :=
  let data := PrivateQuotaPortsCm.quotas q
  let fee := (PrivateQuotaPortsCm.room q + 2)^BitYSeed.exp fast + 2
  (1+1+TreeIO.bill packed (output q) data false fee)+1+
    Pair.cost (TreeIO.token data) 0
      (BitZGate.fuel extract (TreeIO.token data) 0 (40*TreeIO.width data+15))
      (target q) (PrivateQuotaPortsCm.retained q)

theorem quota_pays (q : Query) : PrivateQuotaPortsCm.block.Exec (TreeIO.state (output q) false)
    (Pair.setup (TreeIO.tape (PrivateQuotaPortsCm.quotas q)) [] (Compact.bin (target q))
      (Compact.bin (PrivateQuotaPortsCm.retained q))) (quotaPrice q) := by
  have ready := Order.Control.exec arm (TreeIO.state (output q) false) (TreeIO.state (output q) true)
    (by intro i; cases i <;> rfl)
  have p : BitYCost.Call packed (output q) (.pair (PrivateQuotaPortsCm.quotas q) (.bit false))
      ((PrivateQuotaPortsCm.room q + 2)^BitYSeed.exp fast + 2) :=
    BitYCost.Call.body ((BitYSeed.priced fast q _).mk BitYCost.Within.literal)
  simpa only [PrivateQuotaPortsCm.block,quotaPrice] using (ready.seq (TreeIO.one p)).seq (decode q)

def price (q : Query) (rs : List Record) : ℕ :=
  ((quotaPrice q + 1 + ((stream rs).length+1)) + 1 + Expand.price (target q).size (target q)) + 1 +
    ((stream (rs.take (target q))).length+1)

theorem exec (m : Store Base Cell) (q : Query) (rs : List Record)
    (asked : m numerical = TreeIO.tape (output q))
    (saved : m ledger = (stream rs).reverse) :
    let cut := rs.take (target q)
    let new := live m (TreeIO.tape (PrivateQuotaPortsCm.quotas q)) (stream cut).reverse
    PrivateArchiveCapMountCm.block.Exec (bank m [] [] [] [])
      (bank new (Compact.bin (target q)) (Compact.bin (PrivateQuotaPortsCm.retained q))
        (Arena.tally (target q - rs.length)) (stream (rs.drop (target q)))) (price q rs) := by
  intro cut new
  let c := target q
  let quota := TreeIO.tape (PrivateQuotaPortsCm.quotas q)
  let h := Compact.bin c
  let small := Compact.bin (PrivateQuotaPortsCm.retained q)
  let first := bank (live m quota (stream rs).reverse) h small [] []
  let second := bank (live m quota []) h small [] (stream rs)
  let counted := bank (live m quota []) h small (Arena.tally c) (stream rs)
  let dest := bank new h small (Arena.tally (c - rs.length)) (stream (rs.drop c))
  have computed := quota_pays q
  have schedule := quotaLink.subrun computed (m := bank m [] [] [] []) (s := first)
    (by intro i; cases i <;> first | rfl | exact asked.symm)
    (by intro i; cases i <;> simp [Link.get, quotaLink, link, quotaPort, first, bank, live, quota, h, small, c, Pair.setup])
    (by
      rintro (i | j) reject
      · have unchanged : i ≠ numerical := fun e => off _ _ reject .x (congrArg Sum.inl e.symm)
        by_cases atLedger : i = ledger
        · subst i
          simp [first, bank, live, numerical, ledger, ← saved]
        · simp [first, bank, live, unchanged, atLedger]
      · cases j <;> first | rfl | exact (off _ _ reject .first rfl).elim | exact (off _ _ reject .second rfl).elim)
  have ordered := rotateLink.subrun (PrivateRowChronologyCm.flush_exec (stream rs) [])
    (m := first) (s := second)
    (by
      intro i
      cases i <;> simp [Link.get, rotateLink, link, rotatePort, first, bank, live, numerical, ledger,
        PrivateRowChronologyCm.bank])
    (by
      intro i
      cases i <;> simp [Link.get, rotateLink, link, rotatePort, second, bank, live, numerical, ledger,
        PrivateRowChronologyCm.bank])
    (by
      rintro (i | j) reject
      · have unchanged : i ≠ ledger := fun e => off _ _ reject false (congrArg Sum.inl e.symm)
        simp [first, second, bank, live, unchanged]
      · cases j <;> first | rfl | exact (off _ _ reject true rfl).elim)
  have expanded := tallyLink.subrun (Expand.exec (Nat.lt_size_self c))
    (m := second) (s := counted)
    (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
    (by
      rintro (_ | j) reject
      · rfl
      · cases j <;> first | rfl | exact (off _ _ reject true rfl).elim)
  have limited := limitLink.subrun (PrivateArchiveCapCm.exec c rs [])
    (m := counted) (s := dest)
    (by
      intro i
      cases i <;> simp [Link.get, limitLink, link, limitPort, counted, bank, live, numerical, ledger,
        PrivateArchiveCapCm.bank])
    (by
      intro i
      cases i <;> simp [Link.get, limitLink, link, limitPort, dest, new, bank, live, numerical, ledger,
        PrivateArchiveCapCm.bank, c, cut])
    (by
      rintro (i | j) reject
      · have unchanged : i ≠ ledger := fun e => off _ _ reject .dst (congrArg Sum.inl e.symm)
        simp [counted, dest, new, bank, live, unchanged, quota]
      · cases j <;> first | rfl | exact (off _ _ reject .src rfl).elim | exact (off _ _ reject .count rfl).elim)
  simpa only [PrivateArchiveCapMountCm.block,price,c] using ((schedule.seq ordered).seq expanded).seq limited

theorem take_length (rs : List Record) (n : ℕ) : (stream (rs.take n)).length ≤ (stream rs).length := by
  induction n generalizing rs with
  | zero => simp [stream,BitTape.Packing.batch]
  | succ n ih =>
    cases rs with
    | nil => simp [stream,BitTape.Packing.batch]
    | cons r rest =>
      simpa only [stream,BitTape.Packing.batch,List.take_succ_cons,List.flatMap_cons,List.length_append] using
        Nat.add_le_add_left (ih rest) (BitTape.Packing.segment (PrivateArchiveCapCm.encode r)).length

theorem price_bound (q : Query) (rs : List Record) :
    price q rs ≤ quotaPrice q+Expand.price (target q).size (target q)+2*(stream rs).length+5 := by
  have take := take_length rs (target q)
  unfold price
  omega

end NumericPrivateArchiveBillCm

#print axioms NumericPrivateArchiveBillCm.quota_pays
#print axioms NumericPrivateArchiveBillCm.exec
#print axioms NumericPrivateArchiveBillCm.price_bound
