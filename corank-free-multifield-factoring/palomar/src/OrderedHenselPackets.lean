module

public import BitTapeOrderRecover
public import HenselAfterWiedemann
import all BitTapeOrderRecover

@[expose] public section

namespace OrderedHenselPackets

open BitTape LiteralPublicOrder
open BitTape.Order.Stream (word)

noncomputable section

/-- The ordered product is an integer coefficient vector in the field's
monic power order. Recovery computes its precision and seeds on tape. -/
structure Packet (N : ℕ) where
  modulusWord : Word
  orderedProduct : Word
  positiveDegree : 0 < modulusWord.length
  productWidth : orderedProduct.length = modulusWord.length
  evaluate : LiteralPublicRootLift.Q modulusWord →+* ZMod N

def Packet.input {N : ℕ} (p : Packet N) :=
  Order.Add.bank (word p.modulusWord) (word p.orderedProduct) []

def Packet.output {N : ℕ} (p : Packet N) :=
  Order.Add.bank (word p.modulusWord) (word p.orderedProduct)
    (Order.Seed.result (LiteralPublicSquare.recoverPrepared p.modulusWord p.orderedProduct))

def Packet.checkedRoot {N : ℕ} (p : Packet N) : Option (ZMod N) :=
  (LiteralPublicSquare.recoverPrepared p.modulusWord p.orderedProduct).map
    (fun a => p.evaluate (inOrder p.modulusWord a))

def Packet.target {N : ℕ} (p : Packet N) : ZMod N :=
  p.evaluate (inOrder p.modulusWord (LiteralPublicSquare.targetWord p.modulusWord p.orderedProduct))

theorem Packet.physical_recover {N : ℕ} (p : Packet N) (A : ℕ) :
    Order.Recover.block.Paid p.input p.output
      (2 * Order.Recover.price p.modulusWord.length
        (BitPublicLiftClock.recoverRun A p.modulusWord p.orderedProduct).2) :=
  Order.Recover.paid A p.modulusWord p.orderedProduct p.positiveDegree p.productWidth

theorem Packet.checkedRoot_square {N : ℕ} {p : Packet N} {root : ZMod N}
    (hit : p.checkedRoot = some root) : root ^ 2 = p.target := by
  obtain ⟨word, returned, rfl⟩ := Option.map_eq_some_iff.mp hit
  have square := (LiteralPublicSquare.prepared_sound p.modulusWord p.orderedProduct word
    p.positiveDegree returned).2
  rw [← LiteralPublicSquare.target_repr _ _ p.positiveDegree] at square
  exact (map_pow p.evaluate _ _).symm.trans (congrArg p.evaluate square)

def recoverProduct {N : ℕ} : List (Packet N) → Option (ZMod N)
  | [] => some 1
  | p :: ps => do
    let x ← p.checkedRoot
    let y ← recoverProduct ps
    return x * y

theorem recoverProduct_square {N : ℕ} {ps : List (Packet N)} {root : ZMod N}
    (hit : recoverProduct ps = some root) : root ^ 2 = (ps.map Packet.target).prod := by
  induction ps generalizing root with
  | nil =>
    have equal : (1 : ZMod N) = root := Option.some.inj hit
    simp [← equal]
  | cons p ps ih =>
    obtain ⟨x, hx, rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨y, hy, eq⟩ := Option.bind_eq_some_iff.mp rest
    change some (x * y) = some root at eq
    have equal := Option.some.inj eq
    subst root
    rw [List.map_cons, List.prod_cons, mul_pow, Packet.checkedRoot_square hx, ih hy]

end

end OrderedHenselPackets

#print axioms OrderedHenselPackets.Packet.physical_recover
#print axioms OrderedHenselPackets.Packet.checkedRoot_square
#print axioms OrderedHenselPackets.recoverProduct_square
