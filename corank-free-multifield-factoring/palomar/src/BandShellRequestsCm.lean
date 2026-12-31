/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BandLowerDependenciesCm
public import BandArchiveIdealParityCm
import all BandLowerDependenciesCm

public section

/-! The reached Stage-3 archive carries the full algebraic report.
Release one field/prime/slope address for every reported entry in
the scheduled upper shell. Repeated addresses remain eligible for
the downstream dictionary's deduplication. -/
noncomputable section
namespace BandShellRequestsCm

open BitTape BitXCode BitYCost
open BitYFeasible (Fast Num Small)
open BitYFlag (Link Sequence)
open BitYProbeCount (packList)
open BitYPrivate (listTree)
open BandArchiveRationalParityCm (Archive)
open FifthPrintedGateWiring (Report)

set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

structure Label where
  field : ℕ
  prime : ℕ
  slope : ℕ
  deriving DecidableEq

@[expose] def Label.tree (l : Label) : T := .pair (num l.field) (.pair (num l.prime) (num l.slope))

structure Request where
  archive : Archive
  lower : ℕ
  upper : ℕ
  source : archive.bulk = false

@[expose] noncomputable def fromSource {N : ℕ} (field : ℕ) (R : BitYSource.Rank.Request N)
    (i : ℕ) (rat alg : Report) (lower upper : ℕ) : Request :=
  ⟨BandArchiveRationalParityCm.fromCandidate false field R i rat alg, lower, upper, rfl⟩

@[expose] noncomputable def input (r : Request) : T :=
  .pair (BandLowerDependenciesCm.bounds r.lower r.upper) r.archive.tree

@[expose] noncomputable def swapped (r : Request) : BandLowerDependenciesCm.Archived :=
  ⟨r.archive.metadata, r.archive.algebraic, r.archive.rational⟩

@[expose] noncomputable def selected (r : Request) : List ℕ :=
  BandLowerDependenciesCm.primes r.lower r.upper r.archive.algebraic.factors

@[expose] noncomputable def address (r : Request) (p : ℕ) : Label :=
  ⟨r.archive.field, p, RetainedColumnCodes.residue p (FifthSourceIncidence.pointSlope p r.archive.point)⟩

@[expose] noncomputable def labels (r : Request) : List Label := (selected r).map (address r)

@[expose] noncomputable def room (r : Request) : ℕ :=
  (BitFlagScan.walk BitFlagScan.pair r.archive.algebraic.factors).bits +
    r.archive.field.size + r.archive.point.1.size + r.archive.point.2.size +
    r.lower.size + r.upper.size + 1

private theorem inputFast : Fast input room input := Fast.input
private theorem archiveFast : Fast input room (fun r => r.archive.tree) := inputFast.right
private theorem boundsFast : Fast input room (fun r => BandLowerDependenciesCm.bounds r.lower r.upper) :=
  inputFast.left

private theorem swappedFast : Fast input room (fun r => (swapped r).tree) :=
  archiveFast.left.pair (archiveFast.right.right.pair archiveFast.right.left)

private theorem quoteSmall : Small room (fun r => BandLowerDependenciesCm.quote r.lower r.upper (swapped r)) := by
  have len : Small room (fun r => r.archive.algebraic.factors.length) :=
    Small.scale.mono fun r => (BitFlagScan.length_le BitFlagScan.pair _).trans (by unfold room; omega)
  have l : Small room (fun r => r.lower.size) := Small.scale.mono (fun r => by unfold room; omega)
  have u : Small room (fun r => r.upper.size) := Small.scale.mono (fun r => by unfold room; omega)
  exact (len.mul (((Small.const 38).mul (l.add u)).add (.const 170))).add (.const 20)

private theorem refsFast : Fast input room (fun r => listTree num (selected r)) :=
  BitYProbeCount.request (Fast.const BandLowerDependenciesCm.project) (boundsFast.pair swappedFast) quoteSmall
    (fun r => BandLowerDependenciesCm.project_run r.lower r.upper (swapped r))

private theorem primeLength (lower upper : ℕ) (fs : SmallPart.Factors) :
    (BandLowerDependenciesCm.primes lower upper fs).length ≤ fs.length := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    obtain ⟨p, e⟩ := a
    unfold BandLowerDependenciesCm.primes
    split <;> simp only [List.length_cons] <;> omega

private theorem numberList (xs : List ℕ) : RL RN xs (listTree num xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ⟨num a, _, rfl, rfl, ih⟩

private theorem selectedSeq : Sequence RN input room selected := by
  refine ⟨Small.scale.mono (fun r => ?_), _, refsFast, fun r => numberList (selected r)⟩
  exact (primeLength r.lower r.upper _).trans ((BitFlagScan.length_le BitFlagScan.pair _).trans (by unfold room; omega))

private theorem selectedPrimeSize {r : Request} {q : ℕ} (found : q ∈ selected r) : q.size ≤ room r := by
  obtain ⟨_, _, e, inFactors⟩ := (BandLowerDependenciesCm.prime_mem r.lower r.upper q _).mp found
  have inside : (BitFlagScan.pair (q, e)).bits ≤
      (BitFlagScan.walk BitFlagScan.pair r.archive.algebraic.factors).bits :=
    BitFlagScan.hit le_rfl inFactors
  have key := (BitFlagScan.parts inside).1
  change (BitFlagScan.read q).bits ≤ _ at key
  dsimp [BitFlagScan.read] at key
  unfold room
  omega

private theorem fieldFast : Num input room (fun r => r.archive.field) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.left⟩

private theorem firstFast : Num input room (fun r => r.archive.point.1) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.right.left.left⟩

private theorem secondFast : Num input room (fun r => r.archive.point.2) :=
  ⟨Small.scale.mono (fun r => by unfold room; omega), archiveFast.left.right.left.right⟩

private abbrev Item := Link RN selected

private theorem primeFast : Num (Link.input input) (Link.width room) (fun r : Item => r.a) :=
  ⟨Small.scale.mono (fun r => selectedPrimeSize r.mem), BitYFlag.Link.value.output_eq (fun r => r.rep)⟩

private theorem addressesFast :
    Fast input room (fun r => packList ((labels r).map Label.tree)) := by
  simp only [labels, List.map_map]
  apply selectedSeq.map (fun r p => (address r p).tree)
  have field := BitYFlag.Link.number (R := RN) (xs := selected) fieldFast
  have a := BitYFlag.Link.number (R := RN) (xs := selected) firstFast
  have b := BitYFlag.Link.number (R := RN) (xs := selected) secondFast
  exact field.fast.pair (primeFast.fast.pair (BitYFlag.slope a b primeFast).fast)

noncomputable def treeProgram : T := BitYSeed.body addressesFast
noncomputable def visits (r : Request) := (room r + 2) ^ BitYSeed.exp addressesFast
noncomputable def producer : T := .pair (.mk treeProgram (.literal (.bit false))) .nil
noncomputable def block := TreeIO.body producer

theorem counted (r : Request) (env : T) :
    Within treeProgram (.pair (input r) env) (packList ((labels r).map Label.tree)) (visits r) :=
  BitYSeed.priced addressesFast r env

/-- Physically emit the exact field/prime/slope labels from the
reported algebraic factor list. The shell bounds are input words. -/
theorem physical (r : Request) :
    block.Exec (TreeIO.state (input r) true)
      (TreeIO.state (packList ((labels r).map Label.tree)) false)
      (TreeIO.bill producer (input r) (packList ((labels r).map Label.tree)) false (visits r + 2)) :=
  TreeIO.one (Call.body (((counted r _).mk Within.literal).mono (by omega)))

theorem emitted (r : Request) {l : Label} (mem : l ∈ labels r) :
    ∃ p, p ∈ selected r ∧ l = address r p := by
  obtain ⟨p, good, eq⟩ := List.mem_map.mp mem
  exact ⟨p, good, eq.symm⟩

/-- A report certified for the full algebraic norm yields only
admitted roots when the supplied denominator-unit test holds. -/
theorem admitted (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {d threshold : ℕ} (F : FieldIncidences.Form d) (r : Request)
    (verified : BitPrivatePointInput.acceptTest threshold (FieldIncidences.norm F r.archive.point)
      r.archive.algebraic.factors = true)
    {p : ℕ} (selectedPrime : p ∈ selected r) (unit : r.archive.point.2.Coprime p) :
    p.Prime ∧ r.lower < p ∧ p ≤ r.upper ∧
      FieldIncidences.isRoot F p (address r p).slope := by
  obtain ⟨prime, lo, hi, divides⟩ := BandLowerDependenciesCm.reported_only rh grh
    (swapped r) r.lower r.upper p threshold (FieldIncidences.norm F r.archive.point)
    verified selectedPrime
  have root := BandArchiveIdealParityCm.root_at_label F r.archive prime unit divides
  have eq : (address r p).slope = (FifthSourceIncidence.pointSlope p r.archive.point).val := by
    cases p with
    | zero => exact (Nat.not_prime_zero prime).elim
    | succ p => rfl
  exact ⟨prime, lo, hi, eq.symm ▸ root⟩

private theorem factor_occurs {p : ℕ} (prime : p.Prime) (fs : SmallPart.Factors)
    (verified : ∀ x ∈ fs, x.1.Prime) (divides : p ∣ SmallPart.value fs) :
    ∃ e, (p, e) ∈ fs := by
  induction fs with
  | nil => exact (prime.not_dvd_one divides).elim
  | cons x fs ih =>
    obtain ⟨q, f⟩ := x
    have qprime := verified (q, f) List.mem_cons_self
    rw [SmallPart.value] at divides
    rcases prime.dvd_mul.mp divides with head | tail
    · have eq : p = q := (Nat.prime_dvd_prime_iff_eq prime qprime).mp (prime.dvd_of_dvd_pow head)
      subst q
      exact ⟨f, List.mem_cons_self⟩
    · obtain ⟨e, known⟩ := ih (fun x h => verified x (List.mem_cons_of_mem _ h)) tail
      exact ⟨e, List.mem_cons_of_mem _ known⟩

/-- Every prime divisor inside the shell of this already accepted
norm is released. This says nothing about obtaining an accepted row. -/
theorem every_shell_factor (rh : RiemannHypothesis) (grh : CharacterAbel.GRH)
    {d threshold : ℕ} (F : FieldIncidences.Form d) (r : Request)
    (verified : BitPrivatePointInput.acceptTest threshold (FieldIncidences.norm F r.archive.point)
      r.archive.algebraic.factors = true)
    {p : ℕ} (prime : p.Prime) (lower : r.lower < p) (upper : p ≤ r.upper)
    (divides : p ∣ FieldIncidences.norm F r.archive.point) :
    address r p ∈ labels r := by
  obtain ⟨_, factors, value⟩ :=
    (BitPrivatePointInput.accept_test rh grh _ _ _).mp verified
  have occurs := factor_occurs prime r.archive.algebraic.factors
    (fun a h => (factors a h).1) (value.symm ▸ divides)
  exact List.mem_map.mpr ⟨p,
    (BandLowerDependenciesCm.prime_mem r.lower r.upper p _).mpr ⟨lower, upper, occurs⟩, rfl⟩

theorem label_count (r : Request) : (labels r).length ≤ r.archive.algebraic.factors.length := by
  simp only [labels, List.length_map]
  exact primeLength _ _ _

end BandShellRequestsCm

#print axioms BandShellRequestsCm.physical
#print axioms BandShellRequestsCm.admitted
#print axioms BandShellRequestsCm.every_shell_factor
