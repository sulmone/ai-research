/-
Uses the Appendix B factor and value specifications of GeneralPieces/Half
and the query format of PiecesCountedStatement.lean.
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/
module

public import DLP.Space.CliqueRoom
public import DLP.Space.PieceHeaders
public import DLP.Space.HalfPieceFactors
public import DLP.Space.ModeEvaluator
public import DLP.Space.PartitionLabels
public import ClauseBound.Inst.HalfTabBot
public import ClauseBound.Inst.CertHalfSmall
public import ClauseBound.Inst.CertHalfTab
public import ToTuring.Poly.Comb

@[expose] public section

set_option maxHeartbeats 1000000

namespace DLP.Space

open Groundwork Groundwork.Prog PiecesCounted ClauseBound.Alg
open ClauseBound.Inst.Half ClauseBound.Inst.Rec

/-- Input to one operator factor. Its fields are h in unary, the partition
count table, i, r, the label of the operator, the target and the source. -/
abbrev FactorInput :=
  List Unit × List (List ℕ) × ℕ × ℤ × List ℕ × List ℕ × List ℕ

def familyPowers (h : ℕ) (ν : List ℕ) : List ℕ :=
  (List.range h).map fun j => ν.count (j + 1)

def familyRows (h : ℕ) (ξ : List ℕ) : List (List ℤ) :=
  ξ.map fun n => (List.range h).map fun j =>
    sgnZ ((n - 1 : ℕ) : ℤ) * chooseZ (n : ℤ) (j + 1)

def modeInput (a : FactorInput) (ν : List ℕ) : ModeInput :=
  (List.replicate (12 * a.1.length) (), ν, a.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2)

abbrev FirstTermInput := (FactorInput × ℕ) × ℕ

def firstSelect (q : FirstTermInput) : List ℕ :=
  let w := min q.1.2 q.1.1.1.length
  partitionAt q.1.1.2.1 w w q.2

def firstCoefficient (q : FirstTermInput × List ℕ) : DifferenceInput :=
  let a := q.1.1.1
  encodeCoefficient (familyPowers a.1.length q.2) (familyRows a.1.length a.2.2.2.2.1)

def firstMode (q : FirstTermInput × List ℕ) : ModeInput :=
  modeInput q.1.1.1 q.2

def firstFinish (p : (FirstTermInput × List ℕ) × ℤ) : ℤ :=
  let a := p.1.1.1.1
  let w := min p.1.1.1.2 a.1.length
  let i := a.2.2.1
  if i ≤ w + a.1.length then
    sgnZ (i : ℤ) * chooseZ ((w + a.1.length : ℕ) : ℤ) (min i (w + a.1.length)) * p.2
  else 0

def firstTerm : Stepped FirstTermInput ℤ :=
  Stepped.bind (Stepped.ofFun firstSelect)
    (Stepped.bind
      (Stepped.mul2
        (Stepped.mapIn firstCoefficient homogeneousCoefficient)
        (Stepped.mapIn firstMode modeMachine))
      (Stepped.ofFun firstFinish))

/-- Evaluate the a-factor by streaming its monomials and evaluating the
coefficient of each with finite differences. -/
def firstFactor : Stepped FactorInput ℤ :=
  Stepped.sumRange (fun a => a.1.length + 1)
    (Stepped.sumRange (fun a => countAt a.1.2.1 a.2 a.2) firstTerm)

/-- Evaluate the b-factor with one monomial operator call and the scalar
given by h! / z. -/
def secondFactor : Stepped FactorInput ℤ :=
  Stepped.bind (Stepped.mapIn (fun a => modeInput a a.2.2.2.2.1) modeMachine)
    (Stepped.ofFun fun p =>
      let a := p.1
      let ν := a.2.2.2.2.1
      ((factN a.1.length / zzF ν : ℕ) : ℤ) * p.2)

abbrev PieceContext := List Unit × List (List ℕ)

def pieceContext (c₀ : ℕ) (g : List Unit × Question) : PieceContext :=
  let h := hF c₀ g.1.length
  (List.replicate h (), partitionCounts (4 * h) (4 * h))

def partitionOfBits (p : PieceContext) (bits : List Bool) : List ℕ :=
  partitionAt p.2 p.1.length p.1.length (ofWord bits)

def factorInput (p : PieceContext) (tr second : Bool) (s : ℤ)
    (a b : List ℕ) (label : ℕ × List ℕ) : FactorInput :=
  let h := p.1.length
  let (i, τ) := label
  if second then
    if tr then (p.1, p.2, i, h - s - i, b, τ, a)
    else (p.1, p.2, i, h - s - i, b, a, τ)
  else
    if tr then (p.1, p.2, i, s - h + i, a, b, τ)
    else (p.1, p.2, i, s - h + i, a, τ, b)

abbrev FactorQuery :=
  PieceContext × (Bool × Bool) × ℤ × List Bool × List Bool × List Bool

def prepareFactor (q : FactorQuery) : Option FactorInput :=
  let (p, (tr, second), s, a, b, θ) := q
  (partitionLabelAt p.2 tr p.1.length s (ofWord θ)).map fun label =>
    factorInput p tr second s (partitionOfBits p a) (partitionOfBits p b) label

def factorQueryMachine : Stepped FactorQuery ℤ :=
  Stepped.optBind (Stepped.ofFun prepareFactor)
    (Stepped.ite (fun p : FactorQuery × FactorInput => p.1.2.1.2)
      (Stepped.mapIn Prod.snd secondFactor) (Stepped.mapIn Prod.snd firstFactor)) (fun _ => 0)

abbrev ValueQuery := PieceContext × ℤ × List Bool × List Bool × List Bool × List Bool

def valueLabel (q : ValueQuery) (j : ℕ) : Option (ℕ × List ℕ) :=
  partitionLabelAt q.1.2 false q.1.1.length q.2.1 j

def valueTerm : Stepped (ValueQuery × ℕ) ℤ :=
  Stepped.optBind (Stepped.ofFun fun p : ValueQuery × ℕ => valueLabel p.1 p.2)
    (Stepped.mul2
      (Stepped.mapIn (fun p =>
        let (c, s, x, y, _, _) := p.1.1
        factorInput c false false s (partitionOfBits c x) (partitionOfBits c y) p.2) firstFactor)
      (Stepped.mapIn (fun p =>
        let (c, s, _, _, u, v) := p.1.1
        factorInput c false true s (partitionOfBits c u) (partitionOfBits c v) p.2) secondFactor)) (fun _ => 0)

def valueQueryMachine : Stepped ValueQuery ℤ :=
  Stepped.sumRange (fun q => RrowF q.1.1.length q.2.1) valueTerm

def pieceCap (p : PieceContext) (tr : Bool) (s : ℤ) : ℤ :=
  Nat.clog 2 (if tr then RcolF p.1.length s else RrowF p.1.length s)

def splitQuery (c₀ : ℕ) (g : List Unit × Question) : Answer ⊕ (ValueQuery ⊕ FactorQuery) :=
  let p := pieceContext c₀ g
  let h := p.1.length
  g.2.elim (fun _ => .inl (.inl (factN h))) fun q =>
    q.elim (fun _ => .inl (.inr ((List.range (4 * h + 1)).map fun j : ℕ => (j : ℤ) - 2 * h))) fun q =>
      q.elim (fun e => .inl (.inl (pieceCap p e.1 e.2))) fun q =>
        q.elim (fun v => .inr (.inl (p, v))) (fun f => .inr (.inr (p, f)))

/-- The five-branch evaluator. The dimension-search constant is the same
kind of absolute bound as in ETH's `hF`. -/
def halfPieceMachine (c₀ : ℕ) : Stepped (List Unit × Question) Answer :=
  Stepped.bind (Stepped.ofFun (splitQuery c₀))
    (Stepped.branch Prod.snd (Stepped.ofFun id)
      (Stepped.branch id (Stepped.mapOut valueQueryMachine Sum.inl)
        (Stepped.mapOut factorQueryMachine Sum.inl)))

end DLP.Space
