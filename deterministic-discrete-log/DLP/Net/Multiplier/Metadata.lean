module

public import DLP.Net.Multiplier.Evaluator

@[expose] public section

namespace DLP.Net

open Groundwork Groundwork.PolyT
open DetDLP.w4_MulParams DetDLP.w4_M5GraphBounds DetDLP.w4_M5Evaluator
open DetDLP.w4_M5EdgeNat DetDLP.w4_M5GateOps DetDLP.w4_M5PortEval

attribute [local fun_prop] J_poly n0_poly L1_poly L2_poly vertexCount_poly

abbrev MultiplierParameters := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Fermat exponent, limb width, limb count, and the two transform dimensions. -/
def lzrParameters (w : ℕ) : MultiplierParameters :=
  (J w, k w, n0 w, L1 w, L2 w)

theorem lzrParameters_poly : PolyT lzrParameters := by
  unfold lzrParameters k
  fun_prop

def lzrVertexCount (w : ℕ) : ℕ := if w = 0 then 0 else vertexCount w
def lzrEdgeCount (w : ℕ) : ℕ := if w = 0 then 0 else edgeCount w (W w)

/-- The graph needs only contiguous vertex IDs, sorted incident edge IDs,
ordered endpoint pairs, and the external edge IDs. -/
abbrev MultiplierGraphCode := List (List ℕ) × List (ℕ × ℕ) × List ℕ

def lzrBoundaryId (w i : ℕ) : ℕ :=
  if i < 2 * w then i else edgeBase w 9 (i - 2 * w)

def lzrGraphCode (q : List Unit) : MultiplierGraphCode :=
  let w := q.length
  ((List.range (lzrVertexCount w)).map (portList q),
   (List.range (lzrEdgeCount w)).map (endpointsNat w),
   (List.range (4 * w)).map (lzrBoundaryId w))

theorem lzrVertexCount_poly : PolyT lzrVertexCount := by
  unfold lzrVertexCount
  fun_prop

theorem lzrEdgeCount_poly : PolyT lzrEdgeCount := by
  unfold lzrEdgeCount edgeCount W
  fun_prop

theorem lzrBoundaryId_poly : PolyT (fun p : ℕ × ℕ => lzrBoundaryId p.1 p.2) := by
  unfold lzrBoundaryId edgeBase W
  fun_prop

private theorem lzrVertexCount_bound (w : ℕ) : lzrVertexCount w ≤ 1100 * (w + 1) := by
  by_cases hw : 1 ≤ w
  · have hw' : w ≠ 0 := by omega
    rw [lzrVertexCount, ite_eq_right hw', ← show (graph w hw).nV = vertexCount w from rfl,
      graph_nV hw]
    have hJ := J_lt_linear hw
    have hn := n0_upper hw
    have hL := L_le_half_J hw
    have hr := L1_le_L w
    have hc := L2_le_L w
    omega
  · have : w = 0 := by omega
    simp [this, lzrVertexCount]

private theorem lzrEdgeCount_bound (w : ℕ) : lzrEdgeCount w ≤ 1100 * (w + 1) := by
  by_cases hw : 1 ≤ w
  · rw [lzrEdgeCount, ite_eq_right (by omega)]
    exact (graph_edge_bound hw).le
  · have : w = 0 := by omega
    simp [this, lzrEdgeCount]

set_option maxHeartbeats 1000000 in
theorem lzrGraphCode_poly : PolyT lzrGraphCode := by
  have hv : Unary (fun q : List Unit => lzrVertexCount q.length) := by
    apply (cap_unary (q := id) (n := fun q => lzrVertexCount q.length) (by fun_prop) ?_).congr
    · intro q
      simp [cap, Nat.min_eq_left (lzrVertexCount_bound q.length)]
    · exact PolyT.comp lzrVertexCount_poly (by fun_prop)
  have he : Unary (fun q : List Unit => lzrEdgeCount q.length) := by
    apply (cap_unary (q := id) (n := fun q => lzrEdgeCount q.length) (by fun_prop) ?_).congr
    · intro q
      simp [cap, Nat.min_eq_left (lzrEdgeCount_bound q.length)]
    · exact PolyT.comp lzrEdgeCount_poly (by fun_prop)
  have hb : Unary (fun q : List Unit => 4 * q.length) :=
    Unary.mul (Unary.const 4) (Unary.of_length (by fun_prop))
  apply PolyT.prodMk
  · apply PolyT.map _ (PolyT.range hv)
    exact portList_poly (by fun_prop) (by fun_prop)
  · apply PolyT.prodMk
    · apply PolyT.map _ (PolyT.range he)
      exact endpointsNat_poly (by fun_prop) (by fun_prop)
    · apply PolyT.map _ (PolyT.range hb)
      exact PolyT.comp (g := fun p : List Unit × ℕ => (p.1.length, p.2))
        lzrBoundaryId_poly (by fun_prop)

theorem lzrBoundaryId_eq {w : ℕ} (hw : 1 ≤ w) (i : Fin (4 * w)) :
    lzrBoundaryId w i.val = (DetDLP.w4_M5PortTensor.ext hw i).val := by
  unfold lzrBoundaryId DetDLP.w4_M5PortTensor.ext DetDLP.w4_M5PortTensor.extEdge
  by_cases hj : i.val < w
  · have hi : i.val < 2 * w := by omega
    simp only [ite_eq_left hi, dite_eq_left hj]
    rfl
  · by_cases hi : i.val < 2 * w
    · simp only [ite_eq_left hi, dite_eq_right hj, dite_eq_left hi]
      change i.val = (i.val - w) + w * 1
      omega
    · simp only [ite_eq_right hi, dite_eq_right hj, dite_eq_right hi]
      rfl

theorem lzrPorts_eq (q : List Unit) {w : ℕ} (hq : q.length = w) (hw : 1 ≤ w)
    (v : Fin (graph w hw).nV) :
    portList q v.val = ((graph w hw).ports v).map Fin.val := by
  subst w
  unfold portList cap
  have hb : edgeCount q.length (W q.length) ≤ 1100 * (q.length + 1) :=
    (graph_edge_bound hw).le
  rw [min_eq_left hb]
  exact portsNat_eq _ v _ _ (fun e => congrArg Prod.fst (endpointsNat_eq hw e))
    (fun e => congrArg Prod.snd (endpointsNat_eq hw e))

end DLP.Net
