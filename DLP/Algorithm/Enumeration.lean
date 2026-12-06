module

public import DLP.Net.Procs.Assembly
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section

namespace DLP.Algorithm

open Groundwork DLP.Net DLP.Net.NetGraph

/-- A concrete, complete list supplies both directions of a finite enumeration.
The inverse scans for the unique index in the supplied order. -/
def enumOfList {A : Type} [Fintype A] [DecidableEq A]
    (xs : List A) (nd : xs.Nodup) (all : ∀ a, a ∈ xs) :
    Fin (Fintype.card A) ≃ A :=
  let e := List.Nodup.getEquivOfForallMemList xs nd all
  (Fin.castOrderIso (by simpa using (Fintype.card_congr e).symm)).toEquiv.trans e

/-- Build the M7 vertex, edge, and two-end orders from explicit lists and an
orientation of the closed graph. -/
def portOrderingOfLists {A : Type} [Fintype A] [DecidableEq A]
    {G : NetGraph A} [DecidableEq G.Vertex] (c : G.Closed)
    (vs : List G.Vertex) (es : List A)
    (hv : vs.Nodup) (he : es.Nodup) (av : ∀ v, v ∈ vs) (ae : ∀ e, e ∈ es) :
    G.PortOrdering :=
  PortOrdering.ofClosed c (enumOfList vs hv av) (enumOfList es he ae)

/-- Enumerate local ports in their tensor order, following the supplied vertex
order. Each row retains the labels, including repeated labels. -/
def portRows {A : Type} {G : NetGraph A} (vertices : Fin G.V ≃ G.Vertex) : List (List A) :=
  List.ofFn fun i => List.ofFn (G.port (vertices i))

theorem portRows_mass {A : Type} {G : NetGraph A} (vertices : Fin G.V ≃ G.Vertex) :
    (portRows vertices).flatten.length = G.incidence := by
  rw [portRows, List.length_flatten, List.map_ofFn, List.sum_ofFn, G.incidence_eq]
  simpa only [Function.comp_apply, List.length_ofFn] using
    (Fintype.sum_equiv vertices (fun i => G.arity (vertices i)) G.arity (fun _ => rfl))

/-- Unary incidence mass from encoded rows, counting repeated labels once per
port. The bound follows from one flattening pass. -/
theorem unary_mass_of_rows {X A : Type} [Enc X] [Enc A] {rows : X → List (List A)}
    (hrows : PolyT rows) : Unary (fun x => (rows x).flatten.length) :=
  Unary.of_length (PolyT.flatten hrows)

end DLP.Algorithm
