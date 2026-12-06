module

public import DLP.Space.HalfPieceOracle
import PiecesCounted.Basic

@[expose] public section

namespace DLP.Space

open Groundwork PiecesCounted

/-- The original Appendix B data have a stepped evaluator with
single-exponential counted time and polynomial room. -/
theorem polynomialHalfPieces : PolynomialHalfPieces := by
  obtain ⟨c₀, c, _, hC⟩ := GeneralPieces.exists_par_half2 AppHalfPieces.pieceFacts
  obtain ⟨C, p, hC', hrun⟩ := halfPieceMachine_computes hC
  have hD := halfData_is hC
  exact ⟨C, p, halfData c₀ c, halfPieceMachine c₀,
    hD.grow le_rfl hD.rho_lt hC', halfPieceMachine_poly c₀, hrun⟩

/-- The ETH clique solver with a polynomial room bound, using the
certified evaluator for its Appendix B queries. -/
theorem exists_poly_room_cliqueSolver :
    ∃ x₀ C₀ M room, DLP.Engine.CliqueSolver M x₀ C₀ room ∧
      DLP.Engine.PolynomialCliqueRoom x₀ room :=
  exists_poly_room_cliqueSolver_of_pieces polynomialHalfPieces

end DLP.Space
