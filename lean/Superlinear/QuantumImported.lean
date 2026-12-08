import Superlinear.QuantumDistinctness
import OAI.LinearAlgebra.MatrixExponent.BatchDescent.Hard

namespace Superlinear.ExactQuantum

/-- The pinned upstream proof supplies the one-list volume lower bound. -/
theorem imported_list_volume : ListDistinctnessVolumeBound :=
  listDistinctnessVolumeBound_of_manyList OAI.LinearAlgebra.MatrixExponent.BatchDescent.manyList

end Superlinear.ExactQuantum
