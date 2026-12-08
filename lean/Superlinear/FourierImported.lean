import Superlinear.FourierUpstream
import OAI.LinearAlgebra.FiniteFourier.CompanionStretch

namespace Superlinear.UpstreamFourier

open OAI.LinearAlgebra.FiniteFourier

/-- The weighted lower bound for the ternary Fourier family, obtained from
the proof in the pinned OpenAI submodule. -/
theorem fourier_additive_lower_bound : FourierAdditiveLowerBound :=
  additive_from_uniform uniformFourierBorderLower

end Superlinear.UpstreamFourier
