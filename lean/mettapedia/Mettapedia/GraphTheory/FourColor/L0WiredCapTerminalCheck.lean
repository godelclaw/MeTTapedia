import Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
namespace Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
open L0WiredCapFinite L0CanonicalObstruction
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem terminal_finishes : ∀ s : Profile, height s = 0 → FinishingTest (nativeWord s) := by
  decide +kernel

end Mettapedia.GraphTheory.FourColor.L0WiredCapPolicy
