import Target
import FrozenNonconvex
import MidpointPhysical

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨vertices, he⟩
  change TwoA27.frozenSectorRange = convexHull ℝ (↑vertices : Set (Fin 6 → ℝ)) at he
  apply TwoA27.sectorRange_not_convex_of_no_midpoint ShadowQuantum.no_midpoint
  exact he ▸ convex_convexHull ℝ _
