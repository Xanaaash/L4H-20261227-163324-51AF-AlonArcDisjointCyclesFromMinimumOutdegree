import Target
import Arc.Packing

theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ A _ k deg
  obtain ⟨r, hr, pack⟩ := AlonPacking.quadratic AlonPacking.allLayers
    (AlonPacking.degreeOfFilter deg)
  exact ⟨r, by nlinarith, pack⟩
