-- trureturing-ref: d0c8915c554a5623badd67533bcf3850785be683
import Target
import D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro ι l F fieldFamily fintypeFamily hq
  exact D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3.openProblem3 l F hq
