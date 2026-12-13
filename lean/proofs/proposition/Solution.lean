-- trureturing-ref: d0c8915c554a5623badd67533bcf3850785be683
import Target
import D5.S3.Geometry.FiniteGeometry.HKPOpenProblem3

open D5.S3.Geometry.FiniteGeometry

theorem wishpool_solution : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  intro Point externalCount uniformMean graphWithInfinity pointMean functionMean normalize
  intro ι l F fieldFamily fintypeFamily hq

  -- The filters may use different decidability instances for the same incidence test.
  have filterCard_eq {P : Type _} {s : Finset P} {p q : P → Prop}
      (decideP : DecidablePred p) (decideQ : DecidablePred q) (h : ∀ a, p a ↔ q a) :
      (@Finset.filter P p decideP s).card = (@Finset.filter P q decideQ s).card := by
    letI : DecidablePred p := decideP
    letI : DecidablePred q := decideQ
    exact congrArg Finset.card (Finset.filter_congr (p := p) (q := q) (fun a _ ↦ h a))

  have pointMean_eq (i : ι) : pointMean (F i) = HKPOpenProblem3.pointMean (F i) := by
    simp only [pointMean, uniformMean, HKPOpenProblem3.pointMean, Erdos7.FiniteLaw.expect,
      Erdos7.FiniteLaw.uniform_weight]
    refine Finset.sum_congr rfl fun sample _ ↦ ?_
    refine congrArg (fun n : ℕ ↦ (_ : ℚ) * (n : ℚ)) ?_
    with_unfolding_all
      apply filterCard_eq
    intro line
    with_unfolding_all rfl

  have functionMean_eq (i : ι) : functionMean (F i) = HKPOpenProblem3.functionMean (F i) := by
    simp only [functionMean, uniformMean, HKPOpenProblem3.functionMean, Erdos7.FiniteLaw.expect,
      Erdos7.FiniteLaw.uniform_weight]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    refine congrArg (fun n : ℕ ↦ (_ : ℚ) * (n : ℚ)) ?_
    with_unfolding_all
      apply filterCard_eq
    intro line
    first
    | with_unfolding_all rfl
    | have misses_congr {s t : Finset (Point (F i))} (h : s = t) :
          (∀ p ∈ s, ¬ Projectivization.orthogonal line p) ↔
            (∀ p ∈ t, ¬ Projectivization.orthogonal line p) := by rw [h]
      with_unfolding_all
        apply misses_congr
      apply Finset.ext
      intro p
      with_unfolding_all
        change p ∈ @Insert.insert _ (Finset _) _ _ (Finset.map _ _) ↔
          p ∈ @Insert.insert _ (Finset _) _ _ (Finset.map _ _)
      simp only [Finset.mem_insert, Finset.mem_map] <;> with_unfolding_all rfl

  simpa only [normalize, pointMean_eq, functionMean_eq] using HKPOpenProblem3.openProblem3 l F hq
