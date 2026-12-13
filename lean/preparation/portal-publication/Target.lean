import Mathlib

open scoped BigOperators Topology

universe u v

noncomputable def wishpool_target_prop : Prop := by
  classical
  let Point (K : Type v) [Field K] := Projectivization K (Fin 3 → K)
  let externalCount (K : Type v) [Field K] [Fintype (Point K)] (S : Finset (Point K)) : ℕ :=
    ((Finset.univ : Finset (Point K)).filter
      (fun l ↦ ∀ p ∈ S, ¬ Projectivization.orthogonal l p)).card
  let uniformMean (S : Type v) [Fintype S] (index : S → ℕ) : ℚ :=
    ∑ s : S, (Fintype.card S : ℚ)⁻¹ * (index s : ℚ)
  let graphWithInfinity (K : Type v) [Field K] [Fintype K] (f : K → K) : Finset (Point K) := by
    let affine (x y : K) : Point K := Projectivization.mk K ![x, y, 1] (by
      intro h
      have hz := congrFun h (2 : Fin 3)
      simp at hz)
    let verticalPoint : Point K := Projectivization.mk K ![0, 1, 0] (by
      intro h
      have hy := congrFun h (1 : Fin 3)
      simp at hy)
    have affineInjective : Function.Injective (fun p : K × K ↦ affine p.1 p.2) := by
      intro p r h
      simp only [affine] at h
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
      have ha1 : a = 1 := by simpa using congrFun ha (2 : Fin 3)
      rw [ha1, one_smul] at ha
      exact Prod.ext (by simpa using (congrFun ha (0 : Fin 3)).symm)
        (by simpa using (congrFun ha (1 : Fin 3)).symm)
    exact insert verticalPoint (Finset.univ.map ⟨fun x ↦ affine x (f x),
      fun x y h ↦ congrArg Prod.fst
        (show (x, f x) = (y, f y) from affineInjective h)⟩)
  let pointMean (K : Type v) [Field K] [Fintype K] : ℚ := by
    letI : Fintype (Point K) := Fintype.ofFinite _
    exact uniformMean ↥((Finset.univ : Finset (Point K)).powersetCard (Fintype.card K + 1))
      (fun sample ↦ externalCount K sample.val)
  let functionMean (K : Type v) [Field K] [Fintype K] : ℚ := by
    letI : Fintype (Point K) := Fintype.ofFinite _
    exact uniformMean (K → K) (fun f ↦ externalCount K (graphWithInfinity K f))
  let normalize (q : ℕ) (mean : ℚ) : ℝ :=
    (mean : ℝ) / ((q : ℝ) * ((q : ℝ) - 1) / 2)
  exact ∀ (ι : Type u) (l : Filter ι) (F : ι → Type v)
      [∀ i, Field (F i)] [∀ i, Fintype (F i)],
    Filter.Tendsto (fun i ↦ Fintype.card (F i)) l Filter.atTop →
      Filter.Tendsto (fun i ↦ normalize (Fintype.card (F i)) (pointMean (F i)))
        l (𝓝 (2 / Real.exp 1)) ∧
      Filter.Tendsto (fun i ↦ normalize (Fintype.card (F i)) (functionMean (F i)))
        l (𝓝 (2 / Real.exp 1))
