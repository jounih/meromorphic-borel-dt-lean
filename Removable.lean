import Definitions
open Filter Topology Metric Set
namespace MeromorphicBorel

theorem nonanalytic_counterexample :
    ∃ f : ℂ → ℂ, MeromorphicOn f univ ∧ AnalyticAt ℂ f 0 ∧
      {w | ¬ AnalyticAt ℂ f w}.Infinite ∧ ¬ NoADE (borel f) := by
  classical
  let u := fun n : ℕ => (n : ℂ) + 1
  let f := fun z : ℂ => if z ∈ range u then (1 : ℂ) else 0
  have near (x : ℂ) : f =ᶠ[𝓝[≠] x] fun _ => 0 := by
    obtain ⟨N, hN⟩ := exists_nat_gt (‖x‖ + 1)
    have hf : (u '' Iio N \ {x}).Finite := ((finite_Iio N).image u).sdiff
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x zero_lt_one),
      mem_nhdsWithin_of_mem_nhds (hf.isClosed.isOpen_compl.mem_nhds
        (show x ∉ u '' Iio N \ {x} by simp)), self_mem_nhdsWithin] with y hy ha hn
    apply ite_eq_right
    rintro ⟨n, rfl⟩
    apply ha
    refine ⟨⟨n, ?_, rfl⟩, hn⟩
    have h := norm_le_norm_sub_add (u n) x
    rw [mem_ball, dist_eq_norm] at hy
    have hn' : ‖u n‖ = (n : ℝ) + 1 := by unfold u; rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    apply Nat.cast_lt (α := ℝ) |>.mp
    linarith
  have hz : f =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp (near 0)] with y hy
    by_cases h : y = 0
    · subst y
      apply ite_eq_right
      rintro ⟨n, hn⟩
      unfold u at hn
      rw [← Nat.cast_add_one] at hn
      exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hn
    exact hy h
  refine ⟨f, fun x _ => (MeromorphicAt.const 0 x).congr (near x).symm,
    analyticAt_const.congr hz.symm, ?_, ?_⟩
  · have inj : Function.Injective u := fun i j h => Nat.cast_injective (add_right_cancel h)
    apply (infinite_range_of_injective inj).mono
    rintro _ ⟨n, rfl⟩ ha
    have h := tendsto_nhds_unique ha.continuousAt.continuousWithinAt
      (tendsto_const_nhds.congr' (near (u n)).symm)
    simp [f] at h
  · intro h
    obtain ⟨z, hz'⟩ := h 0 (MvPolynomial.X 0) (MvPolynomial.X_ne_zero _)
    apply hz'
    rw [MvPolynomial.eval₂_X]
    change iteratedDeriv 0 (borel f) z = 0
    simp [borel, taylorCoeff, hz.iteratedDeriv_eq]
end MeromorphicBorel
