import Definitions
import Mathlib.Analysis.Complex.Liouville
open Filter Topology Metric
noncomputable section
namespace MeromorphicBorel

def poles (f : ℂ → ℂ) := {w | meromorphicOrderAt f w < 0}

lemma pole_not_analytic {f : ℂ → ℂ} {w : ℂ} (h : w ∈ poles f) :
    ¬AnalyticAt ℂ f w := fun ha => not_lt_of_ge ha.meromorphicOrderAt_nonneg h

theorem finite_poles {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ) (R : ℝ) :
    (closedBall 0 R ∩ poles f).Finite := by
  have h := (show MeromorphicOn f (closedBall 0 R) from fun x _ => hm x trivial).analyticAt_mem_codiscreteWithin
  exact ((isCompact_closedBall _ _).finite_sdiff_of_mem_codiscreteWithin h).subset
    fun _ hx => ⟨hx.1, pole_not_analytic hx.2⟩

theorem enumerate_poles {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ)
    (h₀ : AnalyticAt ℂ f 0) (hi : (poles f).Infinite) :
    ∃ w : ℕ → ℂ, Set.range w = poles f ∧ Function.Injective w ∧
      (∀ n, (w n)⁻¹ ≠ 0) ∧ Tendsto (fun n => (w n)⁻¹) atTop (𝓝 0) := by
  have h : Meromorphic f := fun x => hm x trivial
  have hc : (poles f).Countable := h.countable_compl_analyticAt.mono
    fun _ hx => pole_not_analytic hx
  let _ := hc.toEncodable
  let _ := hi.to_subtype
  let _ := Denumerable.ofEncodableOfInfinite (poles f)
  let e := (Denumerable.eqv (poles f)).symm
  let w := fun n => (e n).val
  have hinj : Function.Injective w := Subtype.val_injective.comp e.injective
  refine ⟨w, ?_, hinj, ?_, tendsto_inv₀_cobounded.comp ?_⟩
  · exact (Set.range_comp _ _).trans (by rw [e.surjective.range_eq, Set.image_univ,
      Subtype.range_coe])
  · intro n
    exact inv_ne_zero (fun hzero => pole_not_analytic (e n).property
      (show AnalyticAt ℂ f (w n) by rw [hzero]; exact h₀))
  · apply tendsto_norm_atTop_iff_cobounded.mp
    apply Filter.tendsto_atTop.2
    intro b
    rw [← Nat.cofinite_eq_atTop]
    apply Set.Finite.subset ((finite_poles hm b).preimage hinj.injOn)
    intro n hn
    exact ⟨mem_closedBall_zero_iff.mpr (le_of_not_ge hn), (e n).property⟩

open FormalMultilinearSeries

theorem disk_bound {f : ℂ → ℂ} {R : ℝ} (hr : 0 < R)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    ∃ C : ℝ, ∀ n, ‖taylorCoeff f n‖ ≤ C*(R⁻¹)^n := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn ha.continuousOn
  refine ⟨C, fun n => ?_⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    (ha.differentiableOn.diffContOnCl_ball (Set.Subset.refl _))
    (fun z hz => hC z (sphere_subset_closedBall hz))
  have hn : 0 < (n.factorial : ℝ) := by positivity
  rw [taylorCoeff, norm_div, Complex.norm_natCast, div_le_iff₀ hn, inv_pow]
  convert h using 1
  ring

def borelSeries (f : ℂ → ℂ) := ofScalars ℂ (fun n => taylorCoeff f n / n.factorial)

theorem borel_series_eq (f : ℂ → ℂ) : borel f = (borelSeries f).sum := by
  funext z
  exact (ofScalars_sum_eq (fun n => taylorCoeff f n / n.factorial) z).symm

theorem borel_radius {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    (borelSeries f).radius = ⊤ := by
  obtain ⟨R, hr, ha⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h.eventually_analyticAt
  obtain ⟨C, hc⟩ := disk_bound hr (f := f) (fun z hz => ha hz)
  apply radius_eq_top_of_summable_norm
  intro r
  apply Summable.of_nonneg_of_le _ _ ((NormedSpace.expSeries_div_hasSum_exp
    (R⁻¹ * (r : ℝ))).summable.mul_left C)
  · intro n
    positivity
  · intro n
    rw [borelSeries, ofScalars_norm, norm_div, Complex.norm_natCast, mul_pow]
    calc
      _ ≤ C * (R⁻¹)^n / (n.factorial : ℝ) * (r : ℝ)^n := by gcongr; exact hc n
      _ = _ := by ring

theorem borel_entire {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    AnalyticOnNhd ℂ (borel f) Set.univ := by
  rw [borel_series_eq]
  intro z _
  apply FormalMultilinearSeries.analyticOnNhd
  rw [borel_radius h]
  simp

theorem borel_jet {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (n : ℕ) :
    iteratedDeriv n (borel f) 0 = taylorCoeff f n := by
  rw [borel_series_eq, iteratedDeriv_eq_iteratedFDeriv,
    ← ((borelSeries f).hasFPowerSeriesOnBall (by rw [borel_radius h]; simp)).factorial_smul,
    borelSeries, ofScalars_apply_eq]
  simp [nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

theorem borel_disk_bound {f : ℂ → ℂ} {R : ℝ} (hr : 0 < R)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    ∃ C : ℝ, ∀ n, ‖iteratedDeriv n (borel f) 0‖ ≤ C*(R⁻¹)^n := by
  simp_rw [borel_jet (ha _ (mem_closedBall_self hr.le))]
  exact disk_bound hr ha

end MeromorphicBorel
