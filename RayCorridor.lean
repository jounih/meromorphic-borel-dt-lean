import Core
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.MetricSpace.Thickening
open UniversalBorel Filter Topology Set Metric
noncomputable section
namespace MeromorphicBorel

theorem sums_countable (l : ℕ → ℂ) (d : ℕ) : (sums l d).Countable :=
  (Set.countable_pi (fun _ : Fin d => (countable_range l).insert 0)).image _

theorem sums_compact {l : ℕ → ℂ} (hl : Tendsto l atTop (𝓝 0)) (d : ℕ) :
    IsCompact (sums l d) :=
  (isCompact_pi_infinite (fun _ : Fin d => hl.isCompact_insert_range)).image
    (continuous_finsetSum _ fun i _ => continuous_apply i)

def ray (S : ℂ) (m : ℝ) (t : ℝ) : ℂ := S + ⟨t, m*t⟩

theorem ray_separation {A K : Set ℂ} {S : ℂ} (ha : A.Countable)
    (hk : IsCompact K) (hc : K.Countable) (hs : S ∉ K) :
    ∃ m η : ℝ, 0 < η ∧ (∀ t > 0, ray S m t ∉ A) ∧
      ∀ t : ℝ, ∀ w ∈ K, η ≤ dist (ray S m t) w := by
  let slope := fun w : ℂ => (w.im - S.im) / (w.re - S.re)
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m ∉ slope '' (A ∪ K) := by
    by_contra! h
    exact not_countable_univ (((ha.union hc).image slope).mono fun x _ => h x)
  let L := {w : ℂ | w.im - S.im = m * (w.re - S.re)}
  have hl : IsClosed L := isClosed_eq (by fun_prop) (by fun_prop)
  have avoid (w : ℂ) (hw : w ∈ A ∪ K) (h : w ∈ L) : w = S := by
    change w.im - S.im = m * (w.re - S.re) at h
    by_cases e : w.re = S.re
    · rw [e, sub_self, mul_zero] at h
      exact Complex.ext e (sub_eq_zero.mp h)
    exact (hm ⟨w, hw, (div_eq_iff (sub_ne_zero.mpr e)).mpr h⟩).elim
  have hsub : K ⊆ Lᶜ := fun w hw he => hs (avoid w (Or.inr hw) he ▸ hw)
  obtain ⟨η, hp, he⟩ := hk.exists_thickening_subset_open hl.isOpen_compl hsub
  have hr (t : ℝ) : ray S m t ∈ L := by simp [L, ray]
  refine ⟨m, η, hp, ?_, ?_⟩
  · intro t ht h
    have e := congrArg Complex.re (avoid _ (Or.inl h) (hr t))
    simp [ray, ht.ne'] at e
  · intro t w hw
    exact le_of_not_gt fun h => he (mem_thickening_iff.mpr ⟨w, hw, h⟩) (hr t)

theorem continue_ray {F : ℂ → ℂ} {S : ℂ} {m R : ℝ}
    (ha : ∀ t > 0, AnalyticAt ℂ F (ray S m t))
    (hz : ∀ z : ℂ, R < ‖z‖ → F z = 0) :
    ∀ t > 0, F (ray S m t) = 0 := by
  have hc : Continuous (ray S m) := by
    have e : ray S m = fun t : ℝ => S + ((t : ℂ) + ((m*t : ℝ) : ℂ)*Complex.I) := by
      funext t
      apply Complex.ext <;> simp [ray]
    rw [e]
    fun_prop
  have h : AnalyticOnNhd ℂ F (ray S m '' Ioi 0) := by
    rintro _ ⟨t, ht, rfl⟩
    exact ha t ht
  obtain ⟨T, hT⟩ := exists_gt (max 0 (R - S.re))
  have hb : R < ‖ray S m T‖ := by
    refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    simp only [ray, Complex.add_re]
    linarith [le_max_right (0 : ℝ) (R - S.re)]
  have he : F =ᶠ[𝓝 (ray S m T)] 0 := by
    filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds hb] with z hz'
    exact hz z hz'
  intro t ht
  exact h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_Ioi.image _ hc.continuousOn)
    ⟨T, (max_lt_iff.mp hT).1, rfl⟩ he ⟨t, ht, rfl⟩
end MeromorphicBorel
