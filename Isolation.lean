import RayCorridor
import ExteriorTransform
open Filter Topology Metric UniversalBorel
noncomputable section
namespace MeromorphicBorel

/-- Clearing the pole first allows the identity theorem to include the endpoint. -/
theorem isolate {A K : Set ℂ} {S : ℂ} (ha : A.Countable) (hk : IsCompact K)
    (hc : K.Countable) (hs : S ∉ K) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F : ℂ → ℂ) (R : ℝ),
      (∀ z, z ∉ A → (∀ w ∈ K, η ≤ dist z w) → AnalyticAt ℂ F z) →
      AnalyticAt ℂ F S → (∀ z, R < ‖z‖ → F z = 0) → F S = 0 := by
  obtain ⟨m,η,hp,avoid,far⟩ := ray_separation ha hk hc hs
  refine ⟨η, hp, ?_⟩
  intro F R hF hS hz
  have he := continue_ray (m := m) (S := S) (fun t ht => hF _ (avoid t ht) (far t)) hz
  have hr : Continuous (ray S m) := by
    have e : ray S m = fun t : ℝ => S + ((t : ℂ) + ((m*t : ℝ) : ℂ)*Complex.I) := by
      funext t
      apply Complex.ext <;> simp [ray]
    rw [e]
    fun_prop
  have heq : ray S m 0 = S := by apply Complex.ext <;> simp [ray]
  have ht : Tendsto (ray S m) (𝓝[>] 0) (𝓝 S) := by
    have h : Tendsto (ray S m) (𝓝[>] 0) (𝓝 (ray S m 0)) := hr.continuousWithinAt
    rwa [heq] at h
  exact tendsto_nhds_unique (hS.continuousAt.tendsto.comp ht)
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t h => (he t h).symm))

theorem isolate_sum {l : ℕ → ℂ} {d : ℕ} {S : ℂ}
    (hl : Tendsto l atTop (𝓝 0)) (hs : S ∉ closure (sums l d)) :
    ∃ η : ℝ, 0 < η ∧ ∀ (F : ℂ → ℂ) (R : ℝ),
      (∀ z, z ∉ sums l (d+1) → (∀ w ∈ sums l d, η ≤ dist z w) → AnalyticAt ℂ F z) →
      AnalyticAt ℂ F S → (∀ z, R < ‖z‖ → F z = 0) → F S = 0 :=
  isolate (sums_countable l _) (sums_compact hl _) (sums_countable l _)
    (fun h => hs (subset_closure h))

theorem exterior_summable {h : ℂ → ℂ} {C b : ℝ} {s : ℂ} (hb : 0 ≤ b)
    (bound : ∀ n, ‖iteratedDeriv n h 0‖ ≤ C*b^n) (hs : b < ‖s‖) :
    Summable (fun n => iteratedDeriv n h 0 / s^(n+1)) := by
  have hp := hb.trans_lt hs
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((summable_geometric_of_lt_one (show 0 ≤ b/‖s‖ by positivity)
      ((div_lt_one hp).mpr hs)).mul_left (C/‖s‖))
  intro n
  rw [norm_div, norm_pow, pow_succ, div_pow]
  calc
    _ ≤ C*b^n / (‖s‖^n * ‖s‖) := by gcongr; exact bound n
    _ = _ := by ring

theorem exterior_add {f g : ℂ → ℂ} {s : ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0)
    (sf : Summable (fun n => iteratedDeriv n f 0 / s^(n+1)))
    (sg : Summable (fun n => iteratedDeriv n g 0 / s^(n+1))) :
    extGerm (f+g) s = extGerm f s + extGerm g s := by
  unfold extGerm
  rw [← sf.tsum_add sg]
  apply tsum_congr
  intro n
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]
end MeromorphicBorel
