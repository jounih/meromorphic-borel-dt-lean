import Isolation
open Filter Topology Metric UniversalBorel
noncomputable section
namespace MeromorphicBorel

/-- The rational terms at the selected rate are grouped into a single numerator.
The other rational terms are allowed poles anywhere in the countable sum set except S. -/
theorem extract_leading {l : ℕ → ℂ} {d : ℕ} {S : ℂ}
    (hl : Tendsto l atTop (𝓝 0)) (hs : S ∉ closure (sums l d)) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (ι : Type) (t : Finset ι) (μ : ι → ℂ) (h : ι → ℂ → ℂ)
      (G P : ℂ → ℂ) (k : ℕ) (R : ℝ),
      (∀ i ∈ t, μ i ∈ sums l d) →
      (∀ i ∈ t, ∃ C : ℝ, ∀ n, ‖iteratedDeriv n (h i) 0‖ ≤ C * δ^n) →
      (∀ z, z ∉ sums l (d+1) ∨ z = S → AnalyticAt ℂ G z) →
      AnalyticOnNhd ℂ P Set.univ →
      (∀ z : ℂ, R < ‖z‖ → P z / (z-S)^(k+1) + G z +
        ∑ i ∈ t, extGerm (h i) (z-μ i) = 0) → P S = 0 := by
  obtain ⟨η, hp, kill⟩ := isolate_sum hl hs
  obtain ⟨r, hr, he⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hs)
  let δ := min η r / 2
  have hd : 0 < δ := by unfold δ; positivity
  have hη : δ < η := by unfold δ; linarith [min_le_left η r]
  have hδ : δ < r := by unfold δ; linarith [min_le_right η r]
  refine ⟨δ, hd, ?_⟩
  intro ι t μ h G P k R hμ hb hg hp' hz
  let F := fun z => P z + (z-S)^(k+1) * (G z + ∑ i ∈ t, extGerm (h i) (z-μ i))
  have analytic (z : ℂ) (hz' : z ∉ sums l (d+1) ∨ z = S)
      (hdist : ∀ w ∈ sums l d, δ < dist z w) : AnalyticAt ℂ F z := by
    refine (hp' z trivial).add (((analyticAt_id.sub analyticAt_const).pow _).mul
      ((hg z hz').add (Finset.analyticAt_fun_sum t ?_)))
    intro i hi
    obtain ⟨C,hC⟩ := hb i hi
    have hh : δ < ‖z-μ i‖ := by rw [← dist_eq_norm]; exact hdist _ (hμ i hi)
    exact (exterior_analytic hd hC _ hh).comp (f := fun x => x-μ i)
      (analyticAt_id.sub analyticAt_const)
  have hzero : F S = 0 := by
    apply kill F (max R ‖S‖)
    · exact fun z hz' hf => analytic z (Or.inl hz') fun w hw => hη.trans_le (hf w hw)
    · apply analytic S (Or.inr rfl)
      intro w hw
      refine hδ.trans_le (le_of_not_gt ?_)
      intro e
      exact he (mem_ball.mpr (by rwa [dist_comm])) (subset_closure hw)
    · intro z hz'
      obtain ⟨hR,hS⟩ := max_lt_iff.mp hz'
      have hn : z-S ≠ 0 := sub_ne_zero.mpr (by intro e; subst z; exact lt_irrefl _ hS)
      have eq := hz z hR
      rw [add_assoc, add_eq_zero_iff_eq_neg, div_eq_iff (pow_ne_zero _ hn)] at eq
      unfold F
      rw [eq]
      ring
  simpa [F] using hzero
end MeromorphicBorel
