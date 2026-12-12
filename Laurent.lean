import PrincipalParts
import Mathlib.Analysis.Meromorphic.NormalForm
open Filter Topology Metric
noncomputable section
namespace MeromorphicBorel

def part (w : ℂ) (k : ℕ) (c : ℕ → ℂ) (z : ℂ) :=
  ∑ i ∈ Finset.range k, c i / (z-w)^(k-i)

theorem part_analytic {w x : ℂ} (h : x ≠ w) (k : ℕ) (c : ℕ → ℂ) :
    AnalyticAt ℂ (part w k c) x := by
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.div ((analyticAt_id.sub analyticAt_const).pow _) (pow_ne_zero _
      (sub_ne_zero.mpr h))

theorem local_part {f : ℂ → ℂ} {w : ℂ} (hm : MeromorphicAt f w) (hp : w ∈ poles f) :
    ∃ (k : ℕ) (c : ℕ → ℂ) (g : ℂ → ℂ), 0 < k ∧ c 0 ≠ 0 ∧ AnalyticAt ℂ g w ∧
      ∀ᶠ z in 𝓝[≠] w, f z = part w k c z + g z := by
  change meromorphicOrderAt f w < 0 at hp
  obtain ⟨m, he⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hp)
  rw [← he] at hp
  have hm' : m < 0 := WithTop.coe_lt_coe.mp hp
  let k := (-m).toNat
  have he' : m = -(k : ℤ) := by unfold k; omega
  obtain ⟨u, hu, hn, heq⟩ := (meromorphicOrderAt_eq_int_iff hm).mp he.symm
  let v := fun t => u (t + w)
  have hv : AnalyticAt ℂ v 0 :=
    (show AnalyticAt ℂ u (0+w) by simpa using hu).comp (f := fun t => t+w) (analyticAt_id.add analyticAt_const)
  obtain ⟨G, hg, hG⟩ := hv.exists_eq_sum_add_pow_mul k
  refine ⟨k, taylorCoeff v, fun z => G (z-w), by unfold k; omega, ?_, ?_, ?_⟩
  · simpa [taylorCoeff, v] using hn
  · exact (show AnalyticAt ℂ G (w-w) by simpa using hg).comp (f := fun z => z-w)
      (analyticAt_id.sub analyticAt_const)
  filter_upwards [heq, self_mem_nhdsWithin] with z hz hzw
  have hne : z-w ≠ 0 := sub_ne_zero.mpr hzw
  have h := hG (z-w)
  change u (z-w+w) = _ at h
  rw [sub_add_cancel] at h
  rw [hz, he', zpow_neg, zpow_natCast, h, smul_eq_mul, mul_add, Finset.mul_sum,
    smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero _ hne)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := (Finset.mem_range.mp hi).le
  rw [taylorCoeff, smul_eq_mul, pow_sub₀ _ hne hi']
  field_simp

def fill (h : ℂ → ℂ) (z : ℂ) := toMeromorphicNFAt h z z

lemma fill_eq {h g : ℂ → ℂ} {w : ℂ} (hg : AnalyticAt ℂ g w)
    (he : h =ᶠ[𝓝[≠] w] g) : fill h =ᶠ[𝓝 w] g := by
  have aux (x : ℂ) (ha : AnalyticAt ℂ g x) (e : h =ᶠ[𝓝[≠] x] g) : fill h x = g x := by
    have eq := (toMeromorphicNFAt_eventuallyEq_nhds_congr e).eq_of_nhds
    rw [toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt] at eq
    exact eq
  apply eventuallyEq_nhds_of_eventuallyEq_nhdsNE _ (aux w hg he)
  filter_upwards [hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (eventually_nhdsWithin_iff.mp he).eventually_nhds.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with x hx ex nx
  apply aux x hx
  apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [ex, isOpen_ne.mem_nhds (show x ≠ w from nx)] with y ey ny
  exact ey ny

theorem disk_subtraction {f : ℂ → ℂ} (hm : MeromorphicOn f Set.univ)
    (h₀ : AnalyticAt ℂ f 0) (R : ℝ) :
    ∃ (s : Finset ℂ) (k : ℂ → ℕ) (c : ℂ → ℕ → ℂ) (H : ℂ → ℂ),
      (s : Set ℂ) = closedBall 0 R ∩ poles f ∧
      (∀ w ∈ s, 0 < k w ∧ c w 0 ≠ 0) ∧ AnalyticOnNhd ℂ H (closedBall 0 R) ∧
      ∀ᶠ z in 𝓝 0, f z = H z + ∑ w ∈ s, part w (k w) (c w) z := by
  classical
  let s := (finite_poles hm R).toFinset
  have hs (x : ℂ) : x ∈ s ↔ x ∈ closedBall 0 R ∩ poles f := Set.Finite.mem_toFinset _
  choose! k c g h using fun w (hw : w ∈ s) =>
    local_part (hm w trivial) ((hs w).mp hw).2
  let P := fun (t : Finset ℂ) (z : ℂ) => ∑ w ∈ t, part w (k w) (c w) z
  have pa (t : Finset ℂ) (x : ℂ) (hx : x ∉ t) : AnalyticAt ℂ (P t) x :=
    Finset.analyticAt_fun_sum _ fun w hw => part_analytic (by rintro rfl; contradiction) _ _
  let H := fill (fun z => f z - P s z)
  refine ⟨s, k, c, H, Set.ext hs, fun w hw => ⟨(h w hw).1, (h w hw).2.1⟩, ?_, ?_⟩
  · intro x hx
    by_cases e : x ∈ s
    · obtain ⟨_, _, hg, he⟩ := h x e
      have ha := hg.sub (pa (s.erase x) x (Finset.notMem_erase _ _))
      apply ha.congr
      symm
      apply fill_eq ha
      filter_upwards [he] with z hz
      simp only [P, Pi.sub_apply, hz]
      rw [← Finset.add_sum_erase _ _ e]
      ring
    · have hn : 0 ≤ meromorphicOrderAt f x :=
        le_of_not_gt fun hp => e ((hs x).mpr ⟨hx, hp⟩)
      have ha := ((hm x trivial).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
        hn).sub (pa s x e)
      apply ha.congr
      symm
      exact fill_eq ha ((hm x trivial).eq_nhdsNE_toMeromorphicNFAt.sub
        (Filter.EventuallyEq.refl _ _))
  · have he : (0 : ℂ) ∉ s := fun hmem => pole_not_analytic ((hs _).mp hmem).2 h₀
    have eq : H =ᶠ[𝓝 0] f - P s := fill_eq (h₀.sub (pa s 0 he)) (Filter.EventuallyEq.refl _ _)
    filter_upwards [eq] with z hz
    rw [hz, Pi.sub_apply]
    exact (sub_add_cancel _ _).symm
end MeromorphicBorel
